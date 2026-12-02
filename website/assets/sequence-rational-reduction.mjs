/* Exact presentation simplification; original model and origin are retained. Komorebi P. */
export const REDUCTION_LIMITS=Object.freeze({degree:64,inputDigits:128,workingDigits:2048,operations:250000});
const integer=/^(0|-?[1-9]\d*)$/;
const trim=p=>{while(p.length>1&&p.at(-1)===0n)p.pop();return p;};
const zero=p=>p.length===1&&p[0]===0n;
const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;};
function context(){let operations=0;return {get operations(){return operations;},check(v){if(++operations>REDUCTION_LIMITS.operations||String(v).replace('-','').length>REDUCTION_LIMITS.workingDigits)throw Error('rational simplification resource limit');return v;}};}
function parse(p){if(!Array.isArray(p)||!p.length||p.length>REDUCTION_LIMITS.degree+1)throw Error('rational simplification degree limit');return trim(p.map(x=>{if(typeof x!=='string'||!integer.test(x)||x.replace('-','').length>REDUCTION_LIMITS.inputDigits)throw Error('rational simplification coefficient limit');return BigInt(x);}));}
function primitive(p){p=trim(p);if(zero(p))return p;let content=p.reduce(gcd,0n);if(p.at(-1)<0n)content=-content;return p.map(x=>x/content);}
function remainder(a,b,c){let r=[...a];while(!zero(r)&&r.length>=b.length){const shift=r.length-b.length,lead=r.at(-1),scale=b.at(-1);r=r.map(x=>c.check(x*scale));for(let j=0;j<b.length;j++)r[j+shift]=c.check(r[j+shift]-lead*b[j]);r=primitive(r);}return r;}
function quotient(a,b,c){let r=[...a],q=Array(Math.max(1,a.length-b.length+1)).fill(0n);while(!zero(r)&&r.length>=b.length){const shift=r.length-b.length;if(r.at(-1)%b.at(-1))throw Error('nonintegral factor quotient');const f=r.at(-1)/b.at(-1);q[shift]=f;for(let j=0;j<b.length;j++)r[j+shift]=c.check(r[j+shift]-f*b[j]);trim(r);}if(!zero(r))throw Error('nonzero factor remainder');return trim(q);}
function multiply(a,b,c){const p=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]=c.check(p[i+j]+a[i]*b[j]);return trim(p);}
export function verifyReduction(certificate,original){
 try{
  const c=certificate;if(c?.schema!==1||c.domain!=='Q[[x]]; regular at zero'||!Number.isSafeInteger(c.offset)||c.offset!==original.offset||c.id!==original.id||!same(c.original.p,original.p)||!same(c.original.q,original.q))return false;
  const p=parse(original.p),q=parse(original.q),u=parse(c.simplified.p),v=parse(c.simplified.q),g=parse(c.factor),budget=context();
  if(!q[0]||!v[0]||v[0]<0n)return false;
  return same(multiply(g,u,budget),p)&&same(multiply(g,v,budget),q)&&same(multiply(p,v,budget),multiply(u,q,budget));
 }catch{return false;}
}
export function simplifyRational(original){
 try{
  if(!original||typeof original.id!=='string'||!Number.isSafeInteger(original.offset))throw Error('invalid rational model origin');
  const p=parse(original.p),q=parse(original.q);if(!q[0])throw Error('denominator not regular at zero');const budget=context();let g,u,v;
  if(zero(p)){g=q;u=[0n];v=[1n];}
  else{let a=primitive([...p]),b=primitive([...q]);while(!zero(b)){const r=remainder(a,b,budget);a=b;b=r;}g=primitive(a);const content=gcd(p.reduce(gcd,0n),q.reduce(gcd,0n));g=g.map(x=>budget.check(x*content));u=quotient(p,g,budget);v=quotient(q,g,budget);if(v[0]<0n){g=g.map(x=>-x);u=u.map(x=>-x);v=v.map(x=>-x);}}
  const certificate={schema:1,id:original.id,offset:original.offset,domain:'Q[[x]]; regular at zero',original:{p:[...original.p],q:[...original.q]},simplified:{p:u.map(String),q:v.map(String)},factor:g.map(String),identity:'P=G*U; Q=G*V; P*V=U*Q',scope:'Presentation equality of one fixed rational model; no external identity or modular cancellation'};
  if(!verifyReduction(certificate,original))throw Error('rational simplification certificate rejected');
  return {status:'certified',changed:!same(certificate.simplified.p,original.p)||!same(certificate.simplified.q,original.q),certificate,model:{...original,p:certificate.simplified.p,q:certificate.simplified.q},operations:budget.operations};
 }catch(error){return {status:'unavailable',changed:false,reason:error.message,model:original};}
}
