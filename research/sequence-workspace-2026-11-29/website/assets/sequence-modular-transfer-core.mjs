/* Fixed aligned-local modular multipliers. Author: Komorebi P.
 * Port of CU1-T05: congruential_v2/src/core.py:101-132; CRT: extension.py:32-43.
 * Membership is in the unrestricted regular rational multiplier grammar.
 * The finite limits are engineering bounds, never nonmembership certificates. */
export const SUPPORTED_MODULI=Object.freeze([2,3,4,5,6,7,8,9,12,16,25,27,30,72,432,900]);
export const LIMITS=Object.freeze({degree:256,inputDigits:128,witnessDegree:512,operations:1000000});
export const MODULAR_SCHEMA=1;
export const MODULAR_DOMAIN='(Z/mZ)[[x]]; rational functions regular at 0';
export const MODULAR_INDEX_SCOPE='fixed aligned-local models; archived offsets are metadata, not an absolute-index shift';
const factors={2:[[2,1]],3:[[3,1]],4:[[2,2]],5:[[5,1]],6:[[2,1],[3,1]],7:[[7,1]],8:[[2,3]],9:[[3,2]],12:[[2,2],[3,1]],16:[[2,4]],25:[[5,2]],27:[[3,3]],30:[[2,1],[3,1],[5,1]],72:[[2,3],[3,2]],432:[[2,4],[3,3]],900:[[2,2],[3,2],[5,2]]};
const DOMAIN=MODULAR_DOMAIN,SCOPE=MODULAR_INDEX_SCOPE;
const integer=/^-?(?:0|[1-9][0-9]*)$/;
const trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a.length?a:[0n];};
const residue=(x,m)=>((x%m)+m)%m;
const reduce=(a,m)=>trim(a.map(x=>residue(x,m)));
const zero=a=>a.length===1&&a[0]===0n;
const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const wire=a=>a.map(String);
function spend(b,n=1){b.n+=n;if(b.n>LIMITS.operations)throw Error('coefficient operation resource limit');}
function dense(a,witness=false){
 if(!Array.isArray(a)||a.length===0||a.length>(witness?LIMITS.witnessDegree:LIMITS.degree)+1)throw Error('polynomial degree resource limit');
 return trim(a.map(x=>{if(typeof x!=='string'||!integer.test(x))throw Error('integer coefficient strings required');if(x.replace(/^-/,'').length>LIMITS.inputDigits)throw Error('coefficient digit resource limit');return BigInt(x);}));
}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
function inverse(a,m){
 let r=m,s=residue(a,m),t=0n,u=1n;
 while(s){const q=r/s;[r,s]=[s,r-q*s];[t,u]=[u,t-q*u];}
 if(r!==1n)throw Error('attempted division by a nonunit');return residue(t,m);
}
function add(a,b,m,budget,sign=1n){spend(budget,Math.max(a.length,b.length));return reduce(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+sign*(b[i]??0n)),m);}
function multiply(a,b,m,budget){
 spend(budget,a.length*b.length);const c=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=residue(c[i+j]+a[i]*b[j],m);
 return trim(c);
}
function divide(a,b,m,budget){
 a=reduce(a,m);b=reduce(b,m);if(zero(b))throw Error('zero polynomial divisor');
 const inv=inverse(b.at(-1),m),q=Array(Math.max(1,a.length-b.length+1)).fill(0n);
 while(!zero(a)&&a.length>=b.length){
  const i=a.length-b.length,v=residue(a.at(-1)*inv,m);q[i]=v;spend(budget,b.length);
  for(let j=0;j<b.length;j++)a[i+j]=residue(a[i+j]-v*b[j],m);trim(a);
 }return [trim(q),a];
}
function content(a,p,k){let s=k;for(let x of a){if(!x)continue;let j=0;while(x%p===0n&&j<k){x/=p;j++;}s=Math.min(s,j);}return s;}
function distinguished(P,p,k,budget){
 const m=p**BigInt(k),P0=reduce(P,p),v=P0.findIndex(x=>x!==0n);if(v<0)throw Error('primitive numerator required');
 let W=Array(v).fill(0n).concat(1n),U=P0.slice(v);
 for(let j=1;j<k;j++){
  const pj=p**BigInt(j),m1=pj*p,R=add(P,multiply(W,U,m1,budget),m1,budget,-1n);
  if(R.some(x=>x%pj!==0n))throw Error('Hensel residual failed exact division');
  const E=reduce(R.map(x=>x/pj),p),U0=reduce(U,p),dw=Array(v).fill(0n),inv=inverse(U0[0],p);
  for(let i=0;i<v;i++){
   let n=E[i]??0n;for(let l=1;l<Math.min(i+1,U0.length);l++){spend(budget);n-=U0[l]*dw[i-l];}
   dw[i]=residue(n*inv,p);
  }
  const T=add(E,multiply(dw.length?dw:[0n],U0,p,budget),p,budget,-1n);
  if(T.slice(0,v).some(x=>x!==0n))throw Error('Hensel triangular correction failed');
  W=add(W,dw.map(x=>pj*x),m1,budget);U=add(U,trim(T.slice(v)).map(x=>pj*x),m1,budget);
 }
 if(W.at(-1)!==1n||gcd(U[0],p)!==1n||!same(multiply(W,U,m,budget),reduce(P,m)))throw Error('distinguished factor certificate failed');
 return [W,U];
}
function localTransfer(P,Q,R,S,prime,k,budget){
 const p=BigInt(prime),m=p**BigInt(k),A=reduce(P,m),B=reduce(R,m);
 if(zero(B))return {ok:true,N:[0n],D:[1n]};
 if(zero(A))return {ok:false,prime,exponent:k,reason:'zero_source'};
 const s=content(A,p,k),base=p**BigInt(s);
 if(B.some(x=>x%base!==0n))return {ok:false,prime,exponent:k,reason:'content',content:s};
 const h=k-s,mh=p**BigInt(h),A0=trim(A.map(x=>x/base)),B0=trim(B.map(x=>x/base)),[W,U]=distinguished(A0,p,h,budget),[V,E]=divide(B0,W,mh,budget);
 if(!zero(E))return {ok:false,prime,exponent:k,reason:'distinguished_remainder',content:s,W:wire(W),U:wire(U),quotient:wire(V),remainder:wire(E)};
 return {ok:true,N:multiply(V,Q,mh,budget),D:multiply(U,S,mh,budget)};
}
function crt(polys,mods,budget){
 const M=mods.reduce((a,b)=>a*b,1n),out=Array(Math.max(...polys.map(x=>x.length))).fill(0n);
 for(let j=0;j<mods.length;j++){
  const e=(M/mods[j])*inverse(M/mods[j],mods[j]);spend(budget,out.length);
  for(let i=0;i<polys[j].length;i++)out[i]=residue(out[i]+e*polys[j][i],M);
 }return trim(out);
}
function modulusValue(m){
 if(typeof m==='number'&&!Number.isSafeInteger(m))return null;
 if(typeof m!=='number'&&typeof m!=='string'&&typeof m!=='bigint')return null;
 const s=String(m);return SUPPORTED_MODULI.find(n=>String(n)===s)??null;
}
function snapshot(a){
 if(!a||!(typeof a.id==='string'&&a.id.length<=256||typeof a.id==='number'&&Number.isSafeInteger(a.id))||!(typeof a.offset==='number'&&Number.isSafeInteger(a.offset)||typeof a.offset==='string'&&a.offset.length<=LIMITS.inputDigits&&integer.test(a.offset)))throw Error('model ID and exact offset metadata required');
 dense(a.p);dense(a.q);return {id:a.id,offset:a.offset,p:[...a.p],q:[...a.q]};
}
function freeze(a){if(a&&typeof a==='object'){for(const v of Object.values(a))freeze(v);Object.freeze(a);}return a;}
function envelope(source,target,modulus,kind){return {schema:1,kind,domain:DOMAIN,modulus,source:snapshot(source),target:snapshot(target),source_identity:'CONDITIONAL',index_scope:SCOPE};}
function identified(body){
 let h=14695981039346656037n;for(const c of JSON.stringify(body)){h^=BigInt(c.charCodeAt(0));h=BigInt.asUintN(64,h*1099511628211n);}
 return freeze({id:'UWS-01:'+body.kind+':'+h.toString(16).padStart(16,'0'),...body});
}
function readEnvelope(c,kind){
 if(!c||c.schema!==1||c.kind!==kind||c.domain!==DOMAIN||c.source_identity!=='CONDITIONAL'||c.index_scope!==SCOPE||typeof c.id!=='string'||!c.id.startsWith('UWS-01:'))throw Error('certificate domain mismatch');
 const m=modulusValue(c.modulus);if(m===null)throw Error('unsupported modulus');
 snapshot(c.source);snapshot(c.target);const P=dense(c.source.p),Q=dense(c.source.q),R=dense(c.target.p),S=dense(c.target.q),M=BigInt(m);
 if(gcd(Q[0],M)!==1n||gcd(S[0],M)!==1n)throw Error('nonunit endpoint denominator');
 return {P,Q,R,S,M,m};
}
function checkCertificate(c,budget){
  const {P,Q,R,S,M}=readEnvelope(c,'modular-causal-certificate'),N=dense(c.numerator,true),D=dense(c.denominator,true);
  if(gcd(D[0],M)!==1n||c.unit_denominator_guard?.source!=='1'||c.unit_denominator_guard?.target!=='1'||c.unit_denominator_guard?.multiplier!=='1')return false;
  return same(multiply(multiply(N,P,M,budget),S,M,budget),multiply(multiply(D,R,M,budget),Q,M,budget));
}
export function verifyModularCertificate(c){try{return checkCertificate(c,{n:0});}catch{return false;}}
function checkObstruction(c,budget){
  const {P,R,m}=readEnvelope(c,'modular-causal-obstruction'),a=c.local;
  if(!a||!factors[m].some(([p,k])=>p===a.prime&&k===a.exponent))return false;
  const p=BigInt(a.prime),k=a.exponent,M=p**BigInt(k),A=reduce(P,M),B=reduce(R,M);
  if(a.reason==='zero_source')return zero(A)&&!zero(B);
  if(zero(A)||zero(B))return false;
  const s=content(A,p,k),base=p**BigInt(s);if(s!==a.content)return false;
  if(a.reason==='content')return B.some(x=>x%base!==0n);
  if(a.reason!=='distinguished_remainder'||B.some(x=>x%base!==0n))return false;
  const mh=p**BigInt(k-s),A0=trim(A.map(x=>x/base)),B0=trim(B.map(x=>x/base)),W=reduce(dense(a.W,true),mh),U=reduce(dense(a.U,true),mh),V=reduce(dense(a.quotient,true),mh),E=reduce(dense(a.remainder,true),mh);
  if(W.at(-1)!==1n||W.length<2||gcd(U[0],p)!==1n||zero(E)||E.length>=W.length)return false;
  if(!same(reduce(W,p),Array(W.length-1).fill(0n).concat(1n)))return false;
  // Two product identities and a monic remainder degree certify rejection;
  // this checker does not run the Hensel construction or the membership solver.
  return same(multiply(W,U,mh,budget),reduce(A0,mh))&&same(add(multiply(W,V,mh,budget),E,mh,budget),reduce(B0,mh));
}
export function verifyModularObstruction(c){try{return checkObstruction(c,{n:0});}catch{return false;}}
export function inspectModularPair(source,target,modulus){
 const m=modulusValue(modulus);if(m===null)return {status:'excluded',allowed:null,reason:'unsupported_modulus',supported_moduli:SUPPORTED_MODULI};
 try{
  const body=envelope(source,target,m,'modular-causal-certificate'),P=dense(source.p),Q=dense(source.q),R=dense(target.p),S=dense(target.q),M=BigInt(m),budget={n:0};
  if(gcd(Q[0],M)!==1n||gcd(S[0],M)!==1n)return {status:'excluded',allowed:null,reason:'nonunit_endpoint_denominator',modulus:m};
  const locals=[];
  for(const [p,k] of factors[m]){
   const a=localTransfer(P,Q,R,S,p,k,budget);
   if(!a.ok){
    const {ok,...local}=a;
    local.explanation={zero_source:'The source is zero at this prime-power precision and the target is nonzero.',content:'The target numerator is not divisible coefficientwise by the source p-content.',distinguished_remainder:'After removing source p-content, the target has a nonzero monic remainder modulo the source distinguished polynomial.'}[local.reason];
    const obstruction=identified({...body,kind:'modular-causal-obstruction',local,theorem:'CU1-T05; CU2-T02'});
    if(!checkObstruction(obstruction,budget))throw Error('obstruction verification failed');
    return {status:'negative',allowed:false,reason:local.reason,modulus:m,obstruction,operations:budget.n};
   }locals.push(a);
  }
  const mods=factors[m].map(([p,k])=>BigInt(p)**BigInt(k)),N=crt(locals.map(a=>a.N),mods,budget),D=crt(locals.map(a=>a.D),mods,budget);
  const certificate=identified({...body,numerator:wire(N),denominator:wire(D),unit_denominator_guard:{source:'1',target:'1',multiplier:'1'},identity:'N*P_source*Q_target = D*P_target*Q_source (mod m)',theorem:'CU1-T05; CU2-T02'});
  if(!checkCertificate(certificate,budget))throw Error('multiplier certificate verification failed');
  return {status:'certified',allowed:true,modulus:m,certificate,operations:budget.n};
 }catch(error){return {status:'unavailable',allowed:null,modulus:m,reason:error.message};}
}
