/* Exact bounded four-lane endpoint membership over Q. Author: Komorebi P.
 * Round I Coverage Expansion PROOFS.md 10.1–10.2; Round II PROOFS.md 3–10.
 * Inputs are integer P/Q descriptions, with local index m>=0 and Q(0)!=0.
 * All four source lanes are available; each target lane may use its own finite
 * sum of forward shifts with Q[m] coefficients. Union: causal rational FULL
 * membership OR this four-lane membership in the selected full/tail scope.
 * This certificate proves membership; it is not a constructed operator word.
 * Engineering caps always return unavailable, never mathematical exclusion.
 */
export const LIMITS=Object.freeze({degree:128,inputDigits:128,intermediateDegree:256,coefficientBits:8192,operations:1000000});
export const FOUR_LANE_DOMAIN='Q; rational formal power series at 0; aligned local indices m>=0';
export const FOUR_LANE_SCOPE='all four source lanes; independent target lanes; finite sums of nonnegative forward shifts with Q[m] coefficients';
const DOMAIN=FOUR_LANE_DOMAIN,GRAMMAR=FOUR_LANE_SCOPE,SCHEMA='UWS-01-four-lane-union-v1';
const integer=/^-?(?:0|[1-9][0-9]*)$/;
class ResourceError extends Error {}
const failResource=message=>{throw new ResourceError(message);};
const trim=a=>{while(a.length>1&&a.at(-1)===0n)a.pop();return a;};
const zero=a=>a.length===1&&a[0]===0n;
const same=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const wire=a=>a.map(String);
const order=p=>{const i=p.findIndex(x=>x!==0n);return i<0?null:i;};
function spend(b,n=1){b.n+=n;if(b.n>LIMITS.operations)failResource('coefficient operation resource limit');}
function checked(x,b){spend(b);if((x<0n?-x:x).toString(2).length>LIMITS.coefficientBits)failResource('intermediate coefficient bit resource limit');return x;}
const times=(x,y,b)=>checked(x*y,b);
function dense(a,b,witness=false){
 if(!Array.isArray(a)||!a.length)throw Error('nonempty coefficient arrays required');
 if(a.length>(witness?LIMITS.intermediateDegree:LIMITS.degree)+1)failResource('polynomial degree resource limit');
 return trim(a.map(x=>{
  if(typeof x!=='string'||!integer.test(x))throw Error('integer coefficient strings required');
  if(!witness&&x.replace(/^-/,'').length>LIMITS.inputDigits)failResource('input coefficient digit resource limit');
  if(witness&&x.length>Math.ceil(LIMITS.coefficientBits*Math.LOG10E*Math.LN2)+2)failResource('certificate coefficient digit resource limit');
  return checked(BigInt(x),b);
 }));
}
function gcdInteger(a,c,b){a=a<0n?-a:a;c=c<0n?-c:c;while(c){spend(b);[a,c]=[c,a%c];}return a;}
function content(p,b){let g=0n;for(const a of p)g=gcdInteger(g,a,b);return g;}
function primitive(p,b){
 p=trim(p.slice());if(zero(p))return p;
 let g=content(p,b);if(p.find(x=>x!==0n)<0n)g=-g;
 return p.map(x=>{spend(b);return x/g;});
}
function multiply(a,c,b){
 if(zero(a)||zero(c))return [0n];
 if(a.length+c.length-2>LIMITS.intermediateDegree)failResource('intermediate degree resource limit');
 const p=Array(a.length+c.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<c.length;j++)p[i+j]=checked(p[i+j]+times(a[i],c[j],b),b);
 return trim(p);
}
function add(a,c,b){return trim(Array.from({length:Math.max(a.length,c.length)},(_,i)=>checked((a[i]??0n)+(c[i]??0n),b)));}
function scale(a,s,b){return trim(a.map(x=>times(x,s,b)));}
function derivative(p,b){return p.length===1?[0n]:p.slice(1).map((x,i)=>times(x,BigInt(i+1),b));}
// Primitive pseudo remainders compute the Q[x] gcd without factorization.
function polynomialGcd(a,c,b){
 a=primitive(a,b);c=primitive(c,b);
 while(!zero(c)){
  let r=a.slice();
  while(!zero(r)&&r.length>=c.length){
   const k=r.length-c.length,u=r.at(-1),v=c.at(-1);r=scale(r,v,b);
   for(let j=0;j<c.length;j++)r[j+k]=checked(r[j+k]-times(u,c[j],b),b);
   r=primitive(r,b);
  }
  [a,c]=[c,r];
 }
 return primitive(a,b);
}
function exactQuotient(a,c,b){
 if(zero(c))throw Error('zero polynomial divisor');
 const r=a.slice(),q=Array(Math.max(1,a.length-c.length+1)).fill(0n);trim(r);
 while(!zero(r)&&r.length>=c.length){
  const k=r.length-c.length,u=r.at(-1),v=c.at(-1);spend(b);
  if(u%v!==0n)throw Error('nonintegral exact polynomial quotient');
  const t=u/v;q[k]=t;
  for(let j=0;j<c.length;j++)r[k+j]=checked(r[k+j]-times(t,c[j],b),b);trim(r);
 }
 if(!zero(r))throw Error('nonzero exact polynomial remainder');return trim(q);
}
// scale*dividend = divisor*quotient + remainder, deg remainder < deg divisor.
// A nonzero scale makes a nonzero remainder an exact Q[x] obstruction.
function divisionEvidence(a,c,b){
 if(zero(c))throw Error('zero polynomial divisor');
 let r=a.slice(),q=[0n],s=1n;
 while(!zero(r)&&r.length>=c.length){
  const k=r.length-c.length,u=r.at(-1),v=c.at(-1);q=scale(q,v,b);
  while(q.length<=k)q.push(0n);q[k]=checked(q[k]+u,b);s=times(s,v,b);r=scale(r,v,b);
  for(let j=0;j<c.length;j++)r[k+j]=checked(r[k+j]-times(u,c[j],b),b);trim(r);
 }
 return {scale:String(s),quotient:wire(trim(q)),remainder:wire(r)};
}
function rawModel(m,b){
 if(!m||typeof m!=='object'||!((typeof m.id==='string'&&m.id.length>0&&m.id.length<=128)||Number.isSafeInteger(m.id)))throw Error('bounded source ID required');
 if(!Number.isSafeInteger(m.offset))throw Error('safe integer offset required');
 const p=dense(m.p,b),q=dense(m.q,b);if(q[0]===0n)throw Error('Q(0) must be nonzero');
 const v=order(p);if(m.valuation!==v)throw Error('model valuation does not match exact numerator');
 return {p,q,raw:{id:m.id,offset:m.offset,p:m.p.slice(),q:m.q.slice(),valuation:v}};
}
function canonicalModel(m,b){
 const r=rawModel(m,b);let p,q;
 if(zero(r.p)){p=[0n];q=[1n];}
 else{
  const g=polynomialGcd(r.p,r.q,b);p=exactQuotient(r.p,g,b);q=exactQuotient(r.q,g,b);
  let c=gcdInteger(content(p,b),content(q,b),b);if(q[0]<0n)c=-c;
  p=p.map(x=>x/c);q=q.map(x=>x/c);
 }
 return {raw:r.raw,p,q,canonical:{p:wire(p),q:wire(q),valuation:order(p),transient:zero(p)?0:Math.max(0,p.length-q.length+1)}};
}
function mapped(q,b){
 const e=trim(q.filter((_,i)=>i%2===0)),o=trim(q.filter((_,i)=>i%2===1));if(!o.length)o.push(0n);
 const g=polynomialGcd(e,o,b),product=multiply(q,q.map((a,i)=>i%2?-a:a),b);
 if(product.some((a,i)=>i%2&&a!==0n))throw Error('dyadic parity identity failed');
 const even=product.filter((_,i)=>i%2===0),u=exactQuotient(even,g,b),out=primitive(u,b),c=u[0]/out[0];
 return {input:wire(q),even:wire(e),odd:wire(o),gcd:wire(g),content:String(c),output:wire(out)};
}
function packet(m,b){
 const first=mapped(m.q,b),second=mapped(dense(first.output,b,true),b);
 return {steps:[first,second],denominator:second.output,transient:Math.ceil(m.canonical.transient/4)};
}
function facts(source,target,mode,b){
 const s=canonicalModel(source,b),t=canonicalModel(target,b),sp=packet(s,b),tp=packet(t,b),tq=dense(tp.denominator,b,true);
 const g=polynomialGcd(tq,derivative(tq,b),b),rad=exactQuotient(tq,g,b);
 const division=divisionEvidence(dense(sp.denominator,b,true),rad,b);
 const causal=t.canonical.valuation===null||(s.canonical.valuation!==null&&t.canonical.valuation>=s.canonical.valuation);
 const spectral=zero(dense(division.remainder,b,true)),transient=sp.transient>=tp.transient,polynomial=spectral&&(mode==='tail'||transient);
 return {schema:SCHEMA,id:'UWS-01:four-lane-union-membership',type:causal||polynomial?'membership':'obstruction',domain:DOMAIN,grammar:GRAMMAR,mode,
  union:'causal rational full OR four-lane polynomial forward-shift packet in selected scope',
  source:s.raw,target:t.raw,canonical:{source:s.canonical,target:t.canonical},packets:{source:sp,target:tp},
  radical:{gcd:wire(g),polynomial:wire(rad)},division,predicates:{causalFull:causal,spectral,transient,polynomial,union:causal||polynomial},
  source_identity:'CONDITIONAL',index_scope:'fixed aligned-local models; archived offsets are preserved metadata, not absolute-index shifts',
  evidence:'EXACT algebraic endpoint decision, conditional on source-model binding; no explicit operator construction'};
}
export function inspectFourLanePair(source,target,mode='full'){
 try{
  if(mode!=='full'&&mode!=='tail')throw Error('mode must be full or tail');
  const b={n:0},certificate=facts(source,target,mode,b),allowed=certificate.predicates.union;
  if(!checkCertificate(certificate,source,target,b))throw Error('derived certificate failed its identity checker');
  return {allowed,status:allowed?'certified':'excluded',mode,reason:allowed?'Exact endpoint membership in the stated union.':'Both the causal valuation test and the selected four-lane polynomial test fail.',certificate,operations:b.n};
 }catch(error){return {allowed:null,status:error instanceof ResourceError?'unavailable':'invalid',mode,reason:error.message};}
}
function checkCanonical(raw,record,b){
 const r=rawModel(raw,b),p=dense(record.p,b,true),q=dense(record.q,b,true);
 if(q[0]<=0n||!same(polynomialGcd(p,q,b),[1n])||gcdInteger(content(p,b),content(q,b),b)!==1n)return null;
 if(zero(p)&&(!same(q,[1n])||!same(p,[0n])))return null;
 if(!same(multiply(r.p,q,b),multiply(p,r.q,b)))return null;
 if(record.valuation!==order(p)||record.transient!==(zero(p)?0:Math.max(0,p.length-q.length+1)))return null;
 return {p,q,h:record.transient,v:record.valuation};
}
function checkStep(q,step,b){
 if(!same(q,dense(step.input,b,true)))return null;
 const e=trim(q.filter((_,i)=>i%2===0)),o=trim(q.filter((_,i)=>i%2===1));if(!o.length)o.push(0n);
 const g=dense(step.gcd,b,true),out=dense(step.output,b,true),c=dense([step.content],b,true)[0];
 if(!same(e,dense(step.even,b,true))||!same(o,dense(step.odd,b,true))||!same(g,polynomialGcd(e,o,b))||!same(out,primitive(out,b))||c===0n)return null;
 const product=multiply(q,q.map((a,i)=>i%2?-a:a),b);
 if(product.some((a,i)=>i%2&&a!==0n)||!same(product.filter((_,i)=>i%2===0),scale(multiply(g,out,b),c,b)))return null;
 return out;
}
function checkPacket(model,record,b){
 if(!record||!Array.isArray(record.steps)||record.steps.length!==2)return null;
 let q=model.q;for(const step of record.steps){q=checkStep(q,step,b);if(!q)return null;}
 if(!same(q,dense(record.denominator,b,true))||record.transient!==Math.ceil(model.h/4))return null;return q;
}
// This checker validates raw cross-products, reducedness, both mapping identities,
// gcd/radical and pseudo-division identities, then derives the stated conclusion.
// It does not trust a cached signature, supplied valuation, or positive flag.
function checkCertificate(c,source,target,b){
  if(!c||c.schema!==SCHEMA||c.id!=='UWS-01:four-lane-union-membership'||c.domain!==DOMAIN||c.grammar!==GRAMMAR||!['full','tail'].includes(c.mode)||c.source_identity!=='CONDITIONAL')return false;
  const bound=(a,d)=>a&&a.id===d.id&&a.offset===d.offset&&a.valuation===d.valuation&&same(a.p,d.p)&&same(a.q,d.q);
  if(!bound(source,c.source)||!bound(target,c.target))return false;
  if(c.union!=='causal rational full OR four-lane polynomial forward-shift packet in selected scope'||c.index_scope!=='fixed aligned-local models; archived offsets are preserved metadata, not absolute-index shifts'||c.evidence!=='EXACT algebraic endpoint decision, conditional on source-model binding; no explicit operator construction')return false;
  const s=checkCanonical(c.source,c.canonical.source,b),t=checkCanonical(c.target,c.canonical.target,b);if(!s||!t)return false;
  const sq=checkPacket(s,c.packets.source,b),tq=checkPacket(t,c.packets.target,b);if(!sq||!tq)return false;
  const g=dense(c.radical.gcd,b,true),rad=dense(c.radical.polynomial,b,true);
  if(!same(g,polynomialGcd(tq,derivative(tq,b),b))||!same(multiply(g,rad,b),tq))return false;
  const d=c.division,k=dense([d.scale],b,true)[0],quot=dense(d.quotient,b,true),rem=dense(d.remainder,b,true);
  if(k===0n||(!zero(rem)&&rem.length>=rad.length)||!same(scale(sq,k,b),add(multiply(rad,quot,b),rem,b)))return false;
  const causal=t.v===null||(s.v!==null&&t.v>=s.v),spectral=zero(rem),transient=c.packets.source.transient>=c.packets.target.transient,polynomial=spectral&&(c.mode==='tail'||transient),union=causal||polynomial;
  const expected={causalFull:causal,spectral,transient,polynomial,union};
  return Object.keys(expected).every(key=>c.predicates[key]===expected[key])&&c.type===(union?'membership':'obstruction');
}
export function verifyFourLaneCertificate(c,source=c?.source,target=c?.target){
 try{return checkCertificate(c,source,target,{n:0});}catch{return false;}
}
