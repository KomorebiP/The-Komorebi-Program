/* SBC-01 exact bounded browser producer. Author: Komorebi P.
 * No imports or dependencies. A separate checker must accept every public
 * result. Nonminimal packet denominators here are NOT membership signatures. */
export const CONSTRUCTOR_LIMITS=Object.freeze({input_degree:16,input_digits:64,coefficient_bits:4096,polynomial_degree:128,max_shift:3,max_degree:3,residual_degree:4,operator_columns:64,operations:3000000,deadline_ms:8000});
const MODEL_SHA='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8';
const ACCOUNTING='Disjoint JSON value bytes: source + target + operator + boundary + other_payload = full_payload. Boundary includes residuals and boundary values. Do not add the total to its components.';
const ENCODING='UTF-8 compact JSON; sorted keys; complete certificate includes this cost field';
const INTERPRETATIONS={causal:'The regular rational multiplier is exact for every local index n>=0; no finite correction is used.',full:'The source-only operator is exact for every local index n>=0; all residuals and cutoffs are zero.',tail:'The source-only operator is exact for lane m>=N. At earlier indices the printed DATA correction is required; it is not a source-only full-index construction.'};
const INTEGER=/^-?(?:0|[1-9][0-9]*)$/;
const ZERO=[0n,1n],ONE=[1n,1n];
const now=()=>globalThis.performance?.now?.()??Date.now();
const bitLength=n=>n===0n?0:(n<0n?-n:n).toString(2).length;
const trim=a=>{while(a.length>1&&a.at(-1)[0]===0n)a.pop();return a.length?a:[ZERO];};
const zero=a=>a.length===1&&a[0][0]===0n;
const wireQ=a=>a[1]===1n?String(a[0]):`${a[0]}/${a[1]}`;
const wire=a=>a.map(wireQ);
const fail=reason=>{throw Error(reason);};

function budget(limits){
 return {limits,start:now(),operations:0,rational_operations:0,peak_coefficient_bits:0,peak_polynomial_degree:0,
  spend(n=1){this.operations+=n;if(this.operations>this.limits.operations)fail('coefficient operation resource limit');if(this.operations===1||this.operations%64===0)this.time();},
  time(){if(now()-this.start>=this.limits.deadline_ms)fail('construction deadline resource limit');},
  degree(n){this.peak_polynomial_degree=Math.max(this.peak_polynomial_degree,n);if(n>this.limits.polynomial_degree)fail('intermediate polynomial degree resource limit');},
  coefficient(n,d){const bits=Math.max(bitLength(n),bitLength(d));this.peak_coefficient_bits=Math.max(this.peak_coefficient_bits,bits);if(bits>this.limits.coefficient_bits)fail('coefficient bit resource limit');},
  resources(){return {operations:this.operations,rational_operations:this.rational_operations,elapsed_ms:now()-this.start,peak_coefficient_bits:this.peak_coefficient_bits,peak_polynomial_degree:this.peak_polynomial_degree,limits:{...this.limits}};}};
}
function gcd(a,c,b){a=a<0n?-a:a;c=c<0n?-c:c;while(c!==0n){b.spend();[a,c]=[c,a%c];}return a;}
function rational(n,d,b){
 b.spend();if(d===0n)fail('zero rational denominator');if(n===0n){b.coefficient(0n,1n);return ZERO;}
 if(d<0n){n=-n;d=-d;}const g=gcd(n,d,b);n/=g;d/=g;b.coefficient(n,d);return [n,d];
}
function qadd(a,c,b){b.spend();b.rational_operations++;if(a[0]===0n)return c;if(c[0]===0n)return a;const g=gcd(a[1],c[1],b);return rational(a[0]*(c[1]/g)+c[0]*(a[1]/g),a[1]*(c[1]/g),b);}
function qneg(a,b){b.spend();return a[0]===0n?ZERO:[-a[0],a[1]];}
function qsub(a,c,b){return qadd(a,qneg(c,b),b);}
function qmul(a,c,b){
 b.spend();b.rational_operations++;if(a[0]===0n||c[0]===0n)return ZERO;
 const g=gcd(a[0],c[1],b),h=gcd(c[0],a[1],b);return rational((a[0]/g)*(c[0]/h),(a[1]/h)*(c[1]/g),b);
}
function qdiv(a,c,b){if(c[0]===0n)fail('division by zero coefficient');return qmul(a,[c[1]*(c[0]<0n?-1n:1n),c[0]<0n?-c[0]:c[0]],b);}
function add(a,c,b){b.degree(Math.max(a.length,c.length)-1);return trim(Array.from({length:Math.max(a.length,c.length)},(_,i)=>qadd(a[i]??ZERO,c[i]??ZERO,b)));}
function subtract(a,c,b){return add(a,c.map(v=>qneg(v,b)),b);}
function scale(a,c,b){return trim(a.map(v=>qmul(v,c,b)));}
function multiply(a,c,b){
 if(zero(a)||zero(c)){b.spend();return [ZERO];}b.degree(a.length+c.length-2);
 const out=Array(a.length+c.length-1).fill(ZERO);
 for(let i=0;i<a.length;i++)for(let j=0;j<c.length;j++)out[i+j]=qadd(out[i+j],qmul(a[i],c[j],b),b);
 return trim(out);
}
function derivative(a,b){return a.length===1?[ZERO]:trim(a.slice(1).map((v,i)=>qmul(v,[BigInt(i+1),1n],b)));}
function shiftPolynomial(a,k,b){if(zero(a))return [ZERO];b.degree(a.length+k-1);return Array(k).fill(ZERO).concat(a);}
function exactDivide(a,c,b){
 if(zero(c))fail('zero polynomial divisor');a=a.slice();const out=Array(Math.max(1,a.length-c.length+1)).fill(ZERO);
 while(!zero(a)&&a.length>=c.length){
  const k=a.length-c.length,v=qdiv(a.at(-1),c.at(-1),b);out[k]=v;
  for(let j=0;j<c.length;j++)a[k+j]=qsub(a[k+j],qmul(v,c[j],b),b);trim(a);
 }
 if(!zero(a))fail('lane extraction exact quotient failed');return trim(out);
}
function inputModel(model,b){
 if(!model||typeof model!=='object')fail('model object required');
 let id=model.id;
 if(typeof id==='string'){const match=/^(?:SINS:)?A([0-9]{6})$/.exec(id);if(!match)fail('six-digit model label required');id=Number(match[1]);}
 if(!Number.isSafeInteger(id)||id<0||id>=1000000||!Number.isSafeInteger(model.offset))fail('safe integer model ID and offset required');
 const parse=a=>{
  if(!Array.isArray(a)||a.length===0)fail('nonempty integer coefficient arrays required');
  if(a.length>b.limits.input_degree+1)fail('input polynomial degree resource limit');
  const parsed=trim(a.map(v=>{b.spend();if(typeof v!=='string')fail('integer coefficient strings required');if(v.length-(v[0]==='-'?1:0)>b.limits.input_digits)fail('input coefficient digit resource limit');if(!INTEGER.test(v))fail('integer coefficient strings required');return rational(BigInt(v),1n,b);}));b.degree(parsed.length-1);return parsed;
 };
 const p=parse(model.p),q=parse(model.q);if(q[0][0]===0n)fail('Q(0) must be nonzero');
 return {p,q,binding:{id:`SINS:A${String(id).padStart(6,'0')}`,archive_id:id,offset:model.offset,p:model.p.slice(),q:model.q.slice()}};
}
function doubled(q,b){
 const product=multiply(q,q.map((v,i)=>i%2?qneg(v,b):v),b);
 for(let i=1;i<product.length;i+=2)if(product[i][0]!==0n)fail('dyadic parity identity failed');
 const even=product.filter((_,i)=>i%2===0);return scale(even,qdiv(ONE,even[0],b),b);
}
function packet(model,b){
 const d=doubled(doubled(model.q,b),b);b.degree(4*(d.length-1));
 const lift=Array(4*(d.length-1)+1).fill(ZERO);d.forEach((v,i)=>lift[4*i]=v);
 const u=exactDivide(multiply(model.p,lift,b),model.q,b),us=Array.from({length:4},(_,r)=>{
  const out=[];for(let i=r;i<u.length;i+=4)out.push(u[i]);return trim(out);
 });
 return {d,us,wire:{denominator:wire(d),numerators:us.map(wire)}};
}
function solve(columns,rhs,b){
 const width=columns.length,degree=Math.max(0,...columns.map(p=>p.length-1),...rhs.map(p=>p.length-1));
 const matrix=Array.from({length:degree+1},(_,i)=>columns.concat(rhs).map(p=>p[i]??ZERO)),pivots=[];
 let row=0;
 for(let col=0;col<width&&row<matrix.length;col++){
  let pivot=row;while(pivot<matrix.length&&matrix[pivot][col][0]===0n){b.spend();pivot++;}
  if(pivot===matrix.length)continue;
  [matrix[row],matrix[pivot]]=[matrix[pivot],matrix[row]];const value=matrix[row][col];
  for(let j=col+1;j<width+4;j++)matrix[row][j]=qdiv(matrix[row][j],value,b);matrix[row][col]=ONE;
  for(let i=0;i<matrix.length;i++)if(i!==row&&matrix[i][col][0]!==0n){
   const factor=matrix[i][col];for(let j=col+1;j<width+4;j++)matrix[i][j]=qsub(matrix[i][j],qmul(factor,matrix[row][j],b),b);matrix[i][col]=ZERO;
  }
  pivots.push([row,col]);row++;
 }
 for(let i=0;i<matrix.length;i++)if(matrix[i].slice(0,width).every(v=>v[0]===0n)&&matrix[i].slice(width).some(v=>v[0]!==0n))fail('target outside declared finite operator/residual basis');
 const answers=Array.from({length:4},()=>Array(width).fill(ZERO));for(const [r,c] of pivots)for(let lane=0;lane<4;lane++)answers[lane][c]=matrix[r][width+lane];return answers;
}
function canonical(o){
 if(Array.isArray(o))return '['+o.map(canonical).join(',')+']';
 if(o&&typeof o==='object')return '{'+Object.keys(o).sort().map(k=>JSON.stringify(k)+':'+canonical(o[k])).join(',')+'}';
 return JSON.stringify(o);
}
function byteCount(o,b){const text=canonical(o);b.spend(Math.max(1,Math.ceil(text.length/64)));b.time();return new TextEncoder().encode(text).length;}
function chargeCosts(cert,b){
 const cost={source:byteCount(cert.source,b),target:byteCount(cert.target,b),operator:byteCount(cert.mode==='causal'?cert.causal:cert.operators,b),boundary:cert.mode==='causal'?0:byteCount(cert.residuals,b)+byteCount(cert.boundary,b),other_payload:0,full_payload:0,encoding:ENCODING,accounting:ACCOUNTING};
 cert.description_bytes=cost;const components=cost.source+cost.target+cost.operator+cost.boundary;
 for(let i=0;i<16;i++){
  const n=byteCount(cert,b),other=n-components;if(cost.full_payload===n&&cost.other_payload===other)return;
  cost.full_payload=n;cost.other_payload=other;
 }
 fail('description-byte fixed point failed');
}
function limitsFrom(options){
 const out={...CONSTRUCTOR_LIMITS},lower=options.limits??{};
 if(!lower||typeof lower!=='object'||Array.isArray(lower))fail('lower limits object required');
 for(const [key,value] of Object.entries(lower)){
  if(!Object.hasOwn(out,key)||!Number.isSafeInteger(value)||value<0||value>out[key])fail('caller limits may only lower documented caps');out[key]=value;
 }return out;
}
function common(source,target,mode,k,d,e){
 return {schema:'SBC01-operator-v1',record_id:`SBC01:operator:A${String(source.binding.archive_id).padStart(6,'0')}:A${String(target.binding.archive_id).padStart(6,'0')}:${mode}:k${k}:d${d}:e${e}:v1`,author:'Komorebi P.',mode,
  scope:mode==='tail'?'eventual aligned local index n>=0; fixed endpoints over Q; finite correction is DATA':'full aligned local index n>=0; fixed endpoints over Q',source_identity:'CONDITIONAL',models_sha256:MODEL_SHA,index_scope:'Aligned local index; original offsets are metadata, not absolute-index shifts.',source:source.binding,target:target.binding,interpretation:INTERPRETATIONS[mode]};
}
function causal(source,target,b){
 let n,d;
 if(zero(target.p)){n=[ZERO];d=[ONE];}
 else{
  if(zero(source.p))fail('zero source has no regular causal quotient for nonzero target');
  const vs=source.p.findIndex(v=>v[0]!==0n),vt=target.p.findIndex(v=>v[0]!==0n);if(vt<vs)fail('causal quotient is not regular at zero');
  n=trim(multiply(target.p,source.q,b).slice(vs));d=trim(multiply(target.q,source.p,b).slice(vs));
 }
 if(d[0][0]===0n)fail('causal denominator is not regular');
 const cert=common(source,target,'causal',0,0,0);cert.basis=null;cert.causal={numerator:wire(n),denominator:wire(d)};return cert;
}
function packetCertificate(source,target,mode,kmax,dmax,emax,b){
 const a=packet(source,b),t=packet(target,b),powers=[[ONE]];
 for(let i=1;i<=dmax+1;i++)powers.push(multiply(powers.at(-1),a.d,b));
 const commonDen=multiply(powers[dmax+1],t.d,b),columns=[],words=[],seen=new Set(),dp=derivative(a.d,b);
 for(let lane=0;lane<4;lane++){
  let shifted=a.us[lane];
  for(let k=0;k<=kmax;k++){
   let w=shifted;
   for(let d=0;d<=dmax;d++){
    const column=multiply(multiply(w,powers[dmax-d],b),t.d,b),key=wire(column).join(',');
    if(!zero(column)&&!seen.has(key)){seen.add(key);columns.push(column);words.push([lane,k,d]);if(columns.length>b.limits.operator_columns)fail('operator column resource limit');}
    if(d<dmax){const first=multiply(derivative(w,b),a.d,b),second=scale(multiply(w,dp,b),[BigInt(d+1),1n],b);w=shiftPolynomial(subtract(first,second,b),1,b);}
   }
   if(k<kmax){const constant=qdiv(shifted[0],a.d[0],b),numerator=subtract(shifted,scale(a.d,constant,b),b);if(numerator[0][0]!==0n)fail('forward-shift boundary failed');shifted=trim(numerator.slice(1));}
  }
 }
 const operatorCount=columns.length;
 if(mode==='tail')for(let e=0;e<=emax;e++)columns.push(shiftPolynomial(commonDen,e,b));
 const rhs=t.us.map(u=>multiply(u,powers[dmax+1],b)),answers=solve(columns,rhs,b);
 const operators=answers.map(answer=>words.flatMap(([source_lane,shift,degree],i)=>answer[i][0]===0n?[]:[{source_lane,shift,degree,coefficient:wireQ(answer[i])}]));
 const residuals=answers.map(answer=>mode==='tail'?wire(trim(answer.slice(operatorCount))):['0']);
 const degrees=residuals.map(e=>e.length===1&&e[0]==='0'?-1:e.length-1),thresholds=degrees.map(d=>d+1),n=Math.max(...thresholds),minimum=Math.max(0,...degrees.map((d,r)=>d<0?0:4*d+r+1));
 const cert=common(source,target,mode,kmax,dmax,emax);
 Object.assign(cert,{basis:{max_shift:kmax,max_degree:dmax,residual_degree:emax,nonzero_distinct_operator_columns:operatorCount},source_lanes:a.wire,target_lanes:t.wire,operators,residuals,
  boundary:{classification:'DATA; finite correction, not source-derived',lane_thresholds:thresholds,lane_cutoff:n,safe_local_cutoff:4*n,minimal_local_cutoff:minimum,values:residuals.map(e=>Array.from({length:n},(_,i)=>e[i]??'0')),minimality:'Cutoffs are minimal for these printed residuals; no optimality over other operators is asserted.'},identity:'B_r - sum c*theta^d*S^k*A_j = E_r in Q(z); E_r is the printed polynomial residual.'});
 return cert;
}
export function constructBrowserOperator(source,target,options={}){
 let b=budget({...CONSTRUCTOR_LIMITS});
 try{
  if(!options||typeof options!=='object'||Array.isArray(options))fail('constructor options object required');
  const limits=limitsFrom(options);b=budget(limits);b.spend();
  const mode=options.mode??'full';if(!['causal','full','tail'].includes(mode))fail('mode must be causal, full or tail');
  const a=inputModel(source,b),t=inputModel(target,b);let cert;
  if(mode==='causal')cert=causal(a,t,b);
  else{
   const k=options.max_shift??limits.max_shift,d=options.max_degree??limits.max_degree,e=mode==='tail'?(options.residual_degree??limits.residual_degree):0;
   if(!Number.isSafeInteger(k)||!Number.isSafeInteger(d)||!Number.isSafeInteger(e)||k<0||k>limits.max_shift||d<0||d>limits.max_degree||e<0||e>limits.residual_degree)fail('declared finite basis resource cap');
   cert=packetCertificate(a,t,mode,k,d,e,b);
  }
  chargeCosts(cert,b);b.time();return {status:'constructed',certificate:cert,resources:b.resources()};
 }catch(error){return {status:'unavailable',reason:error instanceof Error?error.message:String(error),resources:b.resources()};}
}
