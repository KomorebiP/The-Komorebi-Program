import test from 'node:test';
import assert from 'node:assert/strict';
import {constructBrowserOperator,CONSTRUCTOR_LIMITS} from '../website/assets/sequence-constructor-core.mjs';
const model=(p,q=[1],id=1,offset=0)=>({id,offset,p:p.map(String),q:q.map(String)});
const stable=o=>Array.isArray(o)?'['+o.map(stable).join(',')+']':o&&typeof o==='object'?'{'+Object.keys(o).sort().map(k=>JSON.stringify(k)+':'+stable(o[k])).join(',')+'}':JSON.stringify(o);
const bytes=o=>Buffer.byteLength(stable(o),'utf8');
function costs(c){
 const v=c.description_bytes;assert.equal(v.full_payload,bytes(c));assert.equal(v.source,bytes(c.source));assert.equal(v.target,bytes(c.target));
 assert.equal(v.operator,bytes(c.mode==='causal'?c.causal:c.operators));assert.equal(v.boundary,c.mode==='causal'?0:bytes(c.residuals)+bytes(c.boundary));
 assert.equal(v.source+v.target+v.operator+v.boundary+v.other_payload,v.full_payload);
}
function construct(a,b,mode='full',extra={}){
 const before=structuredClone([a,b]),r=constructBrowserOperator(a,b,{mode,...extra});assert.equal(r.status,'constructed',JSON.stringify(r));
 assert.deepEqual([a,b],before);assert.ok(r.resources.operations<=CONSTRUCTOR_LIMITS.operations);assert.ok(r.resources.elapsed_ms<CONSTRUCTOR_LIMITS.deadline_ms);costs(r.certificate);return r;
}
// Independent small Fraction recurrence oracle: no producer arithmetic imports.
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
function frac(a,b=1n){if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
const parse=s=>{const [a,b='1']=String(s).split('/');return frac(BigInt(a),BigInt(b));};
const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>add(a,[-b[0],b[1]]);
const div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]);
const equal=(a,b)=>a[0]*b[1]===b[0]*a[1];
const z=[0n,1n];
function stream(p,q,count){
 p=p.map(parse);q=q.map(parse);const a=[];
 for(let n=0;n<count;n++){
  let v=p[n]??z;for(let j=1;j<q.length&&j<=n;j++)v=sub(v,mul(q[j],a[n-j]));a.push(div(v,q[0]));
 }return a;
}
function oracle(c,a,b){
 const aa=stream(a.p,a.q,80),bb=stream(b.p,b.q,64);let checks=0;
 if(c.mode==='causal'){
  const h=stream(c.causal.numerator,c.causal.denominator,64);
  for(let n=0;n<64;n++){let v=z;for(let j=0;j<=n;j++)v=add(v,mul(h[j],aa[n-j]));assert.ok(equal(v,bb[n]));checks++;}
 }else for(let r=0;r<4;r++)for(let m=0;m<16;m++){
  let v=z;for(const t of c.operators[r])v=add(v,mul(mul(parse(t.coefficient),[BigInt(m)**BigInt(t.degree),1n]),aa[4*(m+t.shift)+t.source_lane]));
  const residual=c.residuals[r][m]===undefined?z:parse(c.residuals[r][m]);assert.ok(equal(sub(bb[4*m+r],v),residual),`${r},${m}`);
  if(m>=c.boundary.lane_cutoff)assert.equal(residual[0],0n);checks++;
 }return checks;
}
test('causal quotient preserves raw bindings, offsets and exact nonunit constants',()=>{
 const a=model([0,0,3],[2,-2],'A000001',-7),b=model([0,0,0,5],[7,1],'A000002',11),r=construct(a,b,'causal');
 assert.equal(r.certificate.basis,null);assert.equal(r.certificate.causal.denominator[0],'21');assert.equal(oracle(r.certificate,a,b),64);
 assert.equal(r.certificate.source.offset,-7);assert.equal(r.certificate.target.offset,11);assert.equal(r.certificate.source_identity,'CONDITIONAL');
 assert.ok(!('residuals' in r.certificate));assert.ok(!('identity' in r.certificate));
 assert.equal(constructBrowserOperator(b,a,{mode:'causal'}).status,'unavailable');
});
test('zero endpoints distinguish causal/full from tail finite DATA',()=>{
 const a=model([0]),b=model([1,0,0,0,0,0,0,0,1],[1],2);
 assert.equal(constructBrowserOperator(a,b,{mode:'causal'}).status,'unavailable');assert.equal(constructBrowserOperator(a,b,{mode:'full'}).status,'unavailable');
 const tail=construct(a,b,'tail');assert.deepEqual(tail.certificate.operators,[[],[],[],[]]);assert.equal(tail.certificate.boundary.lane_cutoff,3);assert.equal(tail.certificate.boundary.safe_local_cutoff,12);assert.equal(tail.certificate.boundary.minimal_local_cutoff,9);assert.equal(oracle(tail.certificate,a,b),64);
 for(const mode of ['causal','full','tail']){construct(a,model([0],[1],2),mode);construct(model([7],[1,-1]),model([0],[1],2),mode);}
});
test('tail operator on a nonfinite target retains a nonzero transient correction',()=>{
 const a=model([0,1],[1,0,-1]),b=model([2,-1],[1,-1],2);
 assert.equal(constructBrowserOperator(a,b,{mode:'full'}).status,'unavailable');
 const r=construct(a,b,'tail');assert.equal(r.certificate.boundary.lane_cutoff,1);assert.deepEqual(r.certificate.residuals,[['1'],['0'],['0'],['0']]);assert.equal(oracle(r.certificate,a,b),64);
});
test('full forward shifts retain and remove source transients at the proper boundary',()=>{
 const a=model([2,0,0,0,-1],[1,-1]),b=model([1],[1,-1],2),r=construct(a,b);
 assert.equal(r.certificate.boundary.lane_cutoff,0);assert.ok(r.certificate.operators.some(row=>row.some(t=>t.shift>0)));assert.equal(oracle(r.certificate,a,b),64);
});
test('repeated roots and polynomial weights are solved over exact rationals',()=>{
 const a=model([2],[1,-1]),b=model([1],[1,-3,3,-1],2),r=construct(a,b);
 assert.ok(r.certificate.operators.some(row=>row.some(t=>t.degree===2)));assert.ok(r.certificate.operators.some(row=>row.some(t=>t.coefficient.includes('/'))));assert.equal(oracle(r.certificate,a,b),64);
});
test('nonminimal collided packet denominators and nonreduced raw presentations remain exact',()=>{
 const fixtures=[
  [model([0,1],[1,0,0,0,-1]),model([1],[1,-1],2)],
  [model([0,2,0,-2],[1,0,-2,0,1],1,-9),model([2,-1],[1,-1],2,13)],
  [model([1,1,0],[1,0,-1,0]),model([1],[1,-1],2)]
 ];
 for(const [a,b] of fixtures){const r=construct(a,b,'tail');assert.equal(oracle(r.certificate,a,b),64);assert.deepEqual(r.certificate.source.p,a.p);assert.deepEqual(r.certificate.source.q,a.q);}
});
test('residual degree four is attained by input x^16 and is not a free full correction',()=>{
 const a=model([0]),b=model(Array(16).fill(0).concat(1),[1],2),r=construct(a,b,'tail');
 assert.deepEqual(r.certificate.residuals[0],['0','0','0','0','1']);assert.equal(r.certificate.boundary.lane_cutoff,5);assert.equal(r.certificate.boundary.safe_local_cutoff,20);assert.equal(r.certificate.boundary.minimal_local_cutoff,17);
 assert.equal(constructBrowserOperator(a,b,{mode:'tail',residual_degree:3}).status,'unavailable');assert.equal(oracle(r.certificate,a,b),64);
});
test('bounded failures, malformed inputs and caps never become nonmembership results',()=>{
 const a=model([1]),b=model([1],[1,-2],2);
 for(const options of [{mode:'full'},{mode:'tail'},{mode:'bad'},{mode:'full',max_shift:4},{mode:'tail',residual_degree:5},{limits:{operations:0}},{limits:{deadline_ms:0}},{limits:{input_degree:0}},{limits:{input_digits:0}},{limits:{coefficient_bits:0}},{limits:{polynomial_degree:0}},{limits:{operator_columns:0}},{limits:{operations:3000001}},{limits:{unknown:1}},{limits:{toString:1}}]){
  const out=constructBrowserOperator(a,b,options);assert.equal(out.status,'unavailable',JSON.stringify(options));assert.ok(!('certificate' in out));assert.ok(typeof out.reason==='string');
 }
 const wrong=[{...a,p:[]},{...a,p:['1e300']},{...a,p:['1/2']},{...a,p:[1]},{...a,p:['0'.repeat(65)]},{...a,p:['9'.repeat(65)]},{...a,offset:1.5},{...a,id:'bad'},model([1],[0,1]),model(Array(18).fill(1))];
 for(const bad of wrong)assert.equal(constructBrowserOperator(bad,a).status,'unavailable');
 const limited=constructBrowserOperator(model([0,1],[1,-1,-1]),model([1],[1,-1,-1],2),{limits:{polynomial_degree:3}});assert.equal(limited.status,'unavailable');
});
