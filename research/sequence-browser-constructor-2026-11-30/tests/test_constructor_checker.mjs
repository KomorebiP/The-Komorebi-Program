import test from 'node:test';
import assert from 'node:assert/strict';
import {verifyBrowserOperator} from '../website/assets/sequence-constructor-checker.mjs';
const ACCOUNTING='Disjoint JSON value bytes: source + target + operator + boundary + other_payload = full_payload. Boundary includes residuals and boundary values. Do not add the total to its components.';
const MINIMAL='Cutoffs are minimal for these printed residuals; no optimality over other operators is asserted.';
const bind=(id,p,q=['1'],offset=0)=>({id:'SINS:A'+String(id).padStart(6,'0'),archive_id:id,offset,p,q});
const loaded=r=>({id:'A'+String(r.archive_id).padStart(6,'0'),offset:r.offset,p:r.p,q:r.q});
const canonical=x=>Array.isArray(x)?'['+x.map(canonical).join(',')+']':x!==null&&typeof x==='object'?'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+canonical(x[k])).join(',')+'}':JSON.stringify(x);
const bytes=x=>Buffer.byteLength(canonical(x),'utf8');
function cost(c){const a={source:bytes(c.source),target:bytes(c.target),operator:bytes(c.mode==='causal'?c.causal:c.operators),boundary:c.mode==='causal'?0:bytes(c.residuals)+bytes(c.boundary),other_payload:0,full_payload:0,encoding:'UTF-8 compact JSON; sorted keys; complete certificate includes this cost field',accounting:ACCOUNTING};c.description_bytes=a;for(let i=0;i<20;i++){const n=bytes(c),other=n-a.source-a.target-a.operator-a.boundary;if(n===a.full_payload&&other===a.other_payload)return c;a.full_payload=n;a.other_payload=other;}throw Error('test cost fixed point');}
function base(mode,source,target,k=0,d=0,e=0){return {schema:'SBC01-operator-v1',record_id:'SBC01:operator:A'+String(source.archive_id).padStart(6,'0')+':A'+String(target.archive_id).padStart(6,'0')+':'+mode+':k'+k+':d'+d+':e'+e+':v1',author:'Komorebi P.',mode,scope:mode==='tail'?'eventual aligned local index n>=0; fixed endpoints over Q; finite correction is DATA':'full aligned local index n>=0; fixed endpoints over Q',source_identity:'CONDITIONAL',models_sha256:'6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8',index_scope:'Aligned local index; original offsets are metadata, not absolute-index shifts.',source,target,basis:mode==='causal'?null:{max_shift:k,max_degree:d,residual_degree:e,nonzero_distinct_operator_columns:1},interpretation:{causal:'The regular rational multiplier is exact for every local index n>=0; no finite correction is used.',full:'The source-only operator is exact for every local index n>=0; all residuals and cutoffs are zero.',tail:'The source-only operator is exact for lane m>=N. At earlier indices the printed DATA correction is required; it is not a source-only full-index construction.'}[mode]};}
const packet=(num,den=['1'])=>({denominator:den,numerators:num});
const term=(j=0,k=0,d=0,c='1')=>({source_lane:j,shift:k,degree:d,coefficient:c});
function body(c,as,bs,ops,res,N=0,L=0){Object.assign(c,{source_lanes:as,target_lanes:bs,operators:ops,residuals:res,boundary:{classification:'DATA; finite correction, not source-derived',lane_thresholds:res.map(a=>a.every(x=>x==='0')?0:a.length),lane_cutoff:N,safe_local_cutoff:4*N,minimal_local_cutoff:L,values:res.map(a=>Array.from({length:N},(_,i)=>a[i]??'0')),minimality:MINIMAL},identity:'B_r - sum c*theta^d*S^k*A_j = E_r in Q(z); E_r is the printed polynomial residual.'});return cost(c);}
function onesFull(){const a=bind(1,['1'],['1','-1'],-9),b=bind(2,['1'],['1','-1'],13);return body(base('full',a,b),packet([['1'],['1'],['1'],['1']],['1','-1']),packet([['1'],['1'],['1'],['1']],['1','-1']),Array.from({length:4},()=>[term()]),[['0'],['0'],['0'],['0']]);}
function dataTail(){const a=bind(1,['1'],['1','-1']),b=bind(2,['2','0','0','0','-1'],['1','-1']);return body(base('tail',a,b,0,0,4),packet([['1'],['1'],['1'],['1']],['1','-1']),packet([['2','-1'],['2','-1'],['2','-1'],['2','-1']],['1','-1']),Array.from({length:4},()=>[term()]),[['1'],['1'],['1'],['1']],1,4);}
const changed=(c,fn)=>{const a=structuredClone(c);fn(a);return cost(a);};

test('causal integer cross-product is exact beyond Number precision and has no DATA',()=>{
 const a=bind(1,['9007199254740993123456789']),b=bind(2,['9007199254740993123456789']);const c=base('causal',a,b);c.causal={numerator:['1'],denominator:['1']};cost(c);
 assert.equal(verifyBrowserOperator(c,loaded(a),loaded(b)).valid,true);
 for(const fn of [c=>c.causal.numerator[0]='2',c=>c.causal.denominator[0]='0',c=>c.basis={},c=>c.residuals=[['1']]])assert.equal(verifyBrowserOperator(changed(c,fn)).valid,false);
});
test('two lane extractions and four full identities preserve literal bindings',()=>{
 const c=onesFull(),r=verifyBrowserOperator(c,loaded(c.source),loaded(c.target));assert.deepEqual(r,{valid:true,mode:'full',exactIdentities:4,rawBoundaryChecks:0,bindingsChecked:true});
 assert.equal(verifyBrowserOperator(c).bindingsChecked,false);
 const zero=changed(c,a=>a.source.p.push('0'));assert.equal(verifyBrowserOperator(zero).valid,true);assert.equal(verifyBrowserOperator(zero,loaded(c.source),loaded(c.target)).valid,false);
 for(const fn of [c=>c.source.offset++,c=>c.source.p[0]='2',c=>c.source_lanes.numerators[0][0]='2',c=>c.target_lanes.denominator=['1','-2']])assert.equal(verifyBrowserOperator(changed(c,fn),loaded(c.source),loaded(c.target)).valid,false);
});
test('theta weights output lane index and S removes the full-index boundary',()=>{
 const a=bind(1,['1'],['1','-1']),b=bind(2,['0','1'],['1','-2','1']);const c=base('full',a,b,0,1,0);c.basis.nonzero_distinct_operator_columns=2;
 body(c,packet([['1'],['1'],['1'],['1']],['1','-1']),packet([['0','4'],['1','3'],['2','2'],['3','1']],['1','-2','1']),Array.from({length:4},(_,r)=>r?[term(0,0,1,'4'),term(0,0,0,String(r))]:[term(0,0,1,'4')]),[['0'],['0'],['0'],['0']]);assert.equal(verifyBrowserOperator(c).valid,true);
 const shift=body(base('full',bind(3,['0','0','0','0','1']),bind(4,['1']),1,0,0),packet([['0','1'],['0'],['0'],['0']]),packet([['1'],['0'],['0'],['0']]),[[term(0,1)],[],[],[]],[['0'],['0'],['0'],['0']]);assert.equal(verifyBrowserOperator(shift).valid,true);
});
test('tail identity and independent raw-recurrence boundary are both required',()=>{
 const c=dataTail(),r=verifyBrowserOperator(c,loaded(c.source),loaded(c.target));assert.equal(r.valid,true);assert.equal(r.rawBoundaryChecks,4);
 for(const fn of [c=>c.residuals[0][0]='2',c=>c.boundary.values[0][0]='2',c=>c.boundary.minimal_local_cutoff=3,c=>c.boundary.lane_cutoff=2,c=>c.operators[0][0].coefficient='2',c=>c.operators[0][0].shift=4])assert.equal(verifyBrowserOperator(changed(c,fn)).valid,false);
 const finite=body(base('tail',bind(5,['0']),bind(6,['0','0','0','0','1']),0,0,4),packet([['0'],['0'],['0'],['0']]),packet([['0','1'],['0'],['0'],['0']]),[[],[],[],[]],[['0','1'],['0'],['0'],['0']],2,5);finite.basis.nonzero_distinct_operator_columns=0;cost(finite);assert.equal(verifyBrowserOperator(finite).valid,true);
});
test('mode, scope, identity, DATA and cost forgeries are rejected after retally',()=>{
 const c=dataTail();for(const fn of [c=>c.mode='full',c=>c.scope='full aligned local index n>=0; fixed endpoints over Q',c=>c.interpretation='full',c=>c.source_identity='EXACT',c=>c.boundary.classification='source-derived',c=>c.identity='prefix match',c=>c.models_sha256='wrong',c=>c.record_id='wrong'])assert.equal(verifyBrowserOperator(changed(c,fn)).valid,false);
 const a=onesFull();assert.equal(verifyBrowserOperator(changed(a,c=>c.residuals[0]=['1'])).valid,false);const bad=structuredClone(a);bad.description_bytes.operator++;assert.equal(verifyBrowserOperator(bad).valid,false);
});
test('rational syntax, booleans and frame/polynomial/bit caps fail without throwing',()=>{
 const c=onesFull();for(const value of ['1e5000','1/0','2/4','01','+1','-0'])assert.equal(verifyBrowserOperator(changed(c,a=>a.operators[0][0].coefficient=value)).valid,false);
 for(const fn of [c=>c.source.offset=true,c=>c.basis.max_degree=true,c=>c.source.p=['9'.repeat(65)],c=>c.source_lanes.denominator=Array(130).fill('1'),c=>c.operators[0][0].coefficient=(1n<<4097n).toString()])assert.equal(verifyBrowserOperator(changed(c,fn)).valid,false);
 assert.equal(verifyBrowserOperator(changed(c,a=>a.source.p=['9'.repeat(65)])).unavailable,true);
 assert.equal(verifyBrowserOperator(changed(c,a=>a.operators[0][0].coefficient='1e5000')).unavailable,undefined);
 const oversized=structuredClone(c);oversized.description_bytes.accounting='x'.repeat(5000);
 for(const bad of [null,undefined,{},[],{mode:'full'},oversized])assert.doesNotThrow(()=>assert.equal(verifyBrowserOperator(bad).valid,false));
});
