import test from 'node:test';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';
import {kstepModel,validateKstepRecord,KSTEP_MODEL_SOURCE} from '../website/assets/sequence-kstep-models.mjs';
import {declaredWindow,declaredWindowCSV} from '../website/assets/sequence-declared-window.mjs';
import {bindAuthoredModel,fixedEndpoint,inspectFixedPair,verifyFixedPair} from '../website/assets/sequence-fixed-pairs.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const hash=r=>createHash('sha256').update(JSON.stringify([r.id,r.collection,r.offset,r.index_symbol,r.terms,r.source_degrees])).digest('hex');
function fixture(power=2){
 const f=[1n,1n];for(let n=2;n<80;n++)f.push(f[n-1]+f[n-2]);const values=power===1?f:f.map((_,n)=>f.slice(0,n+1).reduce((s,a,j)=>s+a*f[n-j],0n)),params={kind:'rational-kstep',order:2,power,weight:1,seed:'tail'};
 const r={id:'KFOR-LR-02-0'+power+'-01',kind:'k-step reciprocal power',offset:0,index_symbol:'n',collection:'formulas',recurrence_order:2,power,weight:1,linear_addition:true,kstep_model_addition:true,model_source:KSTEP_MODEL_SOURCE,construction_parameters:params,construction_model:kstepModel(params),terms:values.slice(0,24).map(String),source_degrees:Array.from({length:24},(_,i)=>i),formulas:[{source:'RATIONAL_KSTEP_MODELS.md'}]};r.record_sha256=hash(r);return {r,values};
}
test('the retained model has the full constant recurrence and source-bound exact extension',async()=>{
 const {r,values}=fixture();assert.deepEqual(r.construction_model.q,['1','-2','-1','2','1']);assert.deepEqual(r.construction_model.seeds,['1','2','5','10']);
 const w=await declaredWindow(r,64,8);assert.deepEqual(w.terms,values.slice(64,72).map(String));assert.equal(w.source_identity,'DECLARED');assert.equal(w.verified_prefix,24);assert.match(w.model_sha256,/^[a-f0-9]{64}$/);assert.match(declaredWindowCSV(w),/model_sha256,source_identity,index,exact_value/);assert.match(declaredWindowCSV(w),/"64"/);
 w.record_receipt_payload[4][0]='99';w.original_model.q[0]='2';assert.equal(r.terms[0],'1');assert.equal(r.construction_model.q[0],'1');
});
test('changed models, omitted parameters, origins, seeds, stored terms and receipts reject',async()=>{
 const {r}=fixture();for(const change of [x=>x.construction_model.q[3]='9',x=>delete x.construction_parameters.weight,x=>x.offset=1,x=>x.construction_model.seeds[0]='2',x=>x.construction_model.homogeneous_start=3,x=>x.record_sha256='0'.repeat(64),x=>{x.terms[0]='2';x.record_sha256=hash(x);},x=>x.construction_parameters.power=3,x=>x.source_degrees[0]=1]){const b=structuredClone(r);change(b);await assert.rejects(()=>declaredWindow(b,64,8));}
 assert.throws(()=>validateKstepRecord({...r,id:'KFOR-LR-99-02-01'}));await assert.rejects(()=>declaredWindow(r,4097,1));await assert.rejects(()=>declaredWindow(r,0,65));
});
test('standard zero prefixes cannot be silently replaced by the nonzero tail',async()=>{
 const p={kind:'rational-kstep',order:7,power:1,weight:1,seed:'standard'},m=kstepModel(p);assert.deepEqual(m.p,['0','0','0','0','0','0','1']);assert.deepEqual(m.seeds,['0','0','0','0','0','0','1']);const r={id:'KFOR-KB-07',kind:'k-bonacci',offset:0,linear_addition:true,kstep_model_addition:true,model_source:KSTEP_MODEL_SOURCE,recurrence_order:7,power:1,weight:1,construction_parameters:p,construction_model:m};assert.deepEqual(validateKstepRecord(r).p,m.p);assert.throws(()=>validateKstepRecord({...r,construction_model:{...m,p:['1']}}));
});
test('new endpoints keep their declaration and model receipts in pair certificates and links',async()=>{
 const {r}=fixture(),source=await bindAuthoredModel(r),target=await bindAuthoredModel(fixture(1).r),result=await inspectFixedPair(source,target);assert.equal(await verifyFixedPair(result.certificate,{source,target}),true);assert.equal(result.certificate.census_membership,false);const a=fixedEndpoint(source.binding),b=fixedEndpoint(target.binding),s=workspaceState({source:a,target:b});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.com/',s)),s);
});
