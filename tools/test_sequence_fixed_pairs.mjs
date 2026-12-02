import test from 'node:test';
import assert from 'node:assert/strict';
import {bindAuthoredModel,bindArchivedModel,inspectFixedPair,verifyFixedPair,fixedEndpoint} from '../website/assets/sequence-fixed-pairs.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const entry=(id,p,q=['1'],offset=0)=>({id,offset,record_sha256:'a'.repeat(64),formulas:[{source:'proof.md'}],construction_model:{p,q}});
test('authored partial sum and inverse preserve model bindings, original arrays and local origins',async()=>{
 const source=await bindAuthoredModel(entry('SFA11-RC-01',['0','1'],['1','-1','-1'],-2));
 const target=await bindAuthoredModel(entry('SFA12-PS-01',['0','1'],['1','-2','0','1'],3));
 const result=await inspectFixedPair(source,target);assert.equal(result.status,'certified');assert.equal(await verifyFixedPair(result.certificate,{source,target}),true);
 assert.equal(result.certificate.source.offset,-2);assert.equal(result.certificate.target.offset,3);assert.equal(result.certificate.census_membership,false);
 const state=workspaceState({source:fixedEndpoint(source.binding),target:fixedEndpoint(target.binding)});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/',state)),state);
});
test('mixed archived endpoint keeps conditional identity while authored endpoint stays declared',async()=>{
 const source=bindArchivedModel({id:'A000079',offset:0,p:['1'],q:['1','-2']},'b'.repeat(64)),target=await bindAuthoredModel(entry('SFA11-RC-01',['0','1'],['1','-1','-1']));
 const r=await inspectFixedPair(source,target);assert.equal(r.status,'certified');assert.equal(r.certificate.source.binding.source_identity,'CONDITIONAL');assert.equal(r.certificate.target.binding.source_identity,'DECLARED');
 assert.equal('source_identity' in r.certificate.witness,false);
});
test('zero cases and valuation obstruction are checked from raw polynomials',async()=>{
 const zero=await bindAuthoredModel(entry('SFA11-RC-01',['0'])),one=await bindAuthoredModel(entry('SFA12-PS-01',['1']));
 for(const [a,b,allowed]of [[zero,one,false],[one,zero,true],[zero,zero,true]]){const r=await inspectFixedPair(a,b);assert.equal(r.allowed,allowed);assert.equal(await verifyFixedPair(r.certificate,{source:a,target:b}),true);}
 const stale={...one,valuation:null};assert.equal((await inspectFixedPair(stale,one)).allowed,true);
});
test('forged source bindings, changed models, domain changes and coefficient limits reject',async()=>{
 const source=await bindAuthoredModel(entry('SFA11-RC-01',['1'])),target=await bindAuthoredModel(entry('SFA12-PS-01',['1'],['1','-1']));const {certificate:c}=await inspectFixedPair(source,target);
 for(const change of [x=>x.target.binding.model_sha256='0'.repeat(64),x=>x.target.p[0]='2',x=>x.source.offset=8,x=>x.source.valuation=99,x=>x.source.canonical_object_id='forged',x=>x.scope='External identity proved',x=>x.witness.numerator[0]='9',x=>x.domain='Z/900Z',x=>x.grammar='modular',x=>x.census_membership=true]){const altered=structuredClone(c);change(altered);assert.equal(await verifyFixedPair(altered,{source,target}),false);}
 assert.equal(await verifyFixedPair(c),false);
 const isolated=structuredClone(c);isolated.source.binding.record_sha256='c'.repeat(64);assert.equal(await verifyFixedPair(isolated,{source,target}),false);assert.equal(source.binding.record_sha256,'a'.repeat(64));
 c.source.binding.record_sha256='d'.repeat(64);assert.equal(source.binding.record_sha256,'a'.repeat(64));assert.equal(await verifyFixedPair(c,{source,target}),false);
 assert.throws(()=>fixedEndpoint({...source.binding,model_sha256:undefined}));
 await assert.rejects(()=>bindAuthoredModel(entry('SFA11-RC-01',['1'],['0','1'])));
 assert.equal((await inspectFixedPair({...source,p:['1'.repeat(129)]},target)).status,'unavailable');
});
