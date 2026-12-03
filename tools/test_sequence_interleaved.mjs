import test from 'node:test';import assert from 'node:assert/strict';
import {INTERLEAVE_DEFAULT,interleaveConfig,interleaveValues,interleaveConnection,interleaveExamples} from '../website/assets/sequence-interleaved-core.mjs';
import {authoredWindow,authoredToolState,authoredCSV} from '../website/assets/sequence-authored-core.mjs';
import {bindAuthoredModel,fixedEndpoint} from '../website/assets/sequence-fixed-pairs.mjs';
import {workspaceState,readWorkspaceLink,workspaceLink} from '../website/assets/sequence-access-core.mjs';
const c={...INTERLEAVE_DEFAULT,d:1,r:0,q:1,u:2,v:0,weights:[1],alpha:[1],beta:[2]},prefix={...c,kind:'prefix'},{t,kind,...base}=c,a={...base,kind:'recurrence'};
test('alternating values preserve parity, zero weight, negative weights and exact large indices',()=>{
 assert.deepEqual(interleaveValues(c,8).values,[1n,1n,2n,3n,4n,7n,8n,15n]);assert.deepEqual(interleaveValues({...c,t:0},5).values,[1n,1n,2n,2n,4n]);assert.deepEqual(interleaveValues({...c,t:-1},8).values,[1n,1n,2n,1n,4n,3n,8n,5n]);
 const r=authoredWindow(c,64,64);assert.equal(r.terms[62],String(2n**63n));assert.equal(r.terms[63],String(2n**64n-1n));assert.match(authoredCSV(r),/""kind"":""interleave""/);assert.deepEqual(authoredToolState({config:c,start:64,count:64}).config,c);
});
test('invalid settings and windows reject without silently changing their meaning',()=>{
 for(const bad of [{...c,t:13},{...c,extra:1},{...c,kind:'prefix'},{...c,alpha:[]}])assert.throws(()=>interleaveConfig(bad));for(const count of [0,129,1.5])assert.throws(()=>interleaveValues(c,count));assert.throws(()=>authoredWindow(c,127,2));
});
test('ordered inputs and parity sections require complete matching source parameters',()=>{
 assert(interleaveConnection([a,prefix],c,'interleave'));assert(!interleaveConnection([prefix,a],c,'interleave'));assert(!interleaveConnection([a,{...prefix,t:-1}],c,'interleave'));assert(interleaveConnection(c,a,'parity-section',0));assert(interleaveConnection(c,prefix,'parity-section',1));assert(!interleaveConnection(c,a,'parity-section',1));assert(!interleaveConnection(c,prefix,'parity-section',2));
 const wrap=(p,values)=>({construction_parameters:p,example_window:{offset:0,terms:values.map(String)}}),sources=[wrap(a,[1,2,4]),wrap(prefix,[1,3,7])],target=wrap(c,[1,1,2,3,4,7]);const edge={operator_type:'interleave',input_records:sources,target_record:target,examples:[{target_index:3,input_slot:1,source_index:1}]};assert.equal(interleaveExamples(edge)[0].value,'3');for(const change of [r=>r.examples[0].input_slot=0,r=>r.examples[0].source_index=2,r=>r.target_record.example_window.terms[3]='9']){const bad=structuredClone(edge);change(bad);assert.deepEqual(interleaveExamples(bad),[]);}
});
test('new fixed records keep separate model receipts in workspace links',async()=>{
 const m=await bindAuthoredModel({id:'SFA14-IL-01',offset:0,record_sha256:'a'.repeat(64),construction_model:{p:['1','1','-1'],q:['1','0','-3','0','2']},formulas:[{source:'INTERLEAVED.md'}]});const endpoint=fixedEndpoint(m.binding),state=workspaceState({source:endpoint,target:endpoint});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.com/',state)),state);assert.equal(m.binding.source_identity,'DECLARED');
});
