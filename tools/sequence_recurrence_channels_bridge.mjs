import assert from 'node:assert/strict';
import {channelValues,channelPreset,channelConnection,binomialExamples} from '../website/assets/sequence-recurrence-channels-core.mjs';
import {authoredWindow,authoredRecordWindow} from '../website/assets/sequence-authored-core.mjs';
let raw='';for await(const part of process.stdin)raw+=part;const data=JSON.parse(raw);let values=0,windows=0,rows=0;
for(const item of data.cases){
 assert.deepEqual(channelValues(item.config,128).values.map(String),item.expected,item.name);values+=128;
 for(const start of [0,64]){const report=authoredWindow(item.config,start,64);assert.deepEqual(report.terms,item.expected.slice(start,start+64),item.name);windows++;}
}
const byId=new Map(data.records.map(r=>[r.id,r]));
for(const target of data.records){
 assert.deepEqual(channelPreset(target),target.construction_parameters);
 const result=authoredRecordWindow(target,64,64);assert.deepEqual(result.terms,channelValues(target.construction_parameters,128).values.slice(64).map(String));
 for(const edge of target.library_relations){
  const source=byId.get(edge.source_id),row={...edge,source_record:{channel_parameters:source.construction_parameters,example_window:{offset:0,terms:source.terms}},target_record:{channel_parameters:target.construction_parameters,example_window:{offset:0,terms:target.terms}}};
  assert.ok(channelConnection(source.construction_parameters,target.construction_parameters,edge.shift));
  assert.equal(binomialExamples(row).length,4);rows+=4;
  for(const mutate of [r=>r.shift++,r=>r.examples[1].summands[0].coefficient='99',r=>r.examples[1].summands.pop(),r=>r.source_record.example_window.offset=1,r=>r.target_record.channel_parameters.u++]){const bad=structuredClone(row);mutate(bad);assert.deepEqual(binomialExamples(bad),[]);}
 }
}
process.stdout.write(JSON.stringify({status:'PASS',values,windows,presets:data.records.length,worked_rows:rows,rejected_relation_mutations:data.records.length*5}));
