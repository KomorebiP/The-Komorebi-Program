import assert from 'node:assert/strict';
import {prefixValues,prefixPreset,prefixExamples} from '../website/assets/sequence-prefix-sums-core.mjs';
import {authoredWindow,authoredRecordWindow} from '../website/assets/sequence-authored-core.mjs';
import {formulaLibrary} from '../website/assets/sequence-formula-library.mjs';
import {recordRelations,relationExamples} from '../website/assets/sequence-record-reading.mjs';
import {simplifyRational,verifyReduction} from '../website/assets/sequence-rational-reduction.mjs';
let raw='';for await(const part of process.stdin)raw+=part;const data=JSON.parse(raw);let values=0,windows=0,rows=0,rejected=0;
for(const item of data.cases){assert.deepEqual(prefixValues(item.config,128).values.map(String),item.expected,item.name);values+=128;for(const start of [0,64]){assert.deepEqual(authoredWindow(item.config,start,64).terms,item.expected.slice(start,start+64));windows++;}}
const entries=data.records,discovery=entries.map(r=>({id:r.id,record_id:'SINS-01:interactive:'+r.id,collection:'interactive',title:r.title,oeis:[]})),library=formulaLibrary(entries,discovery);
for(const record of entries.filter(r=>r.prefix_sum_addition)){
 assert.deepEqual(prefixPreset(record),record.construction_parameters);assert.equal(authoredRecordWindow(record,64,64).terms.length,64);
 const profile=recordRelations(discovery.find(r=>r.id===record.id),library,{edges:[]});assert.equal(profile.declared.length,2);
 for(const relation of profile.declared){const examples=relationExamples(relation);assert.equal(examples.length,4);rows+=4;
  for(const mutate of [r=>r.weight++,r=>r.examples[0].summands[0].coefficient='9',r=>r.source_record.example_window.offset=1,r=>r.examples[0].target_index=-1,r=>r.target_record.construction_parameters.u++]){const bad=structuredClone(relation);mutate(bad);assert.deepEqual(prefixExamples(bad),[]);rejected++;}
 }
}
const reductions=[];
for(const model of data.models){const result=simplifyRational(model);assert.equal(result.status,'certified');assert.ok(verifyReduction(result.certificate,model));reductions.push(result.certificate);}
process.stdout.write(JSON.stringify({status:'PASS',values,windows,worked_rows:rows,rejected_relation_mutations:rejected,reductions}));
