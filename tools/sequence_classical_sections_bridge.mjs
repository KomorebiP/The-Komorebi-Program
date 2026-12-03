import assert from 'node:assert/strict';import {createHash} from 'node:crypto';
import {declaredWindow,declaredWindowCSV} from '../website/assets/sequence-declared-window.mjs';
let input='';for await(const chunk of process.stdin)input+=chunk;const data=JSON.parse(input),hash=v=>createHash('sha256').update(JSON.stringify(v)).digest('hex');let exact_values=0,rejected_mutations=0,boundary_windows=0;const results=createHash('sha256');
for(const entry of data.records){
 const prefix=await declaredWindow(entry,0,24),window=await declaredWindow(entry,24,48),actual=[...prefix.terms,...window.terms];assert.deepEqual(actual,data.expected[entry.id]);exact_values+=actual.length;results.update(JSON.stringify([entry.id,actual])+'\n');
 assert.equal(window.verified_prefix,24);assert.equal(window.census_membership,false);assert.equal(window.constructor_sha256.length,64);assert.equal(window.source_indices[0],24*entry.N+entry.j);assert.match(declaredWindowCSV(window),/^record_id,record_sha256,constructor_sha256,source_identity,index,source_index,exact_value/);
 for(const mutate of [r=>r.source_degrees[23]++,r=>r.section_constructor.seed='0',r=>{r.terms[0]=String(BigInt(r.terms[0])+1n);r.record_sha256=hash([r.id,r.collection,r.offset,r.index_symbol,r.terms,r.source_degrees]);}]){const r=structuredClone(entry);mutate(r);await assert.rejects(()=>declaredWindow(r,0,1));rejected_mutations++;}
}
for(const b of data.boundaries){const r=await declaredWindow(data.records.find(r=>r.id===b.id),b.start,b.count);assert.deepEqual(r.terms,b.expected);boundary_windows++;}
console.log(JSON.stringify({status:'PASS',records:data.records.length,exact_values,indices:[0,71],rejected_mutations,boundary_windows,result_sha256:results.digest('hex')}));
