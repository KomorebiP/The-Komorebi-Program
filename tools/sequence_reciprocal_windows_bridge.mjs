import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {reciprocalWindow,RECIPROCAL_SOURCE} from '../website/assets/sequence-reciprocal-windows.mjs';
let text='';for await(const chunk of process.stdin)text+=chunk;const data=JSON.parse(text),sha=v=>createHash('sha256').update(JSON.stringify(v)).digest('hex');
let exact_values=0,rejected_mutations=0;
for(const e of data.records){
 const a=await reciprocalWindow(e,0,64),b=await reciprocalWindow(e,64,32);assert.deepEqual([...a.terms,...b.terms],data.expected[e.id]);assert.equal(a.verified_prefix,e.terms.length);assert.equal(a.record_sha256,e.record_sha256);assert.equal(a.model_sha256,undefined);assert.equal(a.census_membership,false);assert.deepEqual([...a.source_degrees,...b.source_degrees],Array.from({length:96},(_,n)=>e.N*n));
 const d=e.reciprocal_constructor;assert.equal(a.constructor_sha256,sha([e.id,e.collection,0,e.N,e.power,e.source,RECIPROCAL_SOURCE,d.type,d.seed,d.normalization]));exact_values+=96;
 for(const mutate of [r=>r.constructor_source='https://example.com/',r=>r.construction_parameters.order=17,r=>{r.terms[1]='99';r.record_sha256=sha([r.id,r.collection,r.offset,r.index_symbol,r.terms,r.source_degrees??null]);}]){const copy=structuredClone(e);mutate(copy);await assert.rejects(()=>reciprocalWindow(copy,64,1));rejected_mutations++;}
}
for(const b of data.boundaries){const e=data.records.find(r=>r.id===b.id);assert.deepEqual((await reciprocalWindow(e,b.start,b.count)).terms,b.expected);}
console.log(JSON.stringify({status:'PASS',records:data.records.length,exact_values,rejected_mutations,boundary_windows:data.boundaries.length}));
