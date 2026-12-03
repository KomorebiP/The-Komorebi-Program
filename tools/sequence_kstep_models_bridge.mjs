import {createHash} from 'node:crypto';import {declaredWindow} from '../website/assets/sequence-declared-window.mjs';
import {bindAuthoredModel,inspectFixedPair,verifyFixedPair} from '../website/assets/sequence-fixed-pairs.mjs';
let raw='';for await(const s of process.stdin)raw+=s;const data=JSON.parse(raw);let values=0,pairs=0,admitted=0,rejected=0,mutations=0;const batch=createHash('sha256');
for(const row of data.records){for(let start=0;start<256;start+=64){const r=await declaredWindow(row,start,64);if(JSON.stringify(r.terms)!==JSON.stringify(data.expected[row.id].slice(start,start+64)))throw Error('Independent window mismatch: '+row.id);values+=64;}const bad=structuredClone(row);bad.construction_model.q[bad.construction_model.q.length-1]=String(BigInt(bad.construction_model.q.at(-1))+1n);try{await declaredWindow(bad,128,8);}catch{mutations++;continue;}throw Error('Changed high-order coefficient accepted');}
let boundaryValues=0;for(const w of data.boundaries){const r=await declaredWindow(data.records.find(r=>r.id===w.id),w.start,w.expected.length);if(JSON.stringify(r.terms)!==JSON.stringify(w.expected))throw Error('Boundary window mismatch');boundaryValues+=r.terms.length;}
const models=await Promise.all(data.all_models.map(r=>bindAuthoredModel(r)));
for(let i=0;i<models.length;i++)for(let j=0;j<models.length;j++){
 if(i<36&&j<36)continue;const source=models[i],target=models[j],r=await inspectFixedPair(source,target);if(!await verifyFixedPair(r.certificate,{source,target}))throw Error('Pair verifier disagrees');batch.update(JSON.stringify([source.id,target.id,r.allowed])+'\n');pairs++;r.allowed?admitted++:rejected++;
 if(i>=36&&j===0){const bad=structuredClone(r.certificate);bad.source.binding.model_sha256='0'.repeat(64);if(await verifyFixedPair(bad,{source,target}))throw Error('Changed endpoint receipt accepted');mutations++;}
}
process.stdout.write(JSON.stringify({values,boundary_values:boundaryValues,pairs,admitted,excluded:rejected,prediction_sha256:batch.digest('hex'),rejected_mutations:mutations}));
