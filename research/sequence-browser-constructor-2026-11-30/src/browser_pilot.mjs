/* Declared SBC-01 archive requests; invoked only by the bounded parent runner. */
import fs from 'node:fs';
import {runConstructionRequest} from '../website/assets/sequence-constructor-worker.mjs';
const args=Object.fromEntries(process.argv.slice(2).reduce((a,v,i,s)=>i%2===0?[...a,[v,s[i+1]]]:a,[]));
const selection=JSON.parse(fs.readFileSync(args['--pairs'],'utf8')),subset=JSON.parse(fs.readFileSync(args['--models'],'utf8'));
const models=new Map(subset.models.map(m=>[Number(m.id.slice(1)),m]));
const rows=[];let offsetMutations=0,wordMutations=0;
const clone=structuredClone;
function canonical(value){if(value===null||typeof value!=='object')return JSON.stringify(value);if(Array.isArray(value))return '['+value.map(canonical).join(',')+']';return '{'+Object.keys(value).sort().map(k=>JSON.stringify(k)+':'+canonical(value[k])).join(',')+'}';}
const bytes=value=>Buffer.byteLength(canonical(value),'utf8');
function recost(c){const d=c.description_bytes;d.source=bytes(c.source);d.target=bytes(c.target);d.operator=bytes(c.mode==='causal'?c.causal:c.operators);d.boundary=c.mode==='causal'?0:bytes(c.residuals)+bytes(c.boundary);for(let i=0;i<16;i++){const n=bytes(c),other=n-d.source-d.target-d.operator-d.boundary;if(d.full_payload===n&&d.other_payload===other)return;d.full_payload=n;d.other_payload=other;}throw Error('test cost fixed point');}
for(const entry of selection.requests){
 const source=models.get(entry.source),target=models.get(entry.target);const result=runConstructionRequest({kind:'construct',source,target,options:entry.options});
 const record={...entry,result};
 if(result.status==='constructed'){
  if(!result.verification?.valid||!result.verification.bindingsChecked)throw Error('Worker accepted unchecked certificate');
  const bad=clone(result.certificate);bad.source.offset++;recost(bad);const rejection=runConstructionRequest({kind:'verify',certificate:bad,source,target});if(rejection.status!=='rejected')throw Error('offset mutation accepted');offsetMutations++;
  if(entry.source===35&&entry.target===4766&&entry.expected_status==='constructed'){
   const changed=clone(result.certificate);let term=changed.operators.flat().find(t=>/^-?\d+$/.test(t.coefficient));if(!term)throw Error('word mutation fixture');term.coefficient=String(BigInt(term.coefficient)+1n);recost(changed);
   const rejected=runConstructionRequest({kind:'verify',certificate:changed,source,target});if(rejected.status!=='rejected')throw Error('word mutation accepted');wordMutations++;
  }
 }
 record.expected_matched=result.status===entry.expected_status;rows.push(record);
}
const out={schema:'SBC01-js-pilot-v1',record_id:'SBC01:js-pilot:v1',status:rows.every(r=>r.expected_matched)?'PASS':'INCOMPLETE',node:process.version,requests:rows.length,constructed:rows.filter(r=>r.result.status==='constructed').length,unavailable:rows.filter(r=>r.result.status==='unavailable').length,offset_mutations_rejected:offsetMutations,word_mutations_rejected:wordMutations,rows};
fs.writeFileSync(args['--output'],JSON.stringify(out,null,2)+'\n',{flag:'wx'});console.log(JSON.stringify({status:out.status,requests:out.requests,constructed:out.constructed,unavailable:out.unavailable,offsetMutations,wordMutations}));if(out.status!=='PASS')process.exitCode=1;
