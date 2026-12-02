/* Exact cross-language audit output, not certificate discovery. Komorebi P. */
import fs from 'node:fs';import path from 'node:path';import {formulaWindow} from '../website/assets/sequence-formula-calculator-core.mjs';
const target=process.argv[2];if(!target)throw Error('Provide an output JSON path.');
const rows=fs.readFileSync(new URL('../research/sequence-contextual-formulas-2026-12-01/data/candidates.jsonl',import.meta.url),'utf8').trim().split('\n').map(JSON.parse).filter(r=>r.model),results=[];
for(const row of rows){const first=Number(row.model.first_index);for(const [start,count]of [[first,64],[first+73,8]])results.push(await formulaWindow(row,start,count));}
fs.mkdirSync(path.dirname(target),{recursive:true});fs.writeFileSync(target,JSON.stringify({record_id:'SFA-10:browser-arithmetic',status:'PASS',declarations:rows.length,windows:results})+'\n');
console.log(JSON.stringify({status:'PASS',declarations:rows.length,windows:results.length,values:results.reduce((n,r)=>n+r.count,0)}));
