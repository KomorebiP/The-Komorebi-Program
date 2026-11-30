import fs from 'node:fs';import path from 'node:path';import {gunzipSync} from 'node:zlib';import {createHash} from 'node:crypto';import assert from 'node:assert/strict';
import {formulaBlocks,blockParts} from '../website/assets/sequence-formula-blocks.mjs';
const folder=process.argv[2];let lines=0,labels=0,blocks=0,expressions=0;const shards=[];
for(let bucket=0;bucket<41;bucket++){
 const source=JSON.parse(gunzipSync(fs.readFileSync(path.join(folder,String(bucket).padStart(2,'0')+'.json.gz')))),digest=createHash('sha256');let count=0;
 for(const record of source.records){const grouped=formulaBlocks(record.formulas);assert.deepEqual(grouped.flatMap(b=>b.lines),record.formulas);for(const b of grouped){const parts=blockParts(b);assert.deepEqual(parts.flatMap(p=>p.lines),b.lines);expressions+=parts.filter(p=>p.kind==='expression').length;}
  digest.update(JSON.stringify([record.id,grouped.map(b=>[b.first,b.last,b.closed,b.reason])])+'\n');count+=grouped.length;lines+=record.formulas.length;labels++;
 }shards.push({bucket,blocks:count,boundaries_sha256:digest.digest('hex')});blocks+=count;
}
console.log(JSON.stringify({lines,labels,blocks,expression_segments:expressions,shards}));
