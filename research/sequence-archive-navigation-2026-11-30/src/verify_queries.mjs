/* Enumerate source-line query keys using the actual reader predicate. Komorebi P. */
import fs from 'node:fs';import path from 'node:path';import {fileURLToPath} from 'node:url';import {createHash} from 'node:crypto';import {gunzipSync} from 'node:zlib';
import {archivePlan,archiveMatch} from '../website/assets/sequence-archive-search-core.mjs';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..'),folder=process.argv[3]?path.resolve(process.argv[3]):path.join(root,'research/sequence-access-2026-11-30/data/archive'),manifest=JSON.parse(fs.readFileSync(path.join(folder,'manifest.json')));
const cases=[...Array.from({length:26},(_,notation)=>({id:'SAN-01:tag:'+notation,query:'',filters:{notation}})),
  {id:'SAN-01:name',query:'Fibonacci',filters:{field:'name'}},{id:'SAN-01:formula',query:'Fibonacci',filters:{field:'formula'}},
  {id:'SAN-01:combined',query:'generating function',filters:{}},{id:'SAN-01:literal',query:'G.f.: x / (1 - x - x^2).',filters:{field:'formula'}},
  {id:'SAN-01:range-tag',query:'',filters:{notation:8,bucket:0}},{id:'SAN-01:range-name',query:'prime',filters:{field:'name',bucket:20}},
  {id:'SAN-01:id',query:'A45',filters:{}},{id:'SAN-01:id-tag',query:'A45',filters:{notation:0}},
  {id:'SAN-01:conflict',query:'A45',filters:{bucket:1}},{id:'SAN-01:outside',query:'A999999',filters:{}},
  {id:'SAN-01:empty-range',query:'',filters:{bucket:40}},{id:'SAN-01:literal-regex-chars',query:'[x^n]',filters:{field:'formula'}}];
const work=cases.map(c=>({...c,plan:archivePlan(manifest,c.query,c.filters),hash:createHash('sha256'),lines:0,labels:0,last:-1}));
for(const shard of manifest.shards){
  const packed=fs.readFileSync(path.join(folder,shard.path));if(createHash('sha256').update(packed).digest('hex')!==shard.gzip_sha256)throw Error('Source gzip changed');const raw=gunzipSync(packed);if(createHash('sha256').update(raw).digest('hex')!==shard.sha256)throw Error('Source raw bytes changed');
  for(const r of JSON.parse(raw).records)for(const f of r.formulas)for(const c of work){if(!c.plan.shards.some(s=>s.bucket===shard.bucket)||!archiveMatch(r,f,c.plan))continue;c.hash.update(r.id+','+f.line+'\n');c.lines++;if(c.last!==r.id){c.labels++;c.last=r.id;}}
}
const report={record_id:'SAN-01:reader-query-enumeration',source_database_sha256:manifest.source_database.sha256,cases:work.map(c=>({id:c.id,query:c.query,filters:c.filters,lines:c.lines,labels:c.labels,ordered_keys_sha256:c.hash.digest('hex')}))};
const target=process.argv[2];if(!target)throw Error('Pass a new report path');fs.writeFileSync(target,JSON.stringify(report,null,2)+'\n',{flag:'wx'});console.log(JSON.stringify({cases:report.cases.length,status:'reader enumeration complete'}));
