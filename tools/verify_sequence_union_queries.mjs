/* Enumerate the actual browser query results under a declared finite selection. Komorebi P. */
import fs from 'node:fs';import path from 'node:path';import {fileURLToPath} from 'node:url';import {createHash} from 'node:crypto';
import {prepareUnionIndex,classifyUnionPair,unionTargets,UNION_MODULI,UNION_SCOPES} from '../website/assets/sequence-union-query-core.mjs';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..'),folder=process.argv[4]||path.join(root,'research/sequence-workspace-2026-11-29/data');
const selection=JSON.parse(fs.readFileSync(process.argv[2])),target=process.argv[3];if(!target)throw Error('Pass selection JSON, fresh output JSON, and optional index directory.');
const lane=JSON.parse(fs.readFileSync(path.join(folder,'lane-index.json'))),mod=JSON.parse(fs.readFileSync(path.join(folder,'modular-membership-index.json'))),index=prepareUnionIndex(lane,mod);
const hash=ids=>createHash('sha256').update(ids.map(id=>id+'\n').join('')).digest('hex'),targets=[];
for(const source of selection.sources)for(const scope of UNION_SCOPES){const ids=unionTargets(index,source,scope);targets.push({source,scope,count:ids.length,ordered_ids_sha256:hash(ids)});}
const mask=(items,key)=>items.reduce((n,r,i)=>n+(r[key]?2**i:0),0),pairs=[];
for(const [source,target]of selection.pairs){const c=classifyUnionPair(index,source,target,'modular-any');pairs.push([source,target,mask(c.moduli,'admitted'),mask(c.moduli,'eligible'),c.rational.causalFull,c.rational.full,c.rational.tail,...UNION_SCOPES.map(scope=>classifyUnionPair(index,source,target,scope).allowed)]);}
const result={record_id:'SUQ-01:browser-query-enumeration',source_models_sha256:lane.source_models_sha256,moduli:UNION_MODULI,scopes:UNION_SCOPES,source_count:selection.sources.length,target_population:index.modular.ids.length,pair_cases:pairs.length,targets,pairs};
fs.writeFileSync(target,JSON.stringify(result,null,2)+'\n',{flag:'wx'});console.log(JSON.stringify({status:'enumerated',target_sets:targets.length,pair_cases:pairs.length}));
