/* Offline arithmetic checking; optional fixed-catalogue binding. Komorebi P. */
import fs from 'node:fs';import {gunzipSync} from 'node:zlib';import {createHash} from 'node:crypto';
import {verifyUnionCertificate} from '../website/assets/sequence-union-certificate.mjs';
import {MODEL_SHA256} from '../website/assets/sequence-union-query-core.mjs';
try{
  const file=process.argv[2];if(!file)throw Error('Pass certificate JSON and optional --models rational-models.jsonl.gz.');
  if(fs.statSync(file).size>4194304)throw Error('Certificate exceeds the 4 MiB checker bound.');
  const c=JSON.parse(fs.readFileSync(file));let source=c.source,target=c.target,archived_bindings=false;
  if(process.argv[3]){
    if(process.argv[3]!=='--models'||!process.argv[4])throw Error('Use --models with the pinned archive.');
    const packed=fs.readFileSync(process.argv[4]);if(createHash('sha256').update(packed).digest('hex')!==MODEL_SHA256)throw Error('Model archive SHA256 mismatch.');
    const exact=(key,value,context)=>{if(typeof value==='number'&&!Number.isSafeInteger(value)){if(!/^-?(0|[1-9]\d*)$/.test(context?.source||''))throw Error('Unsupported noninteger numeric token.');return context.source;}return value;};
    const rows=gunzipSync(packed).toString('utf8').trim().split('\n').map(line=>JSON.parse(line,exact)),lookup=new Map(rows.map(r=>['A'+String(r.id).padStart(6,'0'),r]));
    const bind=model=>{const r=lookup.get(model?.id);if(!r)throw Error('Certificate label is outside the pinned catalogue.');const p=r.p.map(String),q=r.q.map(String),valuation=p.findIndex(x=>x!=='0');return {id:model.id,offset:r.offset,p,q,valuation:valuation<0?null:valuation};};
    source=bind(source);target=bind(target);archived_bindings=true;
  }
  if(!verifyUnionCertificate(c,source,target))throw Error('Union arithmetic component or model binding rejected.');
  console.log(JSON.stringify({status:'PASS',scope:c.scope,allowed:c.allowed,archived_bindings,source_identity:'CONDITIONAL',interpretation:'Fixed-model arithmetic only; catalogue equality, when checked, does not prove an OEIS source identity.'}));
}catch(error){console.error(error.message);process.exitCode=1;}
