/* Exact source-bound windows for retained rational declarations. Komorebi P. */
import {validateKstepRecord} from './sequence-kstep-models.mjs';
import {bindAuthoredModel} from './sequence-fixed-pairs.mjs';
import {modelWindow,WINDOW_LIMITS} from './sequence-workspace-core.mjs';
const digest=async value=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(JSON.stringify(value)))),n=>n.toString(16).padStart(2,'0')).join('');
export async function declaredWindow(entry,start=0,count=24){
 validateKstepRecord(entry);
 const size=entry.id.startsWith('KFOR-KB-')?48:24;
 if(entry.collection!=='formulas'||entry.index_symbol!=='n'||!Array.isArray(entry.terms)||entry.terms.length!==size||entry.terms.some(v=>typeof v!=='string'||! /^-?(0|[1-9]\d*)$/.test(v)||v.length>10000)||JSON.stringify(entry.source_degrees)!==JSON.stringify(Array.from({length:size},(_,i)=>i)))throw Error('The complete indexed k-step source record is required.');
 const payload=[entry.id,entry.collection,entry.offset,entry.index_symbol,entry.terms,entry.source_degrees];if(await digest(payload)!==entry.record_sha256)throw Error('Stored record receipt does not match its indexed values.');
 const model=await bindAuthoredModel(entry),prefix=modelWindow(model,0,size);if(!prefix.integer||JSON.stringify(prefix.terms)!==JSON.stringify(entry.terms))throw Error('The retained source prefix disagrees with its declared rational model.');
 const window=modelWindow(model,start,count);if(prefix.operations+window.operations>WINDOW_LIMITS.operations)throw Error('Declared model window operation limit.');
 return {...window,engine:'SFA-15:declared-model-window',operations:prefix.operations+window.operations,record_id:model.binding.record_id,record_sha256:entry.record_sha256,model_sha256:model.binding.model_sha256,source_identity:'DECLARED',verified_prefix:size,construction_parameters:structuredClone(entry.construction_parameters),original_model:{id:model.id,offset:model.offset,p:model.p,q:model.q},record_receipt_payload:structuredClone(payload),proof_sources:model.binding.proof_sources,scope:'Exact coefficients of the retained k-step declaration. Its complete constructor, indexed record receipt and entire stored prefix were checked before extension. Local n starts at zero. No external sequence identity or archived census admission is inferred.'};
}
export function declaredWindowCSV(r){
 if(r?.engine!=='SFA-15:declared-model-window'||!Array.isArray(r.terms))throw Error('Calculate a bound model window first.');
 const quote=v=>'"'+String(v).replaceAll('"','""')+'"';return ['record_id,record_sha256,model_sha256,source_identity,index,exact_value',...r.terms.map((v,i)=>[r.record_id,r.record_sha256,r.model_sha256,r.source_identity,r.offset+i,v].map(quote).join(','))].join('\r\n')+'\r\n';
}
