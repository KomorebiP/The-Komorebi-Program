/* Bound normalized reciprocal EGF windows. Komorebi P. */
export const RECIPROCAL_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/RECIPROCAL_WINDOWS.md';
const ATLAS_SOURCE='collection/demonstrations/SEQUENCE_SHAPES.html#reciprocal-growth';
const REGISTRY_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/62973b08e84a71db189423e1fff67de56409fc96/monographs/special-functions/supporting-sources/projector-special-functions-registry/Projector_Special_Functions_Registry.tex';
export const RECIPROCAL_WINDOW_LIMITS=Object.freeze({last:127,count:64,digits:10000,operations:3000000,deadline_ms:8000,source_degree:2032});
const exactKeys=(v,keys)=>v&&typeof v==='object'&&!Array.isArray(v)&&Object.keys(v).sort().join(',')===keys.split(',').sort().join(',');
const digest=async value=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(JSON.stringify(value)))),n=>n.toString(16).padStart(2,'0')).join('');
// Count increments are at most five. A 512-step threshold leaves overshoot
// safely inside the documented 1024-step deadline-check interval.
function budget(){let operations=0,next=512;const started=performance.now();return {tick(n=1){operations+=n;if(operations>RECIPROCAL_WINDOW_LIMITS.operations)throw Error('Reciprocal operation limit; this window is unavailable.');if(operations>=next){next=operations+512;if(performance.now()-started>RECIPROCAL_WINDOW_LIMITS.deadline_ms)throw Error('Reciprocal time limit; this window is unavailable.');}},get operations(){return operations;}};}
export function validateReciprocalRecord(e){
 const p=e?.construction_parameters,d=e?.reciprocal_constructor;
 if(e?.reciprocal_constructor_addition!==true||e.offset!==0||e.index_symbol!=='n'||e.constructor_source!==RECIPROCAL_SOURCE||e.construction_model)throw Error('A complete retained reciprocal EGF constructor is required.');
 if(!exactKeys(p,'kind,order,power')||p.kind!=='reciprocal-egf'||!Number.isSafeInteger(p.order)||p.order<2||p.order>16||!Number.isSafeInteger(p.power)||p.power<1||p.power>8||e.N!==p.order||e.power!==p.power)throw Error('Invalid reciprocal construction parameters.');
 const atlas=p.order<=8&&p.power<=3,id=atlas?'KSEQ-'+String((p.order-2)*3+p.power).padStart(6,'0'):'KFOR-R-'+String(p.order).padStart(2,'0')+'-'+String(p.power).padStart(2,'0');
 if(e.id!==id||e.kind!==(atlas?'reciprocal':'reciprocal power')||e.collection!==(atlas?'atlas':'formulas')||e.source!==(atlas?ATLAS_SOURCE:REGISTRY_SOURCE)||(!atlas&&e.degree!==p.order+'n'))throw Error('Reciprocal record, collection or defining source does not match its parameters.');
 if(!exactKeys(d,'type,seed,normalization')||d.type!=='signed-egf-inverse-power'||d.seed!=='1'||d.normalization!=='factorial-egf')throw Error('Invalid reciprocal EGF definition or normalization.');
 const size=atlas?64:24;if(!Array.isArray(e.terms)||e.terms.length!==size||e.terms.some(v=>typeof v!=='string'||!/^(0|-?[1-9]\d*)$/.test(v)||v.replace('-','').length>RECIPROCAL_WINDOW_LIMITS.digits))throw Error('The complete retained reciprocal prefix is required.');
 if(atlas?e.source_degrees!=null:JSON.stringify(e.source_degrees)!==JSON.stringify(Array.from({length:size},(_,n)=>p.order*n)))throw Error('Reciprocal source degrees or indexed record convention changed.');
 return p;
}
function values(N,r,last,cost){
 const a=[1n];for(let n=1;n<=last;n++){
  const weights=[1n];let b=1n;for(let t=1;t<=N*n;t++){b=b*BigInt(N*n-t+1)/BigInt(t);cost.tick(3);if(t%N===0)weights.push(b);}
  let value=0n;for(let k=1;k<=n;k++){value+=(k%2?1n:-1n)*BigInt(n+(r-1)*k)*weights[k]*a[n-k];cost.tick(5);}
  if(value%BigInt(n))throw Error('The normalized reciprocal recurrence has a nonintegral quotient.');value/=BigInt(n);cost.tick(2);
  if((value<0n?-value:value).toString().length>RECIPROCAL_WINDOW_LIMITS.digits)throw Error('Reciprocal coefficient-size limit; this window is unavailable.');a.push(value);
 }
 return a.map(String);
}
export async function reciprocalWindow(entry,start=0,count=24){
 const p=validateReciprocalRecord(entry);
 if(!Number.isSafeInteger(start)||start<0||!Number.isSafeInteger(count)||count<1||count>RECIPROCAL_WINDOW_LIMITS.count||start+count-1>RECIPROCAL_WINDOW_LIMITS.last)throw Error('Reciprocal windows support local indices 0..127 and 1..64 values.');
 const payload=[entry.id,entry.collection,entry.offset,entry.index_symbol,entry.terms,entry.source_degrees??null];
 if(await digest(payload)!==entry.record_sha256)throw Error('Stored reciprocal record receipt does not match its indexed values.');
 const cost=budget(),all=values(p.order,p.power,Math.max(entry.terms.length-1,start+count-1),cost);
 if(JSON.stringify(all.slice(0,entry.terms.length))!==JSON.stringify(entry.terms))throw Error('The retained reciprocal prefix disagrees with its full EGF constructor.');
 const definition=entry.reciprocal_constructor,constructor_sha256=await digest([entry.id,entry.collection,0,p.order,p.power,entry.source,RECIPROCAL_SOURCE,definition.type,definition.seed,definition.normalization]);
 return {engine:'SFA-20:reciprocal-egf-window',start,count,offset:start,terms:all.slice(start,start+count),integer:true,operations:cost.operations,record_id:'SINS-01:interactive:'+entry.id,sequence_id:entry.id,constructor_id:'SFA-20:constructor:'+entry.id,record_sha256:entry.record_sha256,constructor_sha256,source_identity:'DECLARED',verified_prefix:entry.terms.length,construction_parameters:structuredClone(p),record_receipt_payload:structuredClone(payload),source_degrees:Array.from({length:count},(_,i)=>p.order*(start+i)),normalization:'a(n)=('+p.order+'n)! [z^('+p.order+'n)] D_'+p.order+'(z)^(-'+p.power+')',proof_sources:[RECIPROCAL_SOURCE,entry.source],census_membership:false,scope:'Exact normalized reciprocal EGF values. Compressed n begins at 0; ordinary source degree is '+p.order+'n, with factorial normalization. The full '+entry.terms.length+'-term prefix and source receipt were checked. This is a declared EGF construction; no external sequence identity or archived census admission is inferred.'};
}
