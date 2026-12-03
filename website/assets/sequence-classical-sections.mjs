/* Exact source-bound classical sections, outside the P/Q census. Komorebi P. */
export const CLASSICAL_SECTION_SOURCE='https://github.com/KomorebiP/The-Komorebi-Program/blob/main/research/sequence-closed-forms/CLASSICAL_SECTIONS.md';
export const CLASSICAL_SECTION_PARENTS=Object.freeze({catalan:'KSEQ-000034','central-binomial':'KSEQ-000035',factorial:'KSEQ-000024',bell:'KSEQ-000022',fubini:'KSEQ-000023'});
export const CLASSICAL_SECTION_LIMITS=Object.freeze({start:4096,count:64,ratio_source:8192,stirling_source:1024,digits:10000,operations:3000000,deadline_ms:8000});
const integer=/^(0|[1-9]\d*)$/;
const digest=async v=>Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(JSON.stringify(v)))),n=>n.toString(16).padStart(2,'0')).join('');
const keys=(v,names)=>v&&typeof v==='object'&&!Array.isArray(v)&&Object.keys(v).sort().join(',')===names.split(',').sort().join(',');
function budget(){let operations=0,next=1024;const start=performance.now();return {tick(n=1){operations+=n;if(operations>CLASSICAL_SECTION_LIMITS.operations)throw Error('Section operation limit; this window is unavailable.');if(operations>=next){next=operations+1024;if(performance.now()-start>CLASSICAL_SECTION_LIMITS.deadline_ms)throw Error('Section time limit; this window is unavailable.');}},get operations(){return operations;}};}
function ratio(kind,m,N,cost){let u=1n,d=1n;for(let h=1;h<=(kind==='factorial'?N:2*N);h++){u*=BigInt((kind==='factorial'?m:2*m)+h);cost.tick();}if(kind!=='factorial')for(let h=1;h<=N;h++){d*=BigInt(m+h)*BigInt(m+h+(kind==='catalan'?1:0));cost.tick(2);}return [u,d];}
function values(kind,N,j,indices,cost){
 const last=indices.at(-1),result=new Map(),wanted=new Set(indices),max=N*last+j,stirling=['bell','fubini'].includes(kind);
 const sourceLimit=stirling?CLASSICAL_SECTION_LIMITS.stirling_source:CLASSICAL_SECTION_LIMITS.ratio_source;
 if(max>sourceLimit)throw Error('Section source-index limit: this window reaches '+max+'; '+kind+' supports source indices 0..'+sourceLimit+'. Reduce the local start or count; the original source index is '+N+'n+'+j+'.');
 if(stirling){
  let row=[1n];const weights=[1n];for(let k=1;k<=max;k++){weights.push(kind==='fubini'?weights.at(-1)*BigInt(k):1n);cost.tick();}
  for(let m=0;m<=max;m++){
   if(m>=j&&(m-j)%N===0&&wanted.has((m-j)/N)){let value=0n;for(let k=0;k<row.length;k++){value+=row[k]*weights[k];cost.tick(2);}if(value.toString().length>CLASSICAL_SECTION_LIMITS.digits)throw Error('Section coefficient-size limit.');result.set((m-j)/N,String(value));}
   if(m===max)break;const next=[0n];for(let k=1;k<=m+1;k++){next.push(BigInt(k)*(row[k]||0n)+row[k-1]);cost.tick(2);}row=next;
  }
 }else{
  let value=1n;for(let m=0;m<j;m++){const [u,d]=ratio(kind,m,1,cost);value=value*u/d;cost.tick(2);}
  for(let n=0;n<=last;n++){
   if(value.toString().length>CLASSICAL_SECTION_LIMITS.digits)throw Error('Section coefficient-size limit: '+CLASSICAL_SECTION_LIMITS.digits+' decimal digits at original source index '+(N*n+j)+'. This window is unavailable.');if(wanted.has(n))result.set(n,String(value));
   if(n===last)break;const [u,d]=ratio(kind,N*n+j,N,cost),product=value*u;cost.tick(3);if(product%d!==0n)throw Error('The exact section recurrence has a nonintegral quotient.');value=product/d;
  }
 }
 return result;
}
export function validateClassicalSection(entry,cost=budget()){
 if(entry?.section_constructor_addition!==true||entry.kind!=='classical multisection'||entry.offset!==0||entry.index_symbol!=='n'||entry.collection!=='formulas'||entry.constructor_source!==CLASSICAL_SECTION_SOURCE||entry.construction_model)throw Error('A complete retained classical section constructor is required.');
 const p=entry.construction_parameters;if(!keys(p,'kind,source,stride,residue')||p.kind!=='classical-section'||!Object.hasOwn(CLASSICAL_SECTION_PARENTS,p.source)||!Number.isSafeInteger(p.stride)||p.stride<2||p.stride>12||!Number.isSafeInteger(p.residue)||p.residue<0||p.residue>=p.stride)throw Error('Invalid classical section parameters.');
 if(entry.id!=='KFOR-S-'+p.source+'-'+String(p.stride).padStart(2,'0')+'-'+String(p.residue).padStart(2,'0')||entry.source_kind!==p.source||entry.parent!==CLASSICAL_SECTION_PARENTS[p.source]||entry.N!==p.stride||entry.j!==p.residue||entry.degree!==p.stride+'n+'+p.residue)throw Error('The section identity or source-index map disagrees.');
 const d=entry.section_constructor,stirling=['bell','fubini'].includes(p.source),type=stirling?'stirling-sum':p.source==='factorial'?'factorial-product':'factorial-ratio';
 if(!keys(d,stirling?'type,seed,weights':'type,seed')||d.type!==type||typeof d.seed!=='string'||!integer.test(d.seed)||d.seed.length>32||stirling&&d.weights!==(p.source==='fubini'?'factorial':'one'))throw Error('The typed section definition disagrees.');
 const seed=values(p.source,1,p.residue,[0],cost).get(0);if(d.seed!==seed)throw Error('The section initial value disagrees.');
 return p;
}
export async function classicalSectionWindow(entry,start=0,count=24){
 const cost=budget(),p=validateClassicalSection(entry,cost),L=CLASSICAL_SECTION_LIMITS;if(!Number.isSafeInteger(start)||start<0||start>L.start||!Number.isSafeInteger(count)||count<1||count>L.count)throw Error('Choose section start 0..4096 and count 1..64.');
 const indices=Array.from({length:24},(_,n)=>p.stride*n+p.residue);
 if(!Array.isArray(entry.terms)||entry.terms.length!==24||entry.terms.some(v=>typeof v!=='string'||v.length>L.digits||!integer.test(v))||!Array.isArray(entry.source_degrees)||entry.source_degrees.length!==24||entry.source_degrees.some((v,i)=>v!==indices[i]))throw Error('The complete indexed source prefix is required.');
 const payload=[entry.id,entry.collection,entry.offset,entry.index_symbol,entry.terms,entry.source_degrees];if(await digest(payload)!==entry.record_sha256)throw Error('Stored record receipt does not match its indexed values.');
 const requested=Array.from({length:count},(_,i)=>start+i),all=[...new Set([...Array.from({length:24},(_,i)=>i),...requested])].sort((a,b)=>a-b),computed=values(p.source,p.stride,p.residue,all,cost);
 if(entry.terms.some((v,i)=>computed.get(i)!==v))throw Error('The complete source prefix disagrees with its declared constructor.');
 const d=entry.section_constructor,constructor_sha256=await digest([entry.id,0,p.source,p.stride,p.residue,entry.parent,entry.constructor_source,d.type,d.seed,d.weights||null]);
 return {engine:'SFA-19:classical-section-window',start,count,offset:start,terms:requested.map(i=>computed.get(i)),integer:true,operations:cost.operations,record_id:'SINS-01:interactive:'+entry.id,sequence_id:entry.id,constructor_id:'SFA-19:constructor:'+entry.id,record_sha256:entry.record_sha256,constructor_sha256,constructor_type:d.type,source_identity:'DECLARED',verified_prefix:24,construction_parameters:structuredClone(p),section_constructor:structuredClone(d),record_receipt_payload:structuredClone(payload),source_index_map:{parent:entry.parent,source:p.source,stride:p.stride,residue:p.residue},source_indices:requested.map(i=>p.stride*i+p.residue),proof_sources:[CLASSICAL_SECTION_SOURCE],limits:{...L},census_membership:false,scope:'Exact '+p.source+' section values. Local n selects original source index '+p.stride+'n+'+p.residue+'. The complete retained prefix, indexed receipt, typed constructor and initial value were checked. This declaration adds no external OEIS identity or rational connection census endpoint.'};
}
