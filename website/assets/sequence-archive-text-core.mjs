/* Literal source delivery, not expression evaluation. Komorebi P. */
export const DATABASE_SHA256='90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532';
export const normalizeArchiveId=value=>/^[Aa]?\d{1,6}$/.test(value.trim())?'A'+String(Number(value.trim().replace(/^a/i,''))).padStart(6,'0'):null;
export async function sha256(bytes){if(!globalThis.crypto?.subtle)throw Error('Authenticated archive access requires WebCrypto. Download the source packet to read offline.');return [...new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))].map(n=>n.toString(16).padStart(2,'0')).join('');}
export function validateManifest(value){
  if(value.schema!=='sequence-archived-formulas-v2'||value.source_database?.sha256!==DATABASE_SHA256||value.formula_lines!==547653||value.formula_bearing_labels!==193545||!Array.isArray(value.shards)||value.shards.length!==41)throw Error('The archived formula manifest does not match the recovered source.');
  let packed=0,raw=0;for(const [i,s]of value.shards.entries()){if(s.bucket!==i||s.path!==String(i).padStart(2,'0')+'.json.gz'||!Number.isSafeInteger(s.gzip_bytes)||s.gzip_bytes<1||s.gzip_bytes>2000000||!Number.isSafeInteger(s.bytes)||s.bytes<1||s.bytes>15000000||!Number.isSafeInteger(s.labels)||s.labels<1||s.labels>10000||!Number.isSafeInteger(s.formula_lines)||s.formula_lines<1||s.formula_lines>100000||![s.sha256,s.gzip_sha256].every(x=>/^[0-9a-f]{64}$/.test(x)))throw Error('Invalid archived formula shard bounds.');packed+=s.gzip_bytes;raw+=s.bytes;}
  if(packed>25000000||raw>150000000)throw Error('Archived formula corpus exceeds its declared reader bounds.');
  const base=new URL(value.base_url,globalThis.location?.href||'https://komorebip.github.io/The-Komorebi-Program/');
  if(base.origin==='https://raw.githubusercontent.com'){if(!/^\/KomorebiP\/The-Komorebi-Program\/[0-9a-f]{40}\/research\/sequence-access-2026-11-30\/data\/archive\/$/.test(base.pathname))throw Error('Unpinned archive source URL.');}
  else if(!globalThis.location||base.origin!==globalThis.location.origin||!base.pathname.endsWith('/sequence-archive-text/data/'))throw Error('Unsupported archive data origin.');
  return {...value,base_url:base.href};
}
async function bounded(stream,maximum,signal){const reader=stream.getReader(),chunks=[];let size=0;try{while(true){if(signal?.aborted)throw new DOMException('Cancelled','AbortError');const {value,done}=await reader.read();if(done)break;size+=value.byteLength;if(size>maximum)throw Error('Archived formula response exceeds its declared byte bound.');chunks.push(value);}}finally{await reader.cancel().catch(()=>{});}const out=new Uint8Array(size);let offset=0;for(const c of chunks){out.set(c,offset);offset+=c.byteLength;}return out;}
export async function readManifest(url,expected,signal){
  if(!/^[0-9a-f]{64}$/.test(expected))throw Error('Invalid archive manifest pin.');
  const request=new URL(url,globalThis.location?.href);request.searchParams.set('sha256',expected);
  const r=await fetch(request,{signal,redirect:'error',cache:'no-cache'});
  if(!r.ok)throw Error('The archive manifest could not be loaded. Retry the search.');
  const raw=await bounded(r.body,100000,signal);if(await sha256(raw)!==expected)throw Error('Archive manifest hash mismatch.');
  const value=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(raw));value.base_url=new URL(value.base_url||'./',url).href;return validateManifest(value);
}
export async function readShard(manifest,shard,signal){
  const response=await fetch(new URL(shard.path,manifest.base_url),{signal,redirect:'error'});if(!response.ok)throw Error('An archive shard could not be loaded. Retry, or download the complete source packet.');
  const packed=await bounded(response.body,shard.gzip_bytes,signal);if(packed.byteLength!==shard.gzip_bytes||await sha256(packed)!==shard.gzip_sha256)throw Error('Archived formula gzip identity mismatch.');
  if(typeof DecompressionStream!=='function')throw Error('This browser cannot decompress the reader shards. Download the source packet, or use a browser with gzip stream support.');
  const raw=await bounded(new Blob([packed]).stream().pipeThrough(new DecompressionStream('gzip')),shard.bytes,signal);
  if(raw.byteLength!==shard.bytes||await sha256(raw)!==shard.sha256)throw Error('Archived formula source identity mismatch.');
  const value=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(raw));if(value.schema!=='sequence-archived-formulas-v2'||value.source_database_sha256!==DATABASE_SHA256||value.bucket!==shard.bucket||!Array.isArray(value.records)||value.records.length!==shard.labels)throw Error('Invalid archived formula record set.');
  let count=0,last=-1;const offset=n=>typeof n==='string'&&/^(0|-?[1-9]\d*)$/.test(n)&&n.length<32;for(const r of value.records){if(!Number.isSafeInteger(r.id)||Math.floor(r.id/10000)!==shard.bucket||r.id<=last||typeof r.name!=='string'||!offset(r.offset_first)||!(r.offset_second===null||offset(r.offset_second))||r.parse_status!=='parsed'||!Array.isArray(r.formulas))throw Error('Invalid archived formula metadata.');last=r.id;let line=-1;for(const f of r.formulas){if(!Number.isSafeInteger(f.line)||f.line<=line||typeof f.body!=='string'||f.body.length>20000||!Number.isSafeInteger(f.notation_mask)||f.notation_mask<0)throw Error('Invalid literal formula line.');line=f.line;count++;}}
  if(count!==shard.formula_lines)throw Error('Archived formula line count mismatch.');return value.records;
}
