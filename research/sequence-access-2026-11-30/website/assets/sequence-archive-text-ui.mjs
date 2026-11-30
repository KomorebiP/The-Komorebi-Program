import {normalizeArchiveId,readManifest,readShard,DATABASE_SHA256} from './sequence-archive-text-core.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;if(parent)parent.append(el);return el;};
export function mountArchiveText(root,onSelect){
  const host=root.querySelector('#archived-formulas');if(!host)return null;const $=id=>host.querySelector('#af-'+id);$('form').hidden=false;
  let worker=null,ticket=0,timer=null,manifestPromise,loading=null,cache=new Map(),lastQuery='',offset=0;
  const manifest=()=>manifestPromise??=readManifest(new URL(host.dataset.manifest,location.href),host.dataset.sha).catch(e=>{manifestPromise=undefined;throw e;});
  function stop(){clearTimeout(timer);worker?.terminate();worker=null;$('cancel').disabled=true;}
  function cancel(message='Archive search cancelled. Partial matches remain visible.'){ticket++;stop();$('status').textContent=message;$('more').hidden=$('previous').hidden=true;}
  function results(rows){$('results').replaceChildren();for(const r of rows){const item=node('li',undefined,$('results')),b=node('button',r.id+' · '+r.name,item);b.type='button';b.onclick=()=>onSelect({collection:'archive',id:r.id,record_id:'SUI-01:archive:'+r.id});node('p','Archived physical line '+r.line,item);node('pre',r.body,item);}}
  function search(query,pageOffset=0){
    cancel('Loading the authenticated source manifest…');
    if(!query||query.length>200){$('status').textContent='Enter an A-number or up to 200 characters of literal text.';return;}
    lastQuery=query;offset=pageOffset;const id=++ticket;
    worker=new Worker(new URL('./sequence-archive-text-worker.mjs',import.meta.url),{type:'module'});$('cancel').disabled=false;$('results').replaceChildren();
    timer=setTimeout(()=>cancel('Archive search reached its three-minute limit. Partial matches are incomplete; retry or download the packet.'),180000);
    worker.onmessage=({data})=>{
      if(data.id!==id)return;if(data.kind==='error'){cancel(data.message);return;}
      results(data.results);$('status').textContent=(data.kind==='complete'?'Complete: ':'Searching: ')+data.total.toLocaleString()+' matching archived lines on '+data.labels.toLocaleString()+' labels. '+(data.loaded/1048576).toFixed(1)+' MiB loaded. Showing '+(data.results.length?offset+1:0)+'–'+(offset+data.results.length)+' lines.';
      if(data.kind==='complete'){stop();$('more').hidden=data.total<=offset+50;$('previous').hidden=offset===0;}
    };
    worker.onerror=()=>cancel('The archive search worker could not run. Retry, or download the complete source packet.');
    worker.postMessage({id,query,offset,url:new URL(host.dataset.manifest,location.href).href,sha:host.dataset.sha});
  }
  $('form').addEventListener('submit',event=>{event.preventDefault();search($('query').value.trim());});
  $('cancel').onclick=()=>cancel();$('more').onclick=()=>search(lastQuery,offset+50);$('previous').onclick=()=>search(lastQuery,Math.max(0,offset-50));
  async function record(id){
    const normalized=normalizeArchiveId(id);if(!normalized)throw Error('Enter an A-number from the archived source.');
    const m=await manifest(),bucket=Math.floor(Number(normalized.slice(1))/10000),shard=m.shards[bucket];if(!shard)throw Error('This A-number is outside the recovered archive.');
    let records=cache.get(bucket);
    if(!records){loading?.abort();loading=new AbortController();records=await readShard(m,shard,loading.signal);cache.set(bucket,records);while(cache.size>2)cache.delete(cache.keys().next().value);}
    const r=records.find(r=>r.id===Number(normalized.slice(1)));if(!r)throw Error('This archived label has no stored formula lines.');
    return {...r,id:normalized,source_database_sha256:DATABASE_SHA256};
  }
  return {record,cancel};
}
