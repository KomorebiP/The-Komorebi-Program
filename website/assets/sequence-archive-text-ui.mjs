import {normalizeArchiveId,readManifest,readShard,DATABASE_SHA256} from './sequence-archive-text-core.mjs';
import {archiveFilters,archivePlan} from './sequence-archive-search-core.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;if(parent)parent.append(el);return el;};
export function mountArchiveText(root,onSelect){
  const host=root.querySelector('#archived-formulas');if(!host)return null;const $=id=>host.querySelector('#af-'+id);$('form').hidden=false;
  let worker=null,ticket=0,timer=null,manifestPromise,loading=null,cache=new Map(),offset=0,total=0,estimateTicket=0;
  const manifest=()=>manifestPromise??=readManifest(new URL(host.dataset.manifest,location.href),host.dataset.sha).catch(e=>{manifestPromise=undefined;throw e;});
  const filters=()=>archiveFilters({field:$('field').value,notation:$('notation').value===''?'':Number($('notation').value),bucket:$('bucket').value===''?'':Number($('bucket').value),unit:$('unit').value});
  function stop(terminate=true){clearTimeout(timer);if(terminate){worker?.terminate();worker=null;}$('cancel').disabled=true;}
  function cancel(message='Archive search cancelled. Partial matches remain visible.'){ticket++;stop();$('status').textContent=message;$('more').hidden=$('previous').hidden=true;}
  function results(rows){$('results').replaceChildren();for(const r of rows){const item=node('li',undefined,$('results')),b=node('button',r.id+' · '+r.name,item);b.type='button';b.dataset.archiveLine=String(r.line);b.onclick=()=>onSelect({collection:'archive',id:r.id,record_id:'SUI-01:archive:'+r.id,line:r.line});node('p',r.line_count>1?'Connected source block · physical lines '+r.line+'–'+r.last:'Physical source line '+r.line,item);node('pre',r.body,item);}}
  async function estimate(){const id=++estimateTicket;try{const plan=archivePlan(await manifest(),$('query').value,filters());if(id!==estimateTicket)return;$('estimate').textContent='Search scope: '+plan.shards.length+' of 41 ranges · '+(plan.bytes/1048576).toFixed(1)+' MiB compressed · up to '+plan.lines.toLocaleString()+' source lines. Text and lexical filters do not reduce the download within a range. Result paging reuses this scan.';}catch(error){if(id===estimateTicket)$('estimate').textContent=error.message;}}
  function bindWorker(){
    worker.onmessage=({data})=>{
      if(data.id!==ticket)return;if(data.kind==='error'){cancel(data.message);return;}
      offset=data.offset;total=data.total;results(data.results);
      const units=$('unit').value==='blocks'?'connected blocks':'archived lines';$('status').textContent=(data.kind==='complete'?'Complete: ':'Searching: ')+data.total.toLocaleString()+' matching '+units+' on '+data.labels.toLocaleString()+' labels. '+(data.loaded/1048576).toFixed(1)+' MiB loaded. Showing '+(data.results.length?offset+1:0)+'–'+(offset+data.results.length)+' results. '+data.done+' / '+data.shards+' ranges checked.'+(data.reused?' Reused completed search; only the displayed page is read.':'');
      if(data.kind==='complete'){stop(false);$('more').hidden=total<=offset+50;$('previous').hidden=offset===0;$('more').disabled=$('previous').disabled=false;}
    };
    worker.onerror=()=>cancel('The archive search worker could not run. Retry, or download the complete source packet.');
  }
  function search(query){
    cancel('Loading the authenticated source manifest…');const id=++ticket;$('results').replaceChildren();
    try{const options=filters();archivePlan({shards:[]},query,options);if(id!==ticket)return;
      worker=new Worker(new URL('./sequence-archive-text-worker.mjs',import.meta.url),{type:'module'});bindWorker();$('cancel').disabled=false;
      timer=setTimeout(()=>cancel('Archive search reached its three-minute limit. Partial matches are incomplete; retry or download the packet.'),180000);
      worker.postMessage({id,kind:'search',query,filters:options,url:new URL(host.dataset.manifest,location.href).href,sha:host.dataset.sha});
    }catch(error){if(id===ticket)cancel(error.message);}
  }
  function page(next){if(!worker)return;const id=++ticket;$('previous').disabled=$('more').disabled=true;$('cancel').disabled=false;$('status').textContent='Loading this result page from the completed search…';timer=setTimeout(()=>cancel('The source page could not be loaded within three minutes. Retry the search.'),180000);worker.postMessage({id,kind:'page',offset:next});}
  $('form').addEventListener('submit',event=>{event.preventDefault();search($('query').value.trim());});
  for(const id of ['query','field','notation','bucket','unit'])$(id).addEventListener(id==='query'?'input':'change',()=>{if(worker)cancel('Search settings changed. Run the search to update the results.');estimate();});
  $('cancel').onclick=()=>cancel();$('more').onclick=()=>page(offset+50);$('previous').onclick=()=>page(Math.max(0,offset-50));
  async function record(id){
    const normalized=normalizeArchiveId(id);if(!normalized)throw Error('Enter an A-number from the archived source.');
    const m=await manifest(),bucket=Math.floor(Number(normalized.slice(1))/10000),shard=m.shards[bucket];if(!shard)throw Error('This A-number is outside the recovered archive.');
    let records=cache.get(bucket);
    if(!records){loading?.abort();loading=new AbortController();records=await readShard(m,shard,loading.signal);cache.set(bucket,records);while(cache.size>2)cache.delete(cache.keys().next().value);}
    const r=records.find(r=>r.id===Number(normalized.slice(1)));if(!r)throw Error('This archived label has no stored formula lines.');
    return {...r,id:normalized,source_database_sha256:DATABASE_SHA256};
  }
  function restore(value){if(worker)cancel('Saved search settings restored. Run the search to update its results.');const f=archiveFilters(value);for(const name of ['field','notation','bucket'])$(name).value=String(f[name]);$('unit').value=f.unit??'lines';estimate();}
  return {record,cancel,snapshot:filters,restore};
}
