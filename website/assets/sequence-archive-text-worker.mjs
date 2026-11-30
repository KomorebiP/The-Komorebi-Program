import {readManifest,readShard} from './sequence-archive-text-core.mjs';
import {archivePlan,archiveMatch,archiveExcerpt,archiveUnits} from './sequence-archive-search-core.mjs';
let session=null;
const cache=new Map();
async function recordsFor(manifest,shard){
  if(cache.has(shard.bucket)){const found=cache.get(shard.bucket);cache.delete(shard.bucket);cache.set(shard.bucket,found);return found;}
  const records=await readShard(manifest,shard),value={records,byId:new Map(records.map(r=>[r.id,r]))};
  cache.set(shard.bucket,value);while(cache.size>2)cache.delete(cache.keys().next().value);return value;
}
function result(record,formula,plan){return {id:'A'+String(record.id).padStart(6,'0'),name:record.name,line:formula.first??formula.line,last:formula.last??formula.line,line_count:formula.lines?.length??1,body:archiveExcerpt(formula.body,plan.words)};}
self.onmessage=async({data})=>{const {id}=data;try{
  if(data.kind==='page'){
    const s=session,offset=data.offset;
    if(!s||!Number.isSafeInteger(offset)||offset<0||offset%50||offset>=s.total)throw Error('Run a complete search before choosing a result page.');
    const results=[];
    for(let i=offset;i<Math.min(offset+50,s.total);i++){
      const rid=s.matches[2*i],position=s.matches[2*i+1],shard=s.manifest.shards[Math.floor(rid/10000)];
      const record=(await recordsFor(s.manifest,shard)).byId.get(rid),formula=record&&archiveUnits(record,s.plan)[position];
      if(!formula||!archiveMatch(record,formula,s.plan))throw Error('The selected source page no longer matches its authenticated search.');
      results.push(result(record,formula,s.plan));
    }
    self.postMessage({id,kind:'complete',offset,results,total:s.total,labels:s.labels,loaded:s.loaded,scanned:s.scanned,shards:s.plan.shards.length,done:s.plan.shards.length,reused:true});return;
  }
  session=null;cache.clear();
  const manifest=await readManifest(data.url,data.sha),plan=archivePlan(manifest,data.query,data.filters);
  if(plan.lines>547653)throw Error('Archive search exceeds its source-row bound.');
  const matches=new Uint32Array(plan.lines*2),results=[];let total=0,labels=0,loaded=0,scanned=0,done=0;
  for(const shard of plan.shards){
    const {records}=await recordsFor(manifest,shard);
    for(const record of records){let matched=false;for(const [position,formula]of archiveUnits(record,plan).entries()){
      scanned++;if(!archiveMatch(record,formula,plan))continue;
      if(total>=plan.lines)throw Error('Archive search exceeded its declared match bound.');
      matches[2*total]=record.id;matches[2*total+1]=position;total++;matched=true;
      if(results.length<50)results.push(result(record,formula,plan));
    }if(matched)labels++;}
    loaded+=shard.gzip_bytes;done++;self.postMessage({id,kind:'progress',offset:0,total,labels,loaded,scanned,done,shards:plan.shards.length,results});
  }
  session={manifest,plan,matches,total,labels,loaded,scanned};
  self.postMessage({id,kind:'complete',offset:0,total,labels,loaded,scanned,done,shards:plan.shards.length,results,reused:false});
}catch(error){self.postMessage({id,kind:'error',message:error.message});}};
