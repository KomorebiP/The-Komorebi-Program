/* Typed workspace state and exact model windows. Komorebi P. */
export const PANELS=['find','inspect','connections','tools','evidence'];
export const TOOL_PANELS=['comparison','finite','families','graph','identify','modular','notebook','calculator','reference'];
export const GRAMMARS=['causal','full','tail','modular'];
export const COLLECTIONS=['interactive','generalized','graph','coverage','rational'];
export const WINDOW_LIMITS=Object.freeze({start:4096,count:64,operations:1000000,digits:10000});
export function descriptor(value){
  if(value===null||value===undefined)return null;
  if(typeof value!=='object'||!COLLECTIONS.includes(value.collection)||typeof value.id!=='string'||!/^[-A-Za-z0-9_.:]{1,120}$/.test(value.id)||typeof value.record_id!=='string'||value.record_id.length>200||!value.record_id.startsWith('SINS-01:'))throw Error('Choose a record from one indexed collection.');
  if(value.record_sha256!==undefined&&!/^[0-9a-f]{64}$/.test(value.record_sha256))throw Error('Invalid stored-record receipt.');
  if(value.record_id!=='SINS-01:'+value.collection+':'+value.id)throw Error('The record namespace does not match its collection and identifier.');
  return {collection:value.collection,id:value.id,record_id:value.record_id,...(value.record_sha256?{record_sha256:value.record_sha256}:{})};
}
export function workspaceState(value={}){
  if(value.schema!==undefined&&value.schema!==1)throw Error('Unsupported sequence workspace.');
  const result={schema:1,panel:value.panel??'find',tool:value.tool??'comparison',searchMode:value.searchMode??'all',query:value.query??'',collection:value.collection??'',grammar:value.grammar??'causal',modulus:Number(value.modulus??900),start:Number(value.start??0),count:Number(value.count??24),models_sha256:value.models_sha256??'',selected:descriptor(value.selected),source:descriptor(value.source),target:descriptor(value.target)};
  if(!PANELS.includes(result.panel)||!TOOL_PANELS.includes(result.tool)||!['all','advanced'].includes(result.searchMode)||typeof result.query!=='string'||result.query.length>20000||(!COLLECTIONS.includes(result.collection)&&result.collection!=='')||!GRAMMARS.includes(result.grammar))throw Error('Unsupported workspace view or search.');
  for(const [name,min,max]of [['modulus',2,900],['start',0,WINDOW_LIMITS.start],['count',1,WINDOW_LIMITS.count]])if(!Number.isSafeInteger(result[name])||result[name]<min||result[name]>max)throw Error('Choose a bounded '+name+'.');
  if(![2,3,4,5,6,7,8,9,12,16,25,27,30,72,432,900].includes(result.modulus))throw Error('Choose an archived modulus.');
  if([result.source,result.target].some(item=>item&&(item.collection!=='rational'||!/^A\d{6}$/.test(item.id))))throw Error('Connection endpoints must be archived rational-model labels.');
  if(result.models_sha256!==''&&!/^[0-9a-f]{64}$/.test(result.models_sha256))throw Error('Invalid archived-model source hash.');
  return result;
}
export function rationalDescriptor(id){return descriptor({collection:'rational',id,record_id:'SINS-01:rational:'+id});}
export function readWorkspaceLink(href){
  const url=new URL(href),fragment=new URLSearchParams(url.hash.split('?').slice(1).join('?')),raw=fragment.get('workspace');
  if(raw){if(raw.length>40000)throw Error('Workspace link is too long.');return workspaceState(JSON.parse(raw));}
  const p=url.searchParams,hash=url.hash.slice(1).split('?')[0],state=workspaceState();
  const toolHashes={comparison:'comparison',transfers:'finite','tr-matrices':'finite','tr-compose':'finite',generalized:'families','family-explorer':'families','research-graph':'graph',identify:'identify','modular-dynamics':'modular','research-notebooks':'notebook','closed-calculator-panel':'calculator',oeis:'reference'};
  if(hash in toolHashes){state.panel='tools';state.tool=toolHashes[hash];}
  if(['sh-model-panel','uws-selected'].includes(hash))state.panel='inspect';
  if(hash==='transfer-census')state.panel='connections';
  if(['sequence-sources','sequence-proof-path'].includes(hash))state.panel='evidence';
  if(['q','sl-record','scope','saved','collection','family','kind','status','representation'].some(k=>p.has(k))){state.searchMode='advanced';state.query=p.get('q')||'';}
  if(p.has('find'))state.query=p.get('find');
  for(const key of ['model','source','target'])if(/^A\d{6}$/i.test(p.get(key)||'')){const item=rationalDescriptor(p.get(key).toUpperCase());state[key==='model'?'selected':key]=item;if(key==='model')state.panel='inspect';else state.panel='connections';}
  if(p.has('wb')){state.panel='tools';state.tool='comparison';}
  if(p.has('tr-source')){state.panel='tools';state.tool='finite';}
  if(p.has('identify')){state.panel='tools';state.tool='identify';}
  if(p.has('modular')){state.panel='tools';state.tool='modular';}
  if(p.has('graph')){state.panel='tools';state.tool='graph';}
  return workspaceState(state);
}
export function workspaceLink(href,state){const url=new URL(href);url.search='';url.hash='workspace?'+new URLSearchParams({workspace:JSON.stringify(workspaceState(state))});if(url.href.length>16000)throw Error('Export workspace JSON for a larger state.');return url.href;}
export function causalTargets(rows,sourceId){const source=rows.find(r=>r[0]===sourceId);if(!source)return[];return rows.filter(r=>r[0]!==sourceId&&(r[2]===null||(source[2]!==null&&r[2]>=source[2]))).map(r=>r[0]);}
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function rational(a,b=1n){if(!b)throw Error('Zero model denominator.');if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];}
function checked(a,b){if(abs(a).toString().length>WINDOW_LIMITS.digits||b.toString().length>WINDOW_LIMITS.digits)throw Error('Model window coefficient-size limit.');return rational(a,b);}
export function modelWindow(model,start=0,count=24){
  if(!Number.isSafeInteger(start)||start<0||start>WINDOW_LIMITS.start||!Number.isSafeInteger(count)||count<1||count>WINDOW_LIMITS.count)throw Error('Choose a model window within the documented bounds.');
  const total=start+count,parse=p=>{if(!Array.isArray(p)||!p.length)throw Error('Missing model polynomial.');return p.slice(0,total).map(v=>{if(typeof v!=='string'||! /^-?(0|[1-9]\d*)$/.test(v)||v.length>10000)throw Error('Invalid model coefficient.');return BigInt(v);});},p=parse(model.p),q=parse(model.q);
  if(!q[0])throw Error('The model denominator is not regular at zero.');const values=[];let operations=0;
  for(let n=0;n<total;n++){
    let [a,b]=[p[n]||0n,1n];
    for(let j=1;j<q.length&&j<=n;j++)if(q[j]){
      if(++operations>WINDOW_LIMITS.operations)throw Error('Model window operation limit.');const [u,v]=values[n-j];[a,b]=checked(a*v-q[j]*u*b,b*v);
    }
    values.push(checked(a,b*q[0]));
  }
  const window=values.slice(start);return {start,count,offset:model.offset+start,terms:window.map(([a,b])=>b===1n?String(a):a+'/'+b),integer:window.every(([,b])=>b===1n),operations,source_identity:'CONDITIONAL',scope:'Exact coefficients of the fixed archived P/Q model; local k maps to archived offset+k.'};
}
