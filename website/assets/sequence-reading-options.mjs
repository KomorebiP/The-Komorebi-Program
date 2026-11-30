/* Optional presentation preferences, never mathematical transformations. Komorebi P. */
export function readingPreferences(value={}){
  const result={display:value.display??'source',size:value.size??'normal',wrap:value.wrap??'wrap'};
  if(!['source','typeset','both'].includes(result.display)||!['normal','large'].includes(result.size)||!['wrap','scroll'].includes(result.wrap))throw Error('Choose supported formula reading preferences.');
  return result;
}
export function mountReadingOptions(host){
  host.querySelector('.uws-reading-options').hidden=false;
  const choices={display:['source','typeset','both'],size:['normal','large'],wrap:['wrap','scroll']},key='komorebi.sequence-reading.v1';let values={display:window.KomorebiMath?.mode==='plain'?'source':'typeset',size:'normal',wrap:'wrap'};
  try{const saved=JSON.parse(localStorage.getItem(key)||'{}');for(const name in choices)if(choices[name].includes(saved[name]))values[name]=saved[name];}catch{}
  const status=host.querySelector('#uws-display-status');let syncing=false;
  function apply(){for(const name in choices){host.dataset['formula'+name[0].toUpperCase()+name.slice(1)]=values[name];host.querySelector('#uws-formula-'+name).value=values[name];}const mode=values.display==='source'?'plain':'typeset';if(window.KomorebiMath&&window.KomorebiMath.mode!==mode){syncing=true;try{window.KomorebiMath.setMode(mode,false);}finally{syncing=false;}}}
  for(const name in choices)host.querySelector('#uws-formula-'+name).addEventListener('change',event=>{values[name]=event.target.value;apply();try{localStorage.setItem(key,JSON.stringify(values));status.textContent='Reading preferences saved. Unsupported notation stays as original text.';}catch{status.textContent='Reading preferences applied for this page. Browser storage is unavailable.';}});
  addEventListener('math-display-change',event=>{if(syncing||!['plain','typeset'].includes(event.detail?.mode))return;values.display=event.detail.mode==='plain'?'source':values.display==='both'?'both':'typeset';apply();try{localStorage.setItem(key,JSON.stringify(values));}catch{}status.textContent='Formula display follows the site math setting. Unsupported notation stays as original text.';});
  apply();
  return {snapshot:()=>({...values}),validate:readingPreferences,restore(value){values=readingPreferences(value);apply();}};
}
