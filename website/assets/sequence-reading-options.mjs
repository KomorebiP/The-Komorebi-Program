/* Optional presentation preferences, never mathematical transformations. Komorebi P. */
export function mountReadingOptions(host){
  host.querySelector('.uws-reading-options').hidden=false;
  const choices={display:['source','typeset','both'],size:['normal','large'],wrap:['wrap','scroll']},key='komorebi.sequence-reading.v1';let values={display:'source',size:'normal',wrap:'wrap'};
  try{const saved=JSON.parse(localStorage.getItem(key)||'{}');for(const name in choices)if(choices[name].includes(saved[name]))values[name]=saved[name];}catch{}
  const status=host.querySelector('#uws-display-status');
  function apply(){for(const name in choices){host.dataset['formula'+name[0].toUpperCase()+name.slice(1)]=values[name];host.querySelector('#uws-formula-'+name).value=values[name];}if(values.display!=='source')window.KomorebiMath?.setMode('typeset',false);}
  for(const name in choices)host.querySelector('#uws-formula-'+name).addEventListener('change',event=>{values[name]=event.target.value;apply();try{localStorage.setItem(key,JSON.stringify(values));status.textContent='Reading preferences saved. Unsupported notation stays as original text.';}catch{status.textContent='Reading preferences applied for this page. Browser storage is unavailable.';}});
  apply();
}
