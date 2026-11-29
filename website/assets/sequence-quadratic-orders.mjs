const form=document.querySelector('#sqo-form');
if(form){
 const status=document.querySelector('#sqo-status'),result=document.querySelector('#sqo-result'),detail=document.querySelector('#sqo-details'),download=document.querySelector('#sqo-download');
 let worker,timer,id=0,blobURL;
 function ready(){const url=new URL('./sequence-quadratic-orders-worker.mjs',import.meta.url);url.search=new URL(import.meta.url).search;worker=new Worker(url,{type:'module'});worker.onmessage=({data})=>{if(data.id!==id)return;clearTimeout(timer);form.querySelector('button[type=submit]').disabled=false;
  if(data.error){status.textContent=data.error;return;}
  const r=data.result;result.hidden=false;document.querySelector('#sqo-order').textContent=r.order;
  document.querySelector('#sqo-terms').textContent=r.first_terms.join(', ');
  detail.textContent='Monic recurrence coefficients (constant term first):\n'+r.recurrence_ascending.join(', ')+'\n\nRecurrence begins at N = '+r.recurrence_starts_at+'.\nThe GF coefficients in the download use integer scale '+r.integer_scale+'.';
  if(blobURL)URL.revokeObjectURL(blobURL);blobURL=URL.createObjectURL(new Blob([JSON.stringify(r,null,2)+'\n'],{type:'application/json'}));download.href=blobURL;download.hidden=false;
  status.textContent='Exact minimal eventual order '+r.order+'. Calculation complete.';
 };worker.onerror=()=>{clearTimeout(timer);status.textContent='The calculator could not load. The proof, worked examples and Python source remain available.';form.querySelector('button[type=submit]').disabled=false;};}
 function calculate(){const parameters=['a','b','c'].map(n=>form.elements[n].value);id++;result.hidden=true;download.hidden=true;status.textContent='Calculating with exact rational arithmetic…';form.querySelector('button[type=submit]').disabled=true;worker.postMessage({id,parameters});clearTimeout(timer);timer=setTimeout(()=>{worker.terminate();ready();form.querySelector('button[type=submit]').disabled=false;status.textContent='This calculation exceeded the browser time limit. Use the downloadable Python classifier for these inputs.';},30000);}
 form.addEventListener('submit',e=>{e.preventDefault();calculate();});
 document.querySelectorAll('[data-sqo-parameters]').forEach(button=>{button.disabled=false;button.addEventListener('click',()=>{const values=JSON.parse(button.dataset.sqoParameters);['a','b','c'].forEach((n,i)=>form.elements[n].value=values[i]);calculate();});});
 ready();form.querySelector('fieldset').disabled=false;form.querySelector('button[type=submit]').disabled=false;status.textContent='Ready for exact calculation.';
}
