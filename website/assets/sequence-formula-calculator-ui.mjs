import {FORMULA_LIMITS,formulaCalculatorState,formulaCSV} from './sequence-formula-calculator-core.mjs';
const node=(tag,text,parent)=>{const el=document.createElement(tag);if(text!==undefined)el.textContent=text;parent?.append(el);return el;};
const save=(value,name,type)=>{const url=URL.createObjectURL(new Blob([value],{type})),a=node('a');a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);};
export function mountFormulaCalculator(root,{run,cancel,onChange}){
 const host=root.querySelector('#uws-selected-formulas');let views=[],active=null,saved=null,enabled=false,ticket=0,timer=null;
 function invalidate(view,message){ticket++;clearTimeout(timer);timer=null;cancel();if(view){view.result=null;view.output.replaceChildren();view.csv.disabled=view.json.disabled=true;view.cancel.disabled=true;view.calculate.disabled=false;if(message)view.status.textContent=message;}}
 function settings(view){const start=view.start.value,count=view.count.value;if(!/^-?\d+$/.test(start)||!/^\d+$/.test(count))throw Error('Enter whole-number indices and a window size.');const first=Number(view.row.model.first_index),value=formulaCalculatorState({declaration_id:view.row.record_id,model_binding_sha256:view.row.model_certificate.model_binding_sha256,start:Number(start),count:Number(count)});if(value.start<first||value.start-first>FORMULA_LIMITS.localStart)throw Error('Starting index must be from '+first+' through '+(first+FORMULA_LIMITS.localStart)+'.');return value;}
 function remember(view){saved=settings(view);onChange?.(saved);return saved;}
 function output(view,result){
  view.output.replaceChildren();const frame=node('div',undefined,view.output);frame.className='uws-formula-values';frame.tabIndex=0;frame.setAttribute('role','region');frame.setAttribute('aria-label','Exact indexed formula values');
  const table=node('table',undefined,frame);node('caption','Values of this formula, n='+result.start+' through '+(result.start+result.count-1),table);const head=node('tr',undefined,node('thead',undefined,table));for(const title of ['Index n','Exact value'])node('th',title,head).scope='col';
  const body=node('tbody',undefined,table);result.terms.forEach((value,i)=>{const tr=node('tr',undefined,body);node('th',String(result.start+i),tr).scope='row';node('td',value,tr);});
  const copy=node('details',undefined,view.output);node('summary','Copyable value list',copy);node('pre',result.terms.join(', '),copy);node('p',result.scope,view.output);
 }
 function add(row,article){
  const details=node('details');details.className='uws-formula-calculator';details.dataset.formulaCalculator=row.record_id;details.hidden=!enabled;node('summary','Calculate this formula',details);article.insertBefore(details,article.querySelector('[data-contextual-model]'));
  const first=Number(row.model.first_index);node('p','Compute values of this formula for n ≥ '+first+'.',details);
  const form=node('form',undefined,details);form.className='uws-formula-calculator-form';
  const start=node('input',undefined,node('label','Starting index n ',form));start.type='number';start.step='1';start.min=String(first);start.max=String(first+FORMULA_LIMITS.localStart);start.value=String(first);start.required=true;start.dataset.formulaField='start';
  const count=node('input',undefined,node('label','Number of values ',form));count.type='number';count.step='1';count.min='1';count.max=String(FORMULA_LIMITS.count);count.value='24';count.required=true;count.dataset.formulaField='count';
  const buttons=node('div',undefined,form);buttons.className='uws-actions';const calculate=node('button','Calculate exact values',buttons);calculate.type='submit';const stop=node('button','Cancel',buttons);stop.type='button';stop.disabled=true;
  const status=node('p','Choose indices, then calculate. No calculation runs automatically.',details);status.setAttribute('role','status');status.setAttribute('aria-live','polite');status.dataset.formulaStatus='true';
  const region=node('div',undefined,details);region.dataset.formulaOutput='true';const exports=node('div',undefined,details);exports.className='uws-actions';const csv=node('button','Export values CSV',exports),json=node('button','Export formula and values JSON',exports);for(const b of [csv,json]){b.type='button';b.disabled=true;}
  const view={row,details,form,start,count,calculate,cancel:stop,status,output:region,csv,json,result:null};views.push(view);
  details.addEventListener('toggle',()=>{if(!details.open){if(active===view)invalidate(view,'Calculator closed. Calculate again to refresh values.');return;}if(!enabled){details.open=false;return;}if(active&&active!==view){invalidate(active,'Another formula was selected.');active.details.open=false;}active=view;try{remember(view);}catch(error){status.textContent=error.message;}});
  for(const input of [start,count])input.addEventListener('input',()=>{invalidate(view,'Indices changed. Calculate a new window.');try{remember(view);}catch(error){saved=null;onChange?.(null);status.textContent=error.message;}});
  form.onsubmit=async event=>{
   event.preventDefault();if(!enabled||!details.open)return;invalidate(view);active=view;const request=++ticket;
   try{
    const config=remember(view);calculate.disabled=true;stop.disabled=false;status.textContent='Calculating exact values of this formula…';
    timer=setTimeout(()=>{if(request!==ticket)return;invalidate(view,'Calculation reached the browser time limit. Try an earlier or smaller window.');},FORMULA_LIMITS.timeout);
    const result=await run({row,start:config.start,count:config.count});if(request!==ticket||!enabled||active!==view||!details.isConnected)return;
    clearTimeout(timer);timer=null;view.result=result;output(view,result);csv.disabled=json.disabled=false;status.textContent='Computed '+result.terms.length+' exact formula values.';
   }catch(error){if(request===ticket){status.textContent=error.message;}}
   finally{if(request===ticket){clearTimeout(timer);timer=null;calculate.disabled=false;stop.disabled=true;}}
  };
  stop.onclick=()=>invalidate(view,'Calculation cancelled. Calculate again when ready.');
  const filename='SFA-10-'+row.oeis_id+'-'+row.record_id.split(':').at(-1);
  csv.onclick=()=>{if(view.result)save(formulaCSV(view.result),filename+'.csv','text/csv;charset=utf-8');};
  json.onclick=()=>{if(view.result)save(JSON.stringify(view.result,null,2)+'\n',filename+'.json','application/json');};
  return view;
 }
 return {
  clear(){invalidate(active);for(const view of views)view.details.remove();views=[];active=null;saved=null;},
  setEnabled(value){enabled=Boolean(value);if(!enabled)invalidate(active,'Tools disabled. Calculate again after enabling tools.');for(const view of views){view.details.hidden=!enabled;if(!enabled)view.details.open=false;}},
  bind(rows,value=null){
   this.clear();saved=formulaCalculatorState(value);
   const articles=new Map([...host.querySelectorAll('[data-contextual-formula]')].map(el=>[el.dataset.contextualFormula,el]));
   for(const row of rows)if(row.model&&row.model_certificate?.status==='EXACT_FOR_PARSED_EXPRESSION'&&articles.has(row.record_id))add(row,articles.get(row.record_id));
   if(saved){const view=views.find(v=>v.row.record_id===saved.declaration_id&&v.row.model_certificate.model_binding_sha256===saved.model_binding_sha256);if(view){view.start.value=String(saved.start);view.count.value=String(saved.count);try{remember(view);if(enabled)view.details.open=true;}catch(error){saved=null;onChange?.(null);view.status.textContent=error.message;}}else{saved=null;onChange?.(null);node('p','The saved formula calculator is unavailable for this selection. Choose one of its retained formula certificates.',host);}}
  },
  snapshot:()=>saved?{...saved}:null
 };
}
