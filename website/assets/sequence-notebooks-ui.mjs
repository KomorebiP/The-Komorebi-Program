import {NOTEBOOK_KEY,createNotebook,validateNotebook,readNotebooks,writeNotebooks,notebookLink,readNotebookLink} from './sequence-notebook-core.mjs';
import {node,option,download,copyTools} from './sequence-research-common.mjs';

// Tools may use signal/isCurrent to prevent superseded asynchronous restores
// from committing. Older synchronous tools can safely ignore the context.
export function createNotebookRestorer(tools,{onStart=()=>{},onSuccess=()=>{},onError=()=>{},onSettled=()=>{}}={}){
  let generation=0,controller=null,busy=false;
  function cancel(){generation++;controller?.abort();controller=null;if(busy){busy=false;onSettled();}}
  return {
    get busy(){return busy;},cancel,
    async restore(notebook){
      cancel();const ticket=++generation;controller=new AbortController();busy=true;
      const context={signal:controller.signal,isCurrent:()=>ticket===generation};
      onStart();
      try{
        const next=validateNotebook(notebook),parts=Object.entries(next.parts);
        // Validate every part before changing any tool.
        for(const [key,value]of parts){
          if(!tools[key])throw Error('The '+key+' tool is not available in this workspace.');
          await tools[key].validate?.(value);
          if(!context.isCurrent())return {applied:false,superseded:true};
        }
        // Workspace may load a model shard and owns the final selection/fragment.
        parts.sort(([a],[b])=>Number(a==='workspace')-Number(b==='workspace'));
        for(const [key,value]of parts){
          if(!context.isCurrent())return {applied:false,superseded:true};
          await tools[key].restore?.(value,context);
          if(!context.isCurrent())return {applied:false,superseded:true};
        }
        onSuccess(next);return {applied:true,notebook:next};
      }catch(error){
        if(!context.isCurrent())return {applied:false,superseded:true};
        onError(error);throw error;
      }finally{if(context.isCurrent()){busy=false;controller=null;onSettled();}}
    }
  };
}

export function mountNotebooks(host,tools){
  if(!host)return null;
  host.classList.add('sg-tool');host.innerHTML=`<p>Notebooks store data and settings, not executable code. Reference excerpts still require an explicit load action after restoration.</p><label for="nb-list">Saved notebooks<select id="nb-list"><option value="">Choose a notebook</option></select></label><form id="nb-form"><label for="nb-title">Notebook title<input id="nb-title" maxlength="120" value="Sequence research"></label><label for="nb-notes">Research notes<textarea id="nb-notes" rows="5" maxlength="10000"></textarea></label><div class="sp-actions"><button type="submit">Save notebook</button><button id="nb-new" type="button">New notebook</button><button id="nb-load" type="button">Load selected notebook</button><button id="nb-delete" type="button">Remove selected notebook</button><button id="nb-json" type="button">Export notebook JSON</button><button id="nb-share" type="button">Copy notebook link</button></div></form><label for="nb-import">Import notebook JSON<input id="nb-import" type="file" accept="application/json,.json"></label><p id="nb-status" role="status" aria-live="polite"></p><p id="nb-error" role="alert" hidden></p>`;
  const $=id=>host.querySelector('#nb-'+id),storage={getItem:key=>localStorage.getItem(key),setItem:(key,v)=>localStorage.setItem(key,v)},restored=readNotebooks(storage),clipboard=copyTools(host);
  let items=restored.items,canStore=restored.available,currentId=null,actionGeneration=0,removal=null,reading=false;
  $('status').textContent=restored.note||'Save up to 20 named notebooks in this browser or export a JSON file.';
  function fail(error){$('error').hidden=false;$('error').textContent=error.message||String(error);}
  function setBusy(busy){host.setAttribute('aria-busy',String(busy));for(const control of [$('form').querySelector('[type="submit"]'),$('title'),$('notes'),$('json'),$('share'),$('delete')])control.disabled=busy;}
  const restorer=createNotebookRestorer(tools,{
    onStart(){setBusy(true);$('error').hidden=true;$('status').textContent='Restoring notebook. Waiting for every selected tool to finish.';},
    onSuccess(notebook){currentId=notebook.id;$('title').value=notebook.title;$('notes').value=notebook.notes;$('list').value=items.some(item=>item.id===notebook.id)?notebook.id:'';$('error').hidden=true;$('status').textContent='Notebook restored. Exact family and modular results are recalculated. Identification searches and OEIS reference loading still require a separate action.';},
    onError(error){fail(error);$('status').textContent='Notebook could not be completely restored. Some tool settings may already have changed.';},
    onSettled(){setBusy(false);}
  });
  function beginAction(){actionGeneration++;restorer.cancel();reading=false;setBusy(false);$('import').value='';return actionGeneration;}
  function refresh(){const selected=$('list').value;$('list').replaceChildren(option('','Choose a notebook'));for(const item of items)$('list').append(option(item.id,item.title));$('list').value=items.some(n=>n.id===selected)?selected:'';}
  function validateParts(notebook){const next=validateNotebook(notebook);for(const [key,value]of Object.entries(next.parts)){if(!tools[key])throw Error('The '+key+' tool is not available in this workspace.');tools[key].validate?.(value);}return next;}
  function capture(){if(restorer.busy||reading)throw Error('Wait for the notebook restoration to finish before saving or sharing.');const parts={};for(const [key,tool]of Object.entries(tools))if(tool?.snapshot)parts[key]=tool.snapshot();const notebook=createNotebook($('title').value,$('notes').value,parts,currentId);validateParts(notebook);return notebook;}
  async function apply(notebook,ticket=beginAction()){
    if(ticket!==actionGeneration)return {applied:false,superseded:true};
    return restorer.restore(notebook);
  }
  function persist(){const saved=canStore&&writeNotebooks(storage,items);$('status').textContent=saved?'Notebook saved in this browser.':'Notebook kept in this session. Export JSON to retain it when browser storage is unavailable.';}
  $('form').addEventListener('submit',event=>{event.preventDefault();try{const notebook=capture(),at=items.findIndex(n=>n.id===notebook.id);if(at<0){if(items.length>=20)throw Error('There are 20 saved notebooks. Export or remove one before saving another.');items.push(notebook);}else items[at]=notebook;currentId=notebook.id;refresh();$('list').value=notebook.id;persist();$('error').hidden=true;}catch(error){fail(error);}});
  $('new').addEventListener('click',()=>{beginAction();currentId=null;$('list').value='';$('title').value='Sequence research';$('notes').value='';$('error').hidden=true;$('status').textContent='New notebook. Current tool settings are retained until you save.';});
  $('load').addEventListener('click',async()=>{try{const notebook=items.find(n=>n.id===$('list').value);if(!notebook)throw Error('Choose a saved notebook.');await apply(notebook);}catch(error){fail(error);}});
  $('delete').addEventListener('click',()=>{const id=$('list').value;if(!items.some(n=>n.id===id)){fail(Error('Choose a saved notebook to remove.'));return;}if(removal!==id){removal=id;$('delete').textContent='Confirm removal of selected notebook';$('status').textContent='Select the removal button again to remove this saved notebook. Your current workspace stays available.';return;}items=items.filter(n=>n.id!==id);if(currentId===id)currentId=null;removal=null;$('delete').textContent='Remove selected notebook';refresh();persist();});
  $('list').addEventListener('change',()=>{removal=null;$('delete').textContent='Remove selected notebook';});
  $('json').addEventListener('click',()=>{try{download(JSON.stringify(capture(),null,2)+'\n','sequence-notebook.json');$('status').textContent='Complete notebook exported.';}catch(error){fail(error);}});
  $('share').addEventListener('click',async()=>{try{const value=capture();await clipboard.copy(notebookLink(location.href,value),'Notebook link copied, including its notes and selected settings.');}catch(error){fail(error);}});
  $('import').addEventListener('change',async()=>{
    const file=$('import').files[0];if(!file)return;const ticket=beginAction();
    try{
      if(file.size>200000)throw Error('Choose a notebook JSON file below 200 KB.');
      reading=true;setBusy(true);$('error').hidden=true;$('status').textContent='Reading notebook JSON.';
      const text=await file.text();if(ticket!==actionGeneration)return;
      reading=false;const notebook=validateNotebook(JSON.parse(text)),result=await apply(notebook,ticket);
      if(result.applied&&ticket===actionGeneration)$('status').textContent='Notebook imported and restored. Save it here or retain the original JSON file.';
    }catch(error){if(ticket===actionGeneration){fail(error);$('status').textContent='Notebook import or restoration failed. Some tool settings may already have changed.';}}
    finally{if(ticket===actionGeneration){reading=false;setBusy(false);$('import').value='';}}
  });
  addEventListener('storage',event=>{if(event.key===NOTEBOOK_KEY){const latest=readNotebooks(storage);if(latest.available){items=latest.items;refresh();if(!restorer.busy&&!reading)$('status').textContent='Saved notebook list updated from another tab. Current settings and notes remain unchanged.';}}});
  const shared=node('div');host.prepend(shared);
  function refreshShared(){
    shared.replaceChildren();
    try{
      const linked=readNotebookLink(location.href);if(!linked)return;validateParts(linked);
      const notice=node('p','A shared notebook is available. Load it to apply its settings. OEIS data is not downloaded automatically.'),button=node('button','Load shared notebook');button.type='button';
      button.addEventListener('click',async()=>{try{const result=await apply(linked);if(result.applied){notice.remove();button.remove();}}catch(error){fail(error);}});
      shared.append(notice,button);
    }catch(error){fail(error);}
  }
  addEventListener('hashchange',refreshShared);
  refresh();refreshShared();
  return {validate:validateParts,restore:apply,get busy(){return restorer.busy||reading;}};
}
