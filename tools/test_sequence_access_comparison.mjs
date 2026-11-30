import test from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {customSource,descriptor,validateWindowOrigin,workbenchRows,workbenchLink,readWorkbenchLink,comparisonCSV} from '../website/assets/sequence-workbench-core.mjs';
import {createComparisonCertificate,verifyComparisonCertificate,assessCertificateCatalogue} from '../website/assets/sequence-comparison-certificate.mjs';
import {notebookLink,readNotebookLink} from '../website/assets/sequence-notebook-core.mjs';
import {createNotebookRestorer,mountNotebooks} from '../website/assets/sequence-notebooks-ui.mjs';

const href='https://example.test/sequence-library.html';
const inputHash='6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8';
const origin={record_id:'SINS-01:rational:A000045',collection:'rational',id:'A000045',input_sha256:inputHash,scope:'Exact coefficients of the fixed archived P/Q model; local k maps to archived offset+k.'};
const window={title:'Fibonacci · selected window',offset:10,terms:['55','89','144','233'],origin};
const notebook=(id,parts)=>({schema:1,id,title:id,notes:'Selected finite windows',parts});
const deferred=()=>{let resolve,reject;const promise=new Promise((a,b)=>{resolve=a;reject=b;});return {promise,resolve,reject};};
const tick=()=>new Promise(resolve=>setImmediate(resolve));

test('legacy pasted windows retain their descriptors and exact arithmetic',()=>{
  const source=customSource({title:'Pasted',offset:-2,terms:['-1','9007199254740993','7']});
  assert.equal(source.id,'PASTED');assert.equal(source.key,'CUSTOM:-2:-1,9007199254740993,7');assert.equal(source.url,'');
  assert.deepEqual(descriptor(source),{type:'custom',title:'Pasted',offset:-2,terms:['-1','9007199254740993','7']});
  assert.equal(workbenchRows([source],{transform:'sum'}).series[0].rows[1].value,'9007199254740992');
  assert.deepEqual(readWorkbenchLink(workbenchLink(href,[source],{}),[],'').sources[0],source);
});

test('selected model and local windows preserve identity citations, offsets and terms through URLs and notebooks',()=>{
  const model=customSource(window,href),interactive=customSource({...window,origin:{...origin,collection:'interactive',id:'KSEQ-000025',record_id:'SINS-01:interactive:KSEQ-000025',record_sha256:'a'.repeat(64),scope:'Selected finite indexed integers from the interactive catalogue.'}},href);
  assert.equal(model.id,'A000045');assert.equal(model.receipt,undefined);assert.equal(interactive.id,'KSEQ-000025');
  const share=workbenchLink(href,[model,interactive],{alignment:'indices',count:4});
  const restored=readWorkbenchLink(share,[],'');
  assert.deepEqual(restored.sources.map(source=>descriptor(source)),[descriptor(model),descriptor(interactive)]);
  assert.deepEqual(workbenchRows(restored.sources,restored.state).series[0].rows.map(row=>[row.index,row.value]),[[10,'55'],[11,'89'],[12,'144'],[13,'233']]);
  const one=readWorkbenchLink(model.url,[],'');assert.equal(one.sources.length,1);assert.deepEqual(descriptor(one.sources[0]),descriptor(model));
  const saved=notebook('roundtrip',{comparison:{schema:1,state:restored.state,sources:restored.sources.map(descriptor)}});
  const fromNotebook=readNotebookLink(notebookLink(href,saved));assert.deepEqual(fromNotebook,saved);
  const snapshot=descriptor(model);snapshot.origin.scope='Changed citation';snapshot.terms[0]='0';
  assert.equal(model.origin.scope,origin.scope);assert.equal(model.terms[0],'55');
  assert.notEqual(model.key,interactive.key,'different origins cannot silently deduplicate identical finite integers');
  assert.equal(model.key,customSource({...window,origin:{...origin}},href).key);
});

test('malformed origin citations are rejected rather than downgraded to pasted inputs',()=>{
  const variants=[null,[],{}, {...origin,input_sha256:'bad'}, {...origin,input_sha256:'A'.repeat(64)}, {...origin,record_sha256:null}, {...origin,collection:'atlas'}, {...origin,record_id:'SINS-01:rational:A000001'}, {...origin,id:'A 000045'}, {...origin,scope:''}, {...origin,scope:'line\nbreak'}, {...origin,scope:'x'.repeat(2001)}, {...origin,extra:'ignored?'},Object.assign(Object.create({}),origin)];
  for(const bad of variants)assert.throws(()=>customSource({...window,origin:bad},href));
  assert.throws(()=>validateWindowOrigin(JSON.parse('{"__proto__":{},"record_id":"SINS-01:rational:A000045","collection":"rational","id":"A000045","input_sha256":"'+inputHash+'","scope":"citation"}')));
  const forged=new URL(workbenchLink(href,[customSource(window,href)],{})),data=JSON.parse(forged.searchParams.get('wb'));data.sources[0].origin.record_sha256='0';forged.searchParams.set('wb',JSON.stringify(data));
  assert.throws(()=>readWorkbenchLink(forged.href,[],''));
});

test('CSV appends origin citation fields without altering finite values or old columns',()=>{
  const source=customSource({...window,origin:{...origin,record_sha256:'b'.repeat(64),scope:'Citation with "quotes", and comma.'}},href);
  const csv=comparisonCSV(workbenchRows([source],{count:1})),lines=csv.split('\r\n');
  assert.ok(lines[0].startsWith('"series_id","series_name","index_kind","stored_index_or_export_position"'));
  for(const value of ['"origin_record_id"','"origin_input_sha256"','"origin_scope"','"A000045"','"10"','"55"',inputHash,'SINS-01:rational:A000045','Citation with ""quotes"", and comma.','Citation only; source identity and model replay not independently checked.'])assert.ok(csv.includes(value),value);
  assert.equal(csv.includes('PASTED'),false);
});

test('origin metadata does not become a catalogue authentication or model replay certificate',async()=>{
  const source=customSource({...window,origin:{...origin,record_sha256:'c'.repeat(64)}},href);
  const certificate=await createComparisonCertificate([source],{alignment:'indices',count:4});
  await verifyComparisonCertificate(certificate);
  assert.equal(certificate.sources[0].type,'custom');assert.equal(certificate.sources[0].id,'A000045');
  assert.equal(certificate.sources[0].catalogueReceipt,null);assert.equal(certificate.sources[0].origin,undefined);
  assert.equal(assessCertificateCatalogue(certificate,[{id:'A000045',record_sha256:'c'.repeat(64)}]).sources[0].status,'embedded-only');
  assert.deepEqual(certificate.series[0].rows.map(row=>[row.recordedIndex,row.raw]),[[10,'55'],[11,'89'],[12,'144'],[13,'233']]);
});

test('the standalone checker accepts a cited-window certificate and rejects changed finite integers',async()=>{
  const certificate=await createComparisonCertificate([customSource(window,href)],{count:4}),folder=mkdtempSync(join(tmpdir(),'sequence-access-certificate-')),filename=join(folder,'certificate.json');
  try{
    const run=()=>spawnSync(process.execPath,[fileURLToPath(new URL('./verify_sequence_comparison_certificate.mjs',import.meta.url)),filename],{encoding:'utf8'});
    writeFileSync(filename,JSON.stringify(certificate));const accepted=run();assert.equal(accepted.status,0,accepted.stderr);assert.equal(JSON.parse(accepted.stdout).exactRows,4);
    certificate.sources[0].terms[0]='54';writeFileSync(filename,JSON.stringify(certificate));const rejected=run();assert.equal(rejected.status,1);assert.match(rejected.stderr,/CERTIFICATE VERIFICATION FAILED/);
  }finally{rmSync(folder,{recursive:true,force:true});}
});

test('large valid cited windows remain exportable when their individual URL exceeds the link cap',()=>{
  const source=customSource({...window,terms:Array.from({length:64},(_,i)=>String(i+1)+'9'.repeat(298))},href);
  assert.equal(source.url,'');assert.equal(descriptor(source).terms.length,64);
  assert.throws(()=>workbenchLink(href,[source],{}),/too large/);
  assert.equal(notebook('large',{comparison:{schema:1,state:{},sources:[descriptor(source)]}}).parts.comparison.sources[0].origin.id,'A000045');
});

test('notebook restoration validates every part, awaits tool completion and restores workspace last',async()=>{
  const wait=deferred(),events=[],success=[];
  const tools={workspace:{validate(){events.push('validate workspace');},async restore(value,context){events.push('workspace start');assert.equal(context.isCurrent(),true);assert.equal(context.signal.aborted,false);await wait.promise;events.push('workspace done');}},comparison:{validate(){events.push('validate comparison');},restore(){events.push('comparison');}}};
  const restorer=createNotebookRestorer(tools,{onSuccess:value=>success.push(value.id)});
  const pending=restorer.restore(notebook('first',{workspace:{id:'A000045'},comparison:{window:window.terms}}));
  await tick();assert.equal(restorer.busy,true);assert.deepEqual(success,[]);
  assert.deepEqual(events,['validate workspace','validate comparison','comparison','workspace start']);
  wait.resolve();assert.equal((await pending).applied,true);assert.equal(restorer.busy,false);assert.deepEqual(success,['first']);
});

test('a superseded notebook cannot announce success or propagate an obsolete failure',async()=>{
  const wait=deferred(),commits=[],success=[],errors=[];let oldContext;
  const restorer=createNotebookRestorer({workspace:{async restore(value,context){if(value.id==='old'){oldContext=context;await wait.promise;}if(context.isCurrent())commits.push(value.id);}}},{onSuccess:next=>success.push(next.id),onError:error=>errors.push(error.message)});
  const old=restorer.restore(notebook('old',{workspace:{id:'old'}}));await tick();
  const latest=await restorer.restore(notebook('new',{workspace:{id:'new'}}));assert.equal(latest.applied,true);assert.equal(oldContext.signal.aborted,true);assert.equal(oldContext.isCurrent(),false);
  wait.reject(Error('late failure'));assert.deepEqual(await old,{applied:false,superseded:true});assert.deepEqual(commits,['new']);assert.deepEqual(success,['new']);assert.deepEqual(errors,[]);
});

test('invalid parts and current restore failures never report notebook success',async()=>{
  let mutations=0;const success=[],errors=[];
  const restorer=createNotebookRestorer({comparison:{restore(){mutations++;}},workspace:{async validate(value){if(value.bad)throw Error('invalid model');},async restore(){throw Error('shard failed');}}},{onSuccess:value=>success.push(value.id),onError:error=>errors.push(error.message)});
  await assert.rejects(restorer.restore(notebook('invalid',{comparison:{},workspace:{bad:true}})),/invalid model/);assert.equal(mutations,0);
  await assert.rejects(restorer.restore(notebook('failure',{workspace:{}})),/shard failed/);assert.equal(restorer.busy,false);assert.deepEqual(success,[]);assert.deepEqual(errors,['invalid model','shard failed']);
  await assert.rejects(restorer.restore(notebook('missing',{graph:{}})),/not available/);
});

// A tiny DOM fixture exercises notebook event wiring, including fragment
// changes and import/load races, without a browser or a dependency download.
class Element{
  constructor(tag='div'){this.tagName=tag;this.children=[];this.events={};this.value='';this.hidden=false;this.disabled=false;this.attributes={};this.classList={add(){}};this.textContent='';}
  append(...children){for(const child of children){child.parent=this;this.children.push(child);}}
  prepend(...children){for(const child of children)child.parent=this;this.children.unshift(...children);}
  replaceChildren(...children){for(const child of this.children)child.parent=null;this.children=[];this.append(...children);}
  remove(){if(this.parent)this.parent.children=this.parent.children.filter(child=>child!==this);this.parent=null;}
  setAttribute(key,value){this.attributes[key]=String(value);}
  addEventListener(key,callback){(this.events[key]??=[]).push(callback);}
  async dispatch(key){for(const callback of this.events[key]||[])await callback({preventDefault(){}});}
  querySelector(selector){if(selector==='[type="submit"]')return this.submit;return this.elements?.[selector.slice(4)]||null;}
  set innerHTML(value){this.elements={};for(const id of value.matchAll(/id="nb-([a-z]+)"/g))this.elements[id[1]]=new Element();this.elements.title.value='Sequence research';this.elements.form.submit=new Element('button');}
}

test('shared notebook offers refresh on hash changes and announce restoration only after the async tool finishes',async()=>{
  const previous=Object.fromEntries(['document','localStorage','location','addEventListener'].map(key=>[key,Object.getOwnPropertyDescriptor(globalThis,key)]));
  const events={},wait=deferred(),host=new Element();
  try{
    globalThis.document={createElement:tag=>new Element(tag)};globalThis.localStorage={getItem:()=>null,setItem(){}};globalThis.location={href:notebookLink(href,notebook('first',{workspace:{id:'first'}}))};globalThis.addEventListener=(key,callback)=>{(events[key]??=[]).push(callback);};
    mountNotebooks(host,{workspace:{restore:async()=>wait.promise}});
    const shared=host.children[0],firstButton=shared.children[1];assert.equal(firstButton.textContent,'Load shared notebook');
    const pending=firstButton.dispatch('click');await tick();assert.match(host.elements.status.textContent,/Restoring/);assert.equal(host.elements.form.submit.disabled,true);
    globalThis.location.href=notebookLink(href,notebook('second',{workspace:{id:'second'}}));for(const callback of events.hashchange)callback();
    const newButton=shared.children[1];assert.notEqual(newButton,firstButton);assert.equal(newButton.textContent,'Load shared notebook');
    wait.resolve();await pending;assert.match(host.elements.status.textContent,/Notebook restored/);assert.equal(host.elements.title.value,'first');assert.equal(shared.children.includes(newButton),true,'completion of the old offer must not remove a new shared notebook offer');
    await newButton.dispatch('click');assert.equal(host.elements.title.value,'second');assert.equal(shared.children.length,0);
    globalThis.location.href=href+'#comparison';for(const callback of events.hashchange)callback();assert.equal(shared.children.length,0);
  }finally{for(const [key,property]of Object.entries(previous))if(property)Object.defineProperty(globalThis,key,property);else delete globalThis[key];}
});

test('a new notebook cancels a pending file read and releases busy controls without a late imported success',async()=>{
  const previous=Object.fromEntries(['document','localStorage','location','addEventListener'].map(key=>[key,Object.getOwnPropertyDescriptor(globalThis,key)]));
  const wait=deferred(),host=new Element();let restores=0;
  try{
    globalThis.document={createElement:tag=>new Element(tag)};globalThis.localStorage={getItem:()=>null,setItem(){}};globalThis.location={href};globalThis.addEventListener=()=>{};
    mountNotebooks(host,{workspace:{restore(){restores++;}}});host.elements.import.files=[{size:100,text:()=>wait.promise}];host.elements.import.value='C:\\fakepath\\late.json';
    const pending=host.elements.import.dispatch('change');await tick();assert.equal(host.elements.form.submit.disabled,true);
    await host.elements.new.dispatch('click');assert.equal(host.elements.form.submit.disabled,false);assert.equal(host.elements.import.value,'');wait.resolve(JSON.stringify(notebook('late',{workspace:{}})));await pending;
    assert.equal(restores,0);assert.equal(host.elements.title.value,'Sequence research');assert.match(host.elements.status.textContent,/New notebook/);
  }finally{for(const [key,property]of Object.entries(previous))if(property)Object.defineProperty(globalThis,key,property);else delete globalThis[key];}
});

test('a current shared-notebook restore failure is shown without changing notebook metadata or claiming success',async()=>{
  const previous=Object.fromEntries(['document','localStorage','location','addEventListener'].map(key=>[key,Object.getOwnPropertyDescriptor(globalThis,key)])),host=new Element();
  try{
    globalThis.document={createElement:tag=>new Element(tag)};globalThis.localStorage={getItem:()=>null,setItem(){}};globalThis.location={href:notebookLink(href,notebook('failing',{workspace:{}}))};globalThis.addEventListener=()=>{};
    const api=mountNotebooks(host,{workspace:{async restore(){throw Error('Model shard unavailable');}}});
    await host.children[0].children[1].dispatch('click');assert.equal(api.busy,false);assert.equal(host.elements.form.submit.disabled,false);assert.equal(host.elements.title.value,'Sequence research');assert.match(host.elements.error.textContent,/Model shard unavailable/);assert.match(host.elements.status.textContent,/could not be completely restored/);assert.doesNotMatch(host.elements.status.textContent,/Notebook restored/);
  }finally{for(const [key,property]of Object.entries(previous))if(property)Object.defineProperty(globalThis,key,property);else delete globalThis[key];}
});
