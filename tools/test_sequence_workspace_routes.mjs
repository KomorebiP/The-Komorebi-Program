import test from 'node:test';
import assert from 'node:assert/strict';
import {canonicalWorkspaceURL,WORKSPACE_ROUTES} from '../website/assets/sequence-route-compat.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
import {mountReadingOptions} from '../website/assets/sequence-reading-options.mjs';
test('all nine retained interactive routes enter the canonical workspace task',()=>{
  for(const [route,anchor]of Object.entries(WORKSPACE_ROUTES)){
    const url=new URL(canonicalWorkspaceURL('https://example.test/project/'+route));
    assert.equal(url.pathname,'/project/sequence-library.html');assert.equal(url.hash,'#'+anchor);
    const state=readWorkspaceLink(url.href);assert.notEqual(state.panel,'find',route);
  }
});
test('route migration preserves Unicode, notebook fragments and legacy tool parameters',()=>{
  for(const [route,query,fragment]of [['sequence-workspace.html','notebook=abc','research-notebooks?notebook=xyz'],['sequence-compare.html','wb=a%2Bb%3D','comparison?wb=exact'],['sequence-transfers.html','tr-source=KOM085&tr-count=12','tr-matrices'],['sequence-research.html','q=%CE%B8&paper=SF-VI','family-explorer']]){
    const original=new URL('https://example.test/'+route+'?'+query+'#'+fragment),next=new URL(canonicalWorkspaceURL(original.href));
    assert.equal(next.search,original.search);assert.equal(next.hash,original.hash);
  }
  assert.equal(canonicalWorkspaceURL('https://example.test/sequence-closed-forms.html'),null);
});
test('network queries stay separate from sequence queries and retain exact relation filters',()=>{
  const url=canonicalWorkspaceURL('https://example.test/sequence-network.html?q=A000045#sequence-network');
  assert.equal(new URL(url).searchParams.has('q'),false);assert.equal(readWorkspaceLink(url).networkQuery,'A000045');
  const state=workspaceState({panel:'connections',networkQuery:'text:A000045',networkKind:'gauge',reading:{display:'both',size:'large',wrap:'scroll'}});
  assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/sequence-library.html',state)),state);
  assert.throws(()=>workspaceState({networkKind:'invented'}));assert.throws(()=>workspaceState({reading:{size:'huge'}}));
});
test('query-only saved tool links open their actual panel',()=>{
  for(const [key,tool]of [['wb','comparison'],['tr-source','finite'],['graph','graph'],['identify','identify'],['modular','modular'],['notebook','notebook']]){
    const state=readWorkspaceLink('https://example.test/sequence-library.html?'+key+'=saved');assert.equal(state.panel,'tools');assert.equal(state.tool,tool);
  }
});
test('legacy Combined workspace search links open Search instead of the notebook',()=>{
  for(const fragment of ['','#library-search']){
    const original='https://example.test/sequence-workspace.html?q=Fibonacci&scope=families'+fragment,url=canonicalWorkspaceURL(original),state=readWorkspaceLink(url);
    assert.equal(new URL(url).hash,'#library-search');assert.equal(new URL(url).search,new URL(original).search);assert.equal(state.panel,'find');assert.equal(state.searchMode,'advanced');assert.equal(state.query,'Fibonacci');
  }
  assert.equal(new URL(canonicalWorkspaceURL('https://example.test/sequence-workspace.html#library-search')).hash,'#library-search');
});
test('site math controls and workspace reading preferences stay synchronized without event loops',()=>{
  const previous={window:globalThis.window,addEventListener:globalThis.addEventListener,localStorage:globalThis.localStorage},events=new EventTarget(),fields=new Map();
  const field=id=>{if(!fields.has(id))fields.set(id,Object.assign(new EventTarget(),{hidden:false,value:'',textContent:''}));return fields.get(id);};
  const host={dataset:{},querySelector:field},saved=new Map();let changes=0;
  globalThis.addEventListener=events.addEventListener.bind(events);globalThis.localStorage={getItem:k=>saved.get(k),setItem:(k,v)=>saved.set(k,v)};
  globalThis.window={KomorebiMath:{mode:'typeset',setMode(mode){changes++;this.mode=mode;events.dispatchEvent(new CustomEvent('math-display-change',{detail:{mode}}));}}};
  try{
    const options=mountReadingOptions(host);assert.equal(window.KomorebiMath.mode,'typeset');assert.equal(host.dataset.formulaDisplay,'typeset');
    field('#uws-formula-display').value='both';field('#uws-formula-display').dispatchEvent(new Event('change'));assert.equal(window.KomorebiMath.mode,'typeset');assert.equal(options.snapshot().display,'both');
    window.KomorebiMath.setMode('plain');assert.equal(field('#uws-formula-display').value,'source');assert.equal(host.dataset.formulaDisplay,'source');
    window.KomorebiMath.setMode('typeset');assert.equal(field('#uws-formula-display').value,'typeset');assert.equal(options.snapshot().display,'typeset');
    options.restore({display:'both',size:'large',wrap:'scroll'});assert.equal(window.KomorebiMath.mode,'typeset');assert.equal(options.snapshot().display,'both');assert.equal(changes,2);
  }finally{for(const [key,value]of Object.entries(previous)){if(value===undefined)delete globalThis[key];else globalThis[key]=value;}}
});
