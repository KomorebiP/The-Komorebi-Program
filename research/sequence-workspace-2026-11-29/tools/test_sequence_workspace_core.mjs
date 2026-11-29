import test from 'node:test';
import assert from 'node:assert/strict';
import {workspaceState,workspaceLink,readWorkspaceLink,rationalDescriptor,modelWindow,causalTargets} from '../website/assets/sequence-workspace-core.mjs';
test('fragment state round-trips typed records without a large HTTP query',()=>{
 const state=workspaceState({panel:'connections',grammar:'modular',modulus:900,query:'Fibonacci',selected:rationalDescriptor('A000045'),models_sha256:'a'.repeat(64)});
 const url=workspaceLink('https://example.org/sequence-library.html?q=old',state);assert.equal(new URL(url).search,'');assert.deepEqual(readWorkspaceLink(url),state);
 assert.throws(()=>workspaceState({...state,modulus:11}));assert.throws(()=>workspaceState({...state,models_sha256:'bad'}));assert.throws(()=>workspaceState({...state,selected:{...state.selected,record_id:'foreign:A000045'}}));assert.throws(()=>workspaceState({...state,start:4097}));
});
test('old model, tool and filtered-search links retain their task',()=>{
 assert.equal(readWorkspaceLink('https://example.org/?model=A000045#sh-model-panel').panel,'inspect');
 assert.equal(readWorkspaceLink('https://example.org/?scope=families#library-search').searchMode,'advanced');
 assert.equal(readWorkspaceLink('https://example.org/#research-notebooks?notebook=x').tool,'notebook');
 assert.equal(readWorkspaceLink('https://example.org/?source=A000004&target=A000007#transfer-census').panel,'connections');
});
test('model coefficients use exact rational recurrence and archived offsets',()=>{
 const fibonacci={id:'A000045',offset:0,p:['0','1'],q:['1','-1','-1']};
 assert.deepEqual(modelWindow(fibonacci,0,10).terms,['0','1','1','2','3','5','8','13','21','34']);
 assert.equal(modelWindow(fibonacci,100,1).terms[0],'354224848179261915075');
 const half=modelWindow({offset:-2,p:['1'],q:['2','-1']},0,4);assert.deepEqual(half.terms,['1/2','1/4','1/8','1/16']);assert.equal(half.integer,false);assert.equal(half.offset,-2);
 assert.deepEqual(modelWindow({offset:3,p:['0'],q:['1']},2,2).terms,['0','0']);
 assert.throws(()=>modelWindow({...fibonacci,q:['0','1']},0,2));assert.throws(()=>modelWindow(fibonacci,0,65));
});
test('zero-source causal lookup allows only zero targets and omits self',()=>{
 const rows=[[1,0,null],[2,0,null],[3,0,1],[4,0,0]];
 assert.deepEqual(causalTargets(rows,1),[2]);assert.deepEqual(causalTargets(rows,4),[1,2,3]);assert.deepEqual(causalTargets(rows,9),[]);
});
