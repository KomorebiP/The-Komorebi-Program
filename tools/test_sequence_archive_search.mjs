import test from 'node:test';import assert from 'node:assert/strict';
import {archiveFilters,archivePlan,archiveMatch,archiveExcerpt} from '../website/assets/sequence-archive-search-core.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const m={shards:[{bucket:0,gzip_bytes:100,formula_lines:20},{bucket:1,gzip_bytes:200,formula_lines:30}]};
const record={id:45,name:'Fibonacci numbers'},formula={body:'G.f.: x / (1 - x - x^2).',notation_mask:1};
test('field, notation and source range intersect without changing lexical scope',()=>{
  const match=(q,f)=>archiveMatch(record,formula,archivePlan(m,q,f));
  assert.equal(match('Fibonacci',{field:'name'}),true);assert.equal(match('Fibonacci',{field:'formula'}),false);
  assert.equal(match('x^2',{field:'formula'}),true);assert.equal(match('x^2',{field:'name'}),false);
  assert.equal(match('A45',{notation:0}),true);assert.equal(match('A45',{notation:1}),false);
  assert.equal(match('',{notation:0,bucket:0}),true);
  assert.equal(archivePlan(m,'A45',{bucket:1}).shards.length,0);
  assert.deepEqual(archivePlan(m,'numbers',{bucket:0}).shards,[m.shards[0]]);
  assert.equal(archivePlan(m,'numbers').bytes,300);
});
test('unbounded empty input, forged filters and type coercions are rejected',()=>{
  assert.throws(()=>archivePlan(m,''));assert.throws(()=>archivePlan(m,'x'.repeat(201)));
  for(const f of [{field:'regex'},{notation:26},{notation:'1'},{bucket:-1},{bucket:41},{bucket:'0'}])assert.throws(()=>archiveFilters(f));
});
test('late source matches appear in bounded literal previews',()=>{
  const body='a'.repeat(1400)+'gamma(z)'+'b'.repeat(1000),preview=archiveExcerpt(body,['gamma']);
  assert.match(preview,/gamma\(z\)/);assert.equal(preview.startsWith('…'),true);assert.ok(preview.length<=602);
});
test('physical source lines and archive filters survive links and old states remain valid',()=>{
  const r={collection:'archive',id:'A000045',record_id:'SUI-01:archive:A000045',line:27};
  const state=workspaceState({panel:'inspect',selected:r,records:[r],archive:{field:'formula',notation:0,bucket:0}});
  assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/library',state)),state);
  assert.deepEqual(workspaceState().archive,{field:'all',notation:'',bucket:'',unit:'blocks'});
  for(const line of [-1,1.5,'27',1000001])assert.throws(()=>workspaceState({selected:{...r,line}}));
});
