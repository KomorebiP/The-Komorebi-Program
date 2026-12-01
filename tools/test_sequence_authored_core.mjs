import test from 'node:test';import assert from 'node:assert/strict';
import {authoredConfig,authoredToolState,authoredWindow,authoredRecordWindow,authoredPreset,authoredCSV} from '../website/assets/sequence-authored-core.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const block={kind:'block',d:2,r:0,q:1,weights:[1,1],weight:'one'};
test('zero powers, signed parameters and all exact index bounds retain their meaning',()=>{
 assert.deepEqual(authoredWindow(block,0,8).terms,['1','1','2','3','6','10','20','35']);
 assert.deepEqual(authoredWindow({...block,q:0,r:0},0,6).terms,['1','1','0','0','0','0']);
 assert.deepEqual(authoredWindow({...block,weights:[0,0]},64,64).terms,Array(64).fill('0'));
 const a=authoredWindow({...block,d:1,weights:[1],r:-1,q:2},120,8);assert.equal(a.terms[7],String(3n**127n));
 assert.throws(()=>authoredWindow(block,127,2),/indices/);assert.throws(()=>authoredWindow(block,0,65));
});
test('polynomial kernels preserve formal numerator and denominator coefficients',()=>{
 assert.deepEqual(authoredWindow({kind:'kernel',phi:[1,1,1],numerator:[1],denominator:[1]},0,6).terms,['1','1','3','7','19','51']);
 assert.deepEqual(authoredWindow({kind:'kernel',phi:[1],numerator:[0,1],denominator:[1,-1,-1]},0,8).terms,['0','1','1','2','3','5','8','13']);
 assert.equal(authoredWindow({kind:'kernel',phi:[-2],numerator:[3],denominator:[1,-1]},127,1).terms[0],String(3n*(-2n)**127n));
});
test('saved calculator parameters roundtrip through workspace fragments without changing a selected record',()=>{
 const selected={collection:'interactive',id:'KFOR-AK-14',record_id:'SINS-01:interactive:KFOR-AK-14'},state=workspaceState({selected,authored:{config:{...block,q:-2},start:32,count:32}}),url=workspaceLink('https://example.test/sequence-library.html',state);
 assert.deepEqual(readWorkspaceLink(url),state);assert.equal(new URL(url).search,'');assert.deepEqual(state.selected,selected);
 assert.throws(()=>workspaceState({authored:{config:block,start:100,count:64}}));assert.equal('authored' in workspaceState(),false);
});
test('malformed, unsupported and excessive settings are rejected before arithmetic',()=>{
 for(const c of [{...block,d:0},{...block,d:9},{...block,d:true},{...block,q:'1e2'},{...block,weights:[1]},{...block,weight:'__proto__'},{...block,eval:'x'},{...block,d:3,weights:[1,1,1],weight:'channels'},{kind:'kernel',phi:[0,1],denominator:[1]},{kind:'kernel',phi:[1],denominator:[2]},{kind:'kernel',phi:Array(10).fill(1),denominator:[1]}])assert.throws(()=>authoredConfig(c));
 assert.throws(()=>authoredToolState({config:block,start:0,count:24,extra:true}));
});
test('a fixed record is cross-checked before extension and cannot acquire a forged identity',()=>{
 const row={id:'KFOR-AK-13',source_example:13,authored_kernel_addition:true,construction_parameters:{d:2,r:0,q:2,weights:[1,1],block_weight:'1'},offset:0};row.terms=authoredWindow({...block,q:2},0,24).terms;
 assert.equal(authoredRecordWindow(row,32,64).verified_prefix,24);const before=structuredClone(row);assert.deepEqual(authoredPreset(row),{...block,q:2});assert.deepEqual(row,before);
 const wrong=structuredClone(row);wrong.terms[7]='999';assert.throws(()=>authoredRecordWindow(wrong,64,24),/disagree/);assert.equal(authoredPreset({...row,id:'A000045'}),null);
 assert.match(authoredCSV(authoredRecordWindow(row,24,8)),/^index,exact_integer,construction\r\n/);
});
