import test from 'node:test';import assert from 'node:assert/strict';
import {prefixConfig,prefixValues,prefixConnection,PREFIX_DEFAULT} from '../website/assets/sequence-prefix-sums-core.mjs';
import {authoredWindow,authoredToolState,authoredCSV} from '../website/assets/sequence-authored-core.mjs';
test('partial sums and exact inverse include zero boundary, zero weight and negative weights',()=>{
 const c={...PREFIX_DEFAULT,d:1,u:2,v:0,q:1,r:0,weights:[1],alpha:[1],beta:[2]};
 assert.deepEqual(prefixValues(c,8).values,[1n,3n,7n,15n,31n,63n,127n,255n]);assert.deepEqual(prefixValues({...c,t:0},8).values,Array.from({length:8},(_,i)=>2n**BigInt(i)));assert.deepEqual(prefixValues({...c,t:-1},5).values,[1n,1n,3n,5n,11n]);
});
test('partial-sum settings are guarded, saved and exported with exact index origin',()=>{
 const report=authoredWindow(PREFIX_DEFAULT,64,8);assert.equal(report.terms.length,8);assert.match(authoredCSV(report),/"64"/);assert.match(authoredCSV(report),/""t"":1/);assert.deepEqual(authoredToolState({config:PREFIX_DEFAULT,start:64,count:8}).config,PREFIX_DEFAULT);
 for(const raw of [{...PREFIX_DEFAULT,t:13},{...PREFIX_DEFAULT,t:'1.5'},{...PREFIX_DEFAULT,extra:1},{...PREFIX_DEFAULT,alpha:[]}])assert.throws(()=>prefixConfig(raw));assert.throws(()=>authoredWindow(PREFIX_DEFAULT,127,2));
});
test('typed forward and inverse require every source parameter and the actual weight',()=>{
 const {t,kind,...base}=PREFIX_DEFAULT,a={kind:'recurrence',...base};assert.ok(prefixConnection(a,PREFIX_DEFAULT,'weighted-prefix',1));assert.ok(prefixConnection(PREFIX_DEFAULT,a,'prefix-difference',1));assert.equal(prefixConnection(a,PREFIX_DEFAULT,'weighted-prefix',-1),false);assert.equal(prefixConnection({...a,u:2},PREFIX_DEFAULT,'weighted-prefix',1),false);assert.equal(prefixConnection(PREFIX_DEFAULT,a,'weighted-prefix',1),false);
});
