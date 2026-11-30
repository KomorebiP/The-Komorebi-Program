import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';import {gunzipSync} from 'node:zlib';
import {formulaBlocks,previewSource,storedFormulas} from '../website/assets/sequence-formula-blocks.mjs';
const row=(line,body)=>({line,body,notation_mask:0});
test('OEIS authored blocks retain context, conditions, tables and closing attribution',()=>{
 const source=[row(10,'From _Author_: (Start)'),row(11,'For n > 0:'),row(12,'a(n) = n^2.'),row(13,'  | n | a(n) |'),row(14,'(End)'),row(15,'a(0) = 0.')],b=formulaBlocks(source);
 assert.equal(b.length,2);assert.deepEqual(b[0].lines,source.slice(0,5));assert.equal(b[0].closed,true);assert.equal(previewSource(b[0]),null);assert.equal(b[1].body,'a(0) = 0.');
});
test('continuation lines and multiline expressions retain original boundaries',()=>{
 const source=[row(1,'a(n) = (n +'),row(2,'1)/2; b(n) = 3.'),row(3,'Separate claim. Connected prose stays on this line.')],b=formulaBlocks(source);
 assert.equal(b.length,2);assert.equal(b[0].body,source[0].body+'\n'+source[1].body);assert.equal(b[1].lines.length,1);
});
test('gaps and unclosed blocks never fabricate missing source text',()=>{
 const b=formulaBlocks([row(1,'(Start)'),row(2,'a(n)=n'),row(5,'a(n)=n+1')]);assert.equal(b.length,2);assert.equal(b[0].closed,false);assert.equal(b[1].first,5);
 assert.equal(previewSource(formulaBlocks([row(1,'a(n)=n. - _Example_, Jan 01 2000')])[0]),'a(n)=n.');
});
test('complete retained archive roundtrips every physical line without content or ordering loss',()=>{
 const folder=new URL('../research/sequence-access-2026-11-30/data/archive/',import.meta.url);let labels=0,lines=0,blocks=0,authored=0;
 for(let i=0;i<41;i++){const shard=JSON.parse(gunzipSync(fs.readFileSync(new URL(String(i).padStart(2,'0')+'.json.gz',folder))));for(const r of shard.records){const b=formulaBlocks(r.formulas);assert.deepEqual(b.flatMap(x=>x.lines),r.formulas);labels++;lines+=r.formulas.length;blocks+=b.length;authored+=b.filter(x=>x.reason==='explicit OEIS block').length;}}
 assert.equal(labels,193545);assert.equal(lines,547653);console.log(JSON.stringify({record_id:'SRD-01:complete-source-roundtrip',labels,lines,blocks,authored,scope:'Reading structure and exact retained source conservation; no mathematical identities inferred.'}));
});

test('catalogue expression/plain/formula variants keep every stored representation and its attribution',()=>{
 const formulas=Array.from({length:9},(_,i)=>({expression:'a(n)='+i,title:'Variant '+i,note:'Domain n>=0',source:'https://example.test/source'}));const result=storedFormulas({formulas});assert.equal(result.length,9);assert.equal(result[8].expression,'a(n)=8');assert.equal(result[8].note,'Domain n>=0');assert.equal(result[8].source,'https://example.test/source');assert.deepEqual(storedFormulas({formulas:['a(n)=n',{plain:'b(n)=n+1'},{formula:'c(n)=n+2'}]}).map(x=>x.expression),['a(n)=n','b(n)=n+1','c(n)=n+2']);
});
