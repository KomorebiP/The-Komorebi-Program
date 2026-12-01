import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';
import {formulaBlocks,blockParts,scanSource} from '../website/assets/sequence-formula-blocks.mjs';
const cases=JSON.parse(fs.readFileSync(new URL('./fixtures/sequence_context_sfa04.json',import.meta.url)));
for(const c of cases)test(c.id,()=>{
 const blocks=formulaBlocks(c.lines);assert.deepEqual(blocks.map(b=>[b.first,b.last]),c.groups);assert.deepEqual(blocks.flatMap(b=>b.lines),c.lines);assert.deepEqual(blocks.flatMap(b=>blockParts(b).flatMap(p=>p.lines)),c.lines);
 if(c.roles)assert.deepEqual(blocks.flatMap(b=>blockParts(b).map(p=>p.role)),c.roles);if(c.diagnostics!==null)assert.deepEqual(blocks.map(b=>b.diagnostics),c.diagnostics);
});
test('invalid positions rejected and six bracket tokens recognized',()=>{
 for(const lines of [[{line:1,body:'x'},{line:1,body:'y'}],[{line:-1,body:'x'}],[{line:true,body:'x'}]])assert.throws(()=>formulaBlocks(lines));
 assert.deepEqual(scanSource('()[]{}').brackets,[...'()[]{}']);
});
