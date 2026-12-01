import test from 'node:test';import assert from 'node:assert/strict';
import {expressionTex,contextualRows,sourceWindow} from '../website/assets/sequence-contextual-formulas.mjs';
test('safe declarative math formatting retains aliases and floors',()=>{
 assert.match(expressionTex(['div',['symbol','u_1'],['const',2,1]]),/\\frac/);
 assert.match(expressionTex(['call','floor',['div',['n'],['const',5,1]]]),/lfloor/);
 assert.throws(()=>expressionTex(['exec','arbitrary']));
});
test('source windows retain exact indices and reject rounding or noninteger values',()=>{
 assert.equal(sourceWindow({window:{offset:'2',terms:['0','-2','9007199254740993']}}).offset,2);
 for(const offset of ['9007199254740993','1.5','00'])assert.throws(()=>sourceWindow({window:{offset,terms:['1']}}));
 assert.throws(()=>sourceWindow({window:{offset:'0',terms:['1/2']}}));
});
test('source leads are retrieved by explicit A-number association',()=>{
 assert.deepEqual(contextualRows({schema:1,records:[{oeis_id:'A000045'},{oeis_id:'A002266'}]},['A002266']),[{oeis_id:'A002266'}]);
 assert.throws(()=>contextualRows({records:[]},[]));
});
