import test from 'node:test';import assert from 'node:assert/strict';
import {modelReading,recordRelations} from '../website/assets/sequence-record-reading.mjs';
import {associatedLabels} from '../website/assets/sequence-formula-library.mjs';
test('Fibonacci exposes its GF, coefficient formula and recurrence with the correct local origin',()=>{
 const r=modelReading({id:'A000045',offset:0,p:['0','1'],q:['1','-1','-1']});
 assert.equal(r.formulas[0].expression,'B(x) = (x)/(1 - x - x^2)');assert.equal(r.formulas[2].expression,'b(k) = b(k-1) + b(k-2), k >= 2');assert.equal(r.formulas.length,3);assert.equal(r.source_identity,'CONDITIONAL');
});
test('nonunit denominators, polynomial parts, zero models and trailing zeros retain their domains',()=>{
 assert.equal(modelReading({id:'A',offset:-3,p:['1','0','1'],q:['2','-2','0']}).homogeneous_start,3);
 assert.equal(modelReading({id:'B',offset:5,p:['0'],q:['1']}).formulas[2].expression,'b(k) = 0, k >= 1');
 assert.throws(()=>modelReading({offset:0,p:['1'],q:['0','1']}));assert.throws(()=>modelReading({offset:0.5,p:['1'],q:['1']}));
});
test('large coefficient polynomials use declared symbols without false truncated equalities',()=>{
 const r=modelReading({offset:0,p:Array(80).fill('1'),q:['1','-1']});assert.equal(r.explicit_polynomials,false);assert.equal(r.formulas[0].expression,'B(x) = (P(x))/(1 - x)');assert.equal(r.homogeneous_start,80);
});
test('associations are immutable and direct relationships ignore lexical mentions',()=>{
 const a=Object.freeze(['A000045']);assert.deepEqual(associatedLabels({collection:'rational',id:'A000045',oeis:a}),['A000045']);
 const library=[{record_id:'I:1',oeis:['A000045'],formulas:[{expression:'F'}]},{record_id:'I:2',oeis:[],text:'A000045',formulas:[{expression:'other'}]}];
 const profile=recordRelations({collection:'rational',id:'A000045',record_id:'R:45'},library,{edges:[{key:'yes',target:'A000045',inputs:['A001906']},{key:'no',target:'A000001',inputs:['A000002'],expression:'A000045'}]});
 assert.deepEqual(profile.records.map(r=>r.record_id),['I:1']);assert.deepEqual(profile.edges.map(r=>r.key),['yes']);
});
