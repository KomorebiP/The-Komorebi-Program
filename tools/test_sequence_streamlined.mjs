import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';
import {finiteSumReading,formulaKind} from '../website/assets/sequence-explicit-sums.mjs';
import {formatNetworkMath} from '../website/assets/sequence-network-format.mjs';
test('finite sums state the correct local origin, domain and endpoint conventions',()=>{
 const fib=finiteSumReading({id:'A000045',offset:0,p:['0','1'],q:['1','-1','-1']});assert.match(fib.latex,/binom\{n-1-j\}\{j\}/);assert.match(fib.expression,/b\(0\)=0/);
 const general=finiteSumReading({offset:-4,p:['3','1'],q:['2','-1','4']});assert.match(general.note,/a\(-4\+n\)/);assert.match(general.note,/0\^0 equal 1/);assert.match(general.latex,/q_0/);
 assert.match(finiteSumReading({offset:1,p:['2','0','3'],q:['5']}).expression,/p_n \/ q_0/);assert.throws(()=>finiteSumReading({offset:0,p:['1'],q:['0','1']}));
 assert.equal(formulaKind('Recurrence from the generating function'),'Recurrences');assert.equal(formulaKind('Binet formula'),'Closed forms');
});
test('all 41 pinned Riordan operators show the exact substitution with source premises',()=>{
 const network=JSON.parse(fs.readFileSync(new URL('../manifests/sequence-transfer-network.json',import.meta.url),'utf8')),edges=network.edges.filter(e=>e.kind==='riordan');assert.equal(edges.length,41);
 for(const e of edges){const original=e.expression,v=formatNetworkMath(e);assert.ok(v.tex.includes('\\frac')||v.tex.includes('G_'));assert.ok(v.tex.includes(e.target));assert.ok(v.tex.includes(e.inputs[0]));assert.equal(v.parameters.length,4);assert.match(v.help,/remain premises/);assert.equal(e.expression,original);assert.doesNotMatch(v.tex,/[\f\r]/);}
 const v=formatNetworkMath(edges.find(e=>e.expression==='R[c=-1,s=1,r=1,t=1] OGF transform'));assert.match(v.tex,/\\frac\{1\}\{1\+x\}/);assert.match(v.tex,/\\frac\{x\}\{1\+x\}/);assert.match(v.plain,/1\/\(1\+x\)/);
});
