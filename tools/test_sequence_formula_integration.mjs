import test from 'node:test';import assert from 'node:assert/strict';
import {formulaBlocks,blockParts,previewInput,previewLabel,previewSource} from '../website/assets/sequence-formula-blocks.mjs';
import {formulaLibrary,associatedLabels,relatedFormulas,searchFormulas} from '../website/assets/sequence-formula-library.mjs';
import {archivePlan,archiveMatch,archiveUnits} from '../website/assets/sequence-archive-search-core.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
import {formulaLatex} from '../website/assets/math-display.mjs';
const row=(line,body,notation_mask=0)=>({line,body,notation_mask});
test('heading, domain, continued expression and separate attribution stay connected',()=>{
 const source=[row(1,'From _Example_:'),row(2,'For n >= 0:'),row(3,'a(n) = (n +'),row(4,'1)/2.'),row(5,'- _Example_, Jan 01 2000'),row(6,'a(n) = 2^n.')];
 const blocks=formulaBlocks(source);assert.equal(blocks.length,2);assert.deepEqual(blocks.flatMap(b=>b.lines),source);
 const parts=blockParts(blocks[0]);assert.deepEqual(parts.flatMap(p=>p.lines),source.slice(0,5));assert.equal(parts.filter(p=>p.kind==='expression').length,1);assert.equal(parts.find(p=>p.kind==='expression').body,'a(n) = (n +\n1)/2.');
});
test('connected search combines physical lines and lexical masks but never crosses blocks',()=>{
 const record={id:45,name:'Example',formulas:[row(1,'(Start)'),row(2,'For n >= 0:'),row(3,'a(n)=binomial(n,2).',256),row(4,'(End)'),row(5,'Unrelated qfactorial')]};
 const manifest={shards:[]},plan=archivePlan(manifest,'n >= binomial',{unit:'blocks',field:'formula',notation:8});
 const units=archiveUnits(record,plan);assert.equal(units.length,2);assert.equal(archiveMatch(record,units[0],plan),true);assert.equal(archiveMatch(record,units[1],plan),false);
 assert.equal(record.formulas.some(f=>archiveMatch(record,f,archivePlan(manifest,'n >= binomial',{field:'formula'}))),false);
 assert.equal(units.some(b=>archiveMatch(record,b,archivePlan(manifest,'binomial qfactorial',{unit:'blocks'}))),false);
});
test('only declared associations connect library records; lexical mentions do not',()=>{
 const entries=[{id:'K1',oeis:'A000045',formulas:[{expression:'a(n)=n',title:'Formula',note:'n>=0',source:'paper.html'}]},{id:'K2',formulas:['A000045 mentioned as a lead']}];
 const records=[{id:'K1',record_id:'R:K1',collection:'interactive',title:'Construction'},{id:'K2',record_id:'R:K2',collection:'interactive',title:'Mention'},{id:'G1',record_id:'R:G1',collection:'graph',oeis:['A000045'],title:'Graph',reading:{formulas:[{plain:'b(n)=2*n',note:'n>=1'}]}}];
 const lib=formulaLibrary(entries,records);assert.equal(lib.length,3);assert.deepEqual(searchFormulas(lib,'A45').map(r=>r.id),['K1','G1']);assert.deepEqual(relatedFormulas(lib,['A000045'],'R:K1').map(r=>r.id),['G1']);assert.equal(lib[0].formulas[0].source,'paper.html');assert.deepEqual(associatedLabels({collection:'archive',id:'A000045'}),['A000045']);assert.equal(searchFormulas(lib,'n>=1').length,1);
});
test('new searches save blocks and formula query; explicit old line-mode states retain their unit',()=>{
 const state=workspaceState({formulaQuery:'Hankel'});assert.equal(state.archive.unit,'blocks');assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/',state)),state);
 assert.deepEqual(workspaceState({archive:{field:'formula'}}).archive,{field:'formula',notation:'',bucket:''});assert.throws(()=>workspaceState({archive:{unit:'semantic'}}));assert.throws(()=>workspaceState({formulaQuery:'x'.repeat(201)}));
});
test('explicit GF labels and standard binomial notation transcribe without altering source',()=>{
 assert.equal(previewInput('G.f.: x/(1-x-x^2).'),'x/(1-x-x^2).');assert.equal(previewInput('E.g.f.: exp(x).'),'exp(x).');assert.match(formulaLatex(previewInput('a(n)=binomial(n,2).')),/\\binom/);assert.equal(formulaLatex(previewInput('Unresolved prose about a(n).')),null);
 assert.match(formulaLatex('a(n)=A000688(n)+A060689(n).'),/\\operatorname\{A000688\}/);
 const two='a(n)=n^2. - _Example_, Jan 01 2000 for n>=5. - _Other_, Jan 01 2001';assert.equal(previewSource(formulaBlocks([row(1,two)])[0]),'a(n)=n^2. - _Example_, Jan 01 2000 for n>=5.');assert.equal(formulaLatex(previewInput(previewSource(formulaBlocks([row(1,two)])[0]))),null);
 assert.equal(previewInput('G.f.: t/(1-t).'),'t/(1-t).');assert.equal(previewLabel('E.g.f.: exp(t).'),'E.g.f.:');const conditional='a(n)=n^2. - _Example_, Jan 01 2000 for n >= 5';assert.equal(previewSource(formulaBlocks([row(1,conditional)])[0]),conditional);assert.equal(formulaLatex(previewInput(conditional)),null);assert.equal(previewSource(formulaBlocks([row(1,'a(n)=n^2. - _Example_, Jan 01 2000.')])[0]),'a(n)=n^2.');
});
