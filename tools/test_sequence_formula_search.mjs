import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';
import {checkedFormulaLibrary,searchCheckedFormulas,searchUnifiedFormulas,evidenceFilter} from '../website/assets/sequence-formula-search.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const folder=new URL('../research/sequence-contextual-formulas-2026-12-01/data/',import.meta.url);
const rows=fs.readFileSync(new URL('candidates.jsonl',folder),'utf8').trim().split('\n').map(JSON.parse),owners=fs.readFileSync(new URL('sources.jsonl',folder),'utf8').trim().split('\n').map(JSON.parse);
const data={schema:1,records:rows,source_names:Object.fromEntries(owners.map(r=>[r.id,r.name]))},groups=checkedFormulaLibrary(data);
const maintained=[{id:'K1',record_id:'M:K1',title:'Floor construction',oeis:['A002266'],formulas:[{title:'Formula',expression:'floor(n/5)'}]}];
test('complete checked corpus groups declarations by true owner with no source mutation',()=>{
 const before=JSON.stringify(data),found=searchUnifiedFormulas(maintained,groups,'');
 assert.deepEqual(found.counts,{maintained_records:1,source_sequences:826,source_declarations:839,certified_declarations:666});
 assert.equal(found.records[0].record_id,'M:K1');assert.equal(found.records[1].evidence,'checked-source');
 assert.equal(new Set(groups.flatMap(g=>g.source_leads.map(r=>r.record_id))).size,839);assert.equal(searchCheckedFormulas(groups,'','certified').length,662);
 assert.equal(JSON.stringify(data),before);assert.equal(groups.find(r=>r.id==='A002266').title,owners.find(r=>r.id==='A002266').name);
});
test('math queries find formulas, scalar aliases and whitespace variants in one declaration',()=>{
 for(const query of ['floor(n/5)','floor ( n / 5 )','⌊n/5⌋']){assert.ok(searchCheckedFormulas(groups,query).some(r=>r.id==='A002266'),query);assert.equal(searchUnifiedFormulas(maintained,groups,query).counts.maintained_records,1);}
 assert.ok(searchCheckedFormulas(groups,'m = floor(n/2)').some(r=>r.id==='A024853'));
 assert.ok(searchCheckedFormulas(groups,'recurrence floor(n/5)','certified').some(r=>r.id==='A002266'));
 assert.equal(searchCheckedFormulas(groups,'B(x) = P(x) / Q(x)','certified').length,662);
});
test('accepted function spellings share the same search normalization',()=>{
 for(const [original,alias] of [['ceiling','ceil'],['binomial','binom'],['Fibonacci','fib']]){
  const row=rows.find(r=>r.parsed.expression_source.includes(original+'('));assert.ok(row,original);
  const query=row.parsed.expression_source.replaceAll(original+'(',alias+'(');assert.ok(searchCheckedFormulas(groups,query).some(g=>g.id===row.oeis_id),query);
 }
});
test('separate declarations never combine their words into a fabricated hit',()=>{
 const examples=['alpha','beta'].map((math_source,i)=>({...structuredClone(rows[0]),oeis_id:'A012345',record_id:'SFA-08:source:A012345:'+i+':0000000000000000',parsed:{...rows[0].parsed,math_source,aliases:[]},model:undefined,model_certificate:undefined}));
 const local=checkedFormulaLibrary({schema:1,records:examples});assert.equal(searchCheckedFormulas(local,'alpha beta').length,0);assert.equal(searchCheckedFormulas(local,'alpha')[0].source_leads.length,1);
});
test('A-number search binds owners and never promotes a lexical mention to association',()=>{
 assert.deepEqual(searchCheckedFormulas(groups,'A45').map(r=>r.id),['A000045']);
 const mentioned={...structuredClone(rows[0]),oeis_id:'A012345',record_id:'SFA-08:source:A012345:1:0000000000000000'};mentioned.parsed.math_source+=' A000045';
 assert.equal(searchCheckedFormulas(checkedFormulaLibrary({schema:1,records:[mentioned]}),'A45').length,0);
});
test('evidence filters preserve their separate counting units and identity grade',()=>{
 const all=searchUnifiedFormulas(maintained,groups,'A2266');assert.equal(all.counts.maintained_records,1);assert.equal(all.counts.source_sequences,1);
 assert.equal(searchUnifiedFormulas(maintained,groups,'','maintained').records.length,1);
 assert.equal(searchUnifiedFormulas(maintained,groups,'','checked').counts.source_declarations,839);
 assert.equal(searchUnifiedFormulas(maintained,groups,'','certified').counts.source_declarations,666);
 assert.ok(searchCheckedFormulas(groups,'','certified').every(g=>g.source_leads.every(r=>r.source_identity==='CONDITIONAL'&&r.model_certificate.status==='EXACT_FOR_PARSED_EXPRESSION')));
});
test('unsupported filters, oversized queries and untyped source entries are rejected',()=>{
 assert.throws(()=>evidenceFilter('proved OEIS'));assert.throws(()=>searchUnifiedFormulas([],groups,'x'.repeat(201)));assert.throws(()=>checkedFormulaLibrary({schema:0,records:[]}));
 for(const change of [r=>r.verification='unchecked',r=>r.source_identity='EXACT',r=>r.oeis_id='A999999',r=>{r.model={first_index:r.parsed.domain.first_index};r.model_certificate=null;}]){
  const row=structuredClone(rows[0]);change(row);assert.throws(()=>checkedFormulaLibrary({schema:1,records:[row]}));
 }
 assert.throws(()=>checkedFormulaLibrary({schema:1,records:[rows[0],rows[0]]}));
});
test('saved query and evidence filter roundtrip; legacy defaults remain all',()=>{
 assert.equal(workspaceState().formulaEvidence,'all');
 for(const formulaEvidence of ['all','maintained','checked','certified']){const s=workspaceState({formulaEvidence,formulaQuery:'floor(n/5)'});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/',s)),s);}
 assert.throws(()=>workspaceState({formulaEvidence:'invented'}));
});
test('source links enter the same reader without claiming an archived rational model',()=>{
 const s=readWorkspaceLink('https://example.test/sequence-library.html?source-formula=A000245#sequence-formulas');
 assert.equal(s.selected.collection,'archive');assert.equal(s.selected.id,'A000245');assert.equal(s.formulaQuery,'A000245');assert.equal(s.formulaEvidence,'checked');assert.equal(s.panel,'formulas');
 assert.throws(()=>readWorkspaceLink('https://example.test/?source-formula=javascript:alert(1)'));
});
