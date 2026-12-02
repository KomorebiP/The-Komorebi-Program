import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';
import {formulaWindow,validateFormulaCertificate,formulaCalculatorState,formulaCSV,FORMULA_LIMITS} from '../website/assets/sequence-formula-calculator-core.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const rows=fs.readFileSync(new URL('../research/sequence-contextual-formulas-2026-12-01/data/candidates.jsonl',import.meta.url),'utf8').trim().split('\n').map(JSON.parse),models=rows.filter(r=>r.model),first=models[0];
test('all retained certified declarations pass model binding, initial identities and source-window checks',async()=>{
 assert.equal(models.length,666);assert.equal(new Set(models.map(r=>r.model_certificate.model_binding_sha256)).size,655);
 for(const row of models){const v=await validateFormulaCertificate(row);assert.equal(v.first,Number(row.parsed.domain.first_index));}
});
test('hand-worked formula values use the actual starting index instead of the archived array position',async()=>{
 assert.equal(first.oeis_id,'A000352');const r=await formulaWindow(first,4,6);assert.deepEqual(r.terms,['5','29','118','418','1383','4407']);assert.equal(r.offset,4);assert.equal(r.local_start,0);assert.equal(r.source_identity,'CONDITIONAL');
 const later=await formulaWindow(first,7,3);assert.deepEqual(later.terms,['418','1383','4407']);assert.equal(later.local_start,3);assert.equal(later.declaration_id,first.record_id);
});
test('every finite-only declaration is rejected by the calculator',async()=>{
 const deferred=rows.filter(r=>!r.model);assert.equal(deferred.length,173);for(const row of deferred)await assert.rejects(formulaWindow(row,Number(row.parsed.domain.first_index),1));
});
test('mutation controls reject altered bindings, domains, coefficients, ASTs, seeds and held-out values',async()=>{
 const changes=[r=>r.oeis_id='A000353',r=>r.model.p[0]='6',r=>r.model.q[0]='0',r=>r.model.q.push('1'),r=>r.model.q[0]='1e0',r=>r.model.first_index='5',r=>r.parsed.domain.tail_only=!r.parsed.domain.tail_only,r=>r.model.expanded_ast_sha256='0'.repeat(64),r=>r.parsed.expanded_ast=['const',1,1],r=>r.model.seeds[0]='7',r=>r.window.terms[r.window.terms.length-1]='999',r=>r.model_certificate.status='EXACT',r=>r.source_identity='EXACT',r=>r.model_certificate.record_id+='x',r=>r.model.period=33,r=>r.model.order=65];
 for(const change of changes){const row=structuredClone(first);change(row);await assert.rejects(validateFormulaCertificate(row));}
});
test('resource caps and absolute-index guards reject rather than round or shift',async()=>{
 for(const [start,count]of [[3,1],[4+FORMULA_LIMITS.localStart+1,1],[4,65],[4,0],[4.5,2],[Number.MAX_SAFE_INTEGER+1,2]])await assert.rejects(formulaWindow(first,start,count));
 const row=structuredClone(first);row.model.p[0]='1'.repeat(FORMULA_LIMITS.inputDigits+1);await assert.rejects(validateFormulaCertificate(row));
});
test('distinct declarations under one owner retain distinct selection identities',async()=>{
 const group=models.find(r=>models.some(s=>s.oeis_id===r.oeis_id&&s.record_id!==r.record_id));assert.ok(group);const peers=models.filter(r=>r.oeis_id===group.oeis_id);const reports=await Promise.all(peers.map(r=>formulaWindow(r,Number(r.model.first_index),2)));assert.equal(new Set(reports.map(r=>r.declaration_id)).size,peers.length);
});
test('CSV and JSON retain exact indices, formula provenance and conditional source grade',async()=>{
 const r=await formulaWindow(first,8,2),csv=formulaCSV(r);assert.match(csv,/declaration_id,certificate_id/);assert.match(csv,/"8","1383","CONDITIONAL"/);const back=JSON.parse(JSON.stringify(r));assert.equal(back.model_binding_sha256,first.model_certificate.model_binding_sha256);assert.equal(back.formula.domain.first_index,'4');assert.equal(back.formula.expression,first.parsed.expression_source);assert.equal(back.certificate_id,first.model_certificate.record_id);
});
test('saved calculator state is bounded and bound to the declaration and certificate',()=>{
 const config={declaration_id:first.record_id,model_binding_sha256:first.model_certificate.model_binding_sha256,start:8,count:12};assert.deepEqual(formulaCalculatorState(config),config);
 for(const c of [{...config,declaration_id:first.oeis_id},{...config,model_binding_sha256:'x'},{...config,count:65},{...config,start:1.5},{...config,formula:'untrusted'}])assert.throws(()=>formulaCalculatorState(c));
 const state=workspaceState({formulaCalculator:config});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.org/sequence-library.html',state)).formulaCalculator,config);assert.equal(workspaceState().formulaCalculator,undefined);
});
