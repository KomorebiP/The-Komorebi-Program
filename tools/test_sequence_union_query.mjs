import test from 'node:test';import assert from 'node:assert/strict';import fs from 'node:fs';import {spawnSync} from 'node:child_process';import {fileURLToPath} from 'node:url';import {tmpdir} from 'node:os';import path from 'node:path';
import {prepareUnionIndex,classifyUnionPair,unionTargets,UNION_SCOPES} from '../website/assets/sequence-union-query-core.mjs';
import {inspectUnionPair,verifyUnionCertificate} from '../website/assets/sequence-union-certificate.mjs';
import {workspaceState,workspaceLink,readWorkspaceLink} from '../website/assets/sequence-access-core.mjs';
const folder=new URL('../research/sequence-workspace-2026-11-29/data/',import.meta.url),lane=JSON.parse(fs.readFileSync(new URL('lane-index.json',folder))),mod=JSON.parse(fs.readFileSync(new URL('modular-membership-index.json',folder)));
const index=prepareUnionIndex(lane,mod),zero={id:'A000004',offset:0,p:['0'],q:['1'],valuation:null},delta={id:'A000007',offset:0,p:['1'],q:['1'],valuation:0};
test('modular-only admissions and tail alternatives retain their distinct domains',()=>{
  const a=classifyUnionPair(index,4,431,'typed-full');assert.equal(a.allowed,true);assert.equal(a.rational.full,false);assert.equal(a.rational.tail,false);assert.ok(a.admitting_moduli.includes(2));
  assert.equal(classifyUnionPair(index,4,7,'typed-full').allowed,false);assert.equal(classifyUnionPair(index,4,7,'typed-tail').allowed,true);assert.equal(classifyUnionPair(index,4,7,'modular-any').allowed,false);
});
test('per-modulus presentation guards remain explicit and are not generalized',()=>{
  const r=classifyUnionPair(index,114969,4,'modular-any');assert.equal(r.moduli.find(x=>x.modulus===2).eligible,false);assert.ok(r.moduli.some(x=>x.eligible));
  assert.equal(classifyUnionPair(index,45,45,'typed-full').self_pair,true);assert.equal(unionTargets(index,45,'typed-full').includes(45),false);
  assert.throws(()=>classifyUnionPair(index,999999,45,'typed-full'));assert.throws(()=>classifyUnionPair(index,45,45,'integer-universal'));
});
test('wrong cohort and factorization metadata are rejected before queries',()=>{
  assert.throws(()=>prepareUnionIndex({...lane,source_models_sha256:'0'.repeat(64)},mod));
  const changed=structuredClone(mod);changed.moduli['900'].factors=[2,3,5];assert.throws(()=>prepareUnionIndex(lane,changed));
});
test('new scopes roundtrip in fragments and legacy scopes remain readable',()=>{
  for(const grammar of UNION_SCOPES){const state=workspaceState({panel:'connections',grammar,targetFilter:'A000431'});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/library',state)),state);}
  assert.throws(()=>workspaceState({targetFilter:'x'.repeat(201)}));
  assert.equal(readWorkspaceLink('https://example.test/library?source=A000004&target=A000431&union=typed-full#transfer-census').grammar,'typed-full');assert.equal(workspaceState({grammar:'modular'}).grammar,'modular');
});
test('complete union exclusions and tail witnesses are checked by arithmetic components',()=>{
  for(const scope of UNION_SCOPES){const r=inspectUnionPair(zero,delta,scope);assert.equal(r.allowed,scope==='typed-tail');assert.equal(verifyUnionCertificate(r.certificate),true);}
  const certificate=inspectUnionPair(zero,delta,'modular-any').certificate;const missing=structuredClone(certificate);missing.exclusions.pop();assert.equal(verifyUnionCertificate(missing),false);
  const scopeSwap=structuredClone(inspectUnionPair(zero,delta,'typed-tail').certificate);scopeSwap.scope='typed-full';assert.equal(verifyUnionCertificate(scopeSwap),false);
});
test('a modular branch proves existential membership without claiming integer equality',()=>{
  const even={...delta,p:['2']},r=inspectUnionPair(zero,even,'typed-full');assert.equal(r.allowed,true);assert.equal(r.certificate.witness.kind,'modular');assert.equal(r.certificate.witness.modulus,2);assert.equal(verifyUnionCertificate(r.certificate),true);
  const forged=structuredClone(r.certificate);forged.witness.modulus=3;assert.equal(verifyUnionCertificate(forged),false);
  const changed=structuredClone(r.certificate);changed.target.p=['1'];assert.equal(verifyUnionCertificate(changed),false);
  assert.match(r.certificate.model_binding,/not authenticated/);
});
test('denominator exclusions are checked exactly; resource caps never prove absence',()=>{
  const guarded={...delta,q:['210']},r=inspectUnionPair(guarded,guarded,'modular-any');assert.equal(r.allowed,false);assert.equal(verifyUnionCertificate(r.certificate),true);assert.ok(r.certificate.exclusions.every(x=>x.kind==='ineligible'));
  const tooLarge={...zero,p:Array(258).fill('0')};assert.equal(inspectUnionPair(tooLarge,delta,'typed-full').allowed,null);
});
test('offline checking distinguishes raw algebra from an authenticated fixed-catalogue binding',()=>{
  const dir=fs.mkdtempSync(path.join(tmpdir(),'suq-check-'));try{
    const file=path.join(dir,'certificate.json'),checker=fileURLToPath(new URL('./check_sequence_union_certificate.mjs',import.meta.url)),models=fileURLToPath(new URL('../research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz',import.meta.url));
    fs.writeFileSync(file,JSON.stringify(inspectUnionPair(zero,delta,'typed-full').certificate));
    const bound=spawnSync(process.execPath,[checker,file,'--models',models],{encoding:'utf8'});assert.equal(bound.status,0,bound.stderr);assert.equal(JSON.parse(bound.stdout).archived_bindings,true);
    const supplied=inspectUnionPair({...zero,id:'A900001'},{...delta,id:'A900002'},'typed-full').certificate;fs.writeFileSync(file,JSON.stringify(supplied));
    const raw=spawnSync(process.execPath,[checker,file],{encoding:'utf8'});assert.equal(raw.status,0,raw.stderr);assert.equal(JSON.parse(raw.stdout).archived_bindings,false);
    const rejected=spawnSync(process.execPath,[checker,file,'--models',models],{encoding:'utf8'});assert.notEqual(rejected.status,0);assert.match(rejected.stderr,/outside the pinned catalogue/);
  }finally{assert.ok(path.resolve(dir).startsWith(path.resolve(tmpdir())+path.sep+'suq-check-'));fs.rmSync(dir,{recursive:true});}
});

test('pinned raw model binding preserves large integer coefficient tokens and rejects rounded substitutes',()=>{
 const f=JSON.parse(fs.readFileSync(new URL('../verification/sequence-library/union-query-bigint-fixture.json',import.meta.url))),dir=fs.mkdtempSync(path.join(tmpdir(),'suq-check-'));
 try{const file=path.join(dir,'certificate.json'),checker=fileURLToPath(new URL('./check_sequence_union_certificate.mjs',import.meta.url)),models=fileURLToPath(new URL('../research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz',import.meta.url));
 fs.writeFileSync(file,JSON.stringify(inspectUnionPair(f.model,zero,'modular-any').certificate));let r=spawnSync(process.execPath,[checker,file,'--models',models],{encoding:'utf8'});assert.equal(r.status,0,r.stderr);
 const rounded={...f.model,p:f.model.p.map(c=>BigInt(Number(c)).toString()),q:f.model.q.map(c=>BigInt(Number(c)).toString())};assert.notDeepEqual(rounded.p,f.model.p);
 fs.writeFileSync(file,JSON.stringify(inspectUnionPair(rounded,zero,'modular-any').certificate));r=spawnSync(process.execPath,[checker,file],{encoding:'utf8'});assert.equal(r.status,0,r.stderr);r=spawnSync(process.execPath,[checker,file,'--models',models],{encoding:'utf8'});assert.notEqual(r.status,0);
 }finally{assert.ok(path.resolve(dir).startsWith(path.resolve(tmpdir())+path.sep+'suq-check-'));fs.rmSync(dir,{recursive:true});}
});

test('separate sequence and archive queries survive links, while legacy archive URLs remain readable',()=>{
 const state=workspaceState({panel:'formulas',searchMode:'archive',query:'A000001',sequenceQuery:'Fibonacci',archiveQuery:'A000001',sequenceSearchMode:'advanced'});assert.deepEqual(readWorkspaceLink(workspaceLink('https://example.test/library',state)),state);assert.equal(readWorkspaceLink('https://example.test/library?archive=A45').archiveQuery,'A45');assert.equal(workspaceState({panel:'find',searchMode:'archive',query:'A45'}).panel,'formulas');assert.throws(()=>workspaceState({archiveQuery:'x'.repeat(201)}));assert.throws(()=>workspaceState({sequenceSearchMode:'unknown'}));
});
