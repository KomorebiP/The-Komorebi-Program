import test from 'node:test';import assert from 'node:assert/strict';
import {simplifyRational,verifyReduction} from '../website/assets/sequence-rational-reduction.mjs';
import {modelReading} from '../website/assets/sequence-record-reading.mjs';
test('cancelled factors retain exact original arrays and offset; a separate checker rejects mutations',()=>{
 const original=Object.freeze({id:'SFA-12:test',offset:-2,p:Object.freeze(['0','2','2']),q:Object.freeze(['2','0','-2'])}),r=simplifyRational(original);assert.equal(r.status,'certified');assert.deepEqual(r.model.p,['0','1']);assert.deepEqual(r.model.q,['1','-1']);assert.deepEqual(r.certificate.factor,['2','2']);assert.ok(verifyReduction(r.certificate,original));
 for(const mutate of [c=>c.offset++,c=>c.id='other',c=>c.original.q[0]='1',c=>c.simplified.p[1]='2',c=>c.factor[0]='3',c=>c.simplified.q[0]='0']){const bad=structuredClone(r.certificate);mutate(bad);assert.equal(verifyReduction(bad,original),false);}
});
test('zero functions, signed content, nonunit constants and polynomial transients are exact',()=>{
 for(const [p,q,u,v] of [[['0'],['-2','2'],['0'],['1']],[['2','2'],['-4','-4'],['-1'],['2']],[['1','-1','1','-1'],['1','-1'],['1','0','1'],['1']]]){const r=simplifyRational({id:'SFA-12:test',offset:5,p,q});assert.equal(r.status,'certified');assert.deepEqual(r.model.p,u);assert.deepEqual(r.model.q,v);}
 const view=modelReading({id:'SFA-12:transient',offset:7,p:['1','-1','1','-1'],q:['1','-1']});assert.equal(view.homogeneous_start,3);assert.equal(view.formulas[2].expression,'b(k) = 0, k >= 3');assert.equal(view.offset,7);
});
test('oversized or irregular models retain their original presentation without a false certificate',()=>{
 for(const model of [{id:'large',offset:0,p:Array(66).fill('1'),q:['1']},{id:'singular',offset:0,p:['1'],q:['0','1']},{id:'huge',offset:0,p:['1'.repeat(129)],q:['1']}]){const r=simplifyRational(model);assert.equal(r.status,'unavailable');assert.equal(r.model,model);assert.equal(r.certificate,undefined);}
});
test('modular callers can retain the original presentation, including nonunit factors',()=>{
 const original={id:'SFA-12:nonunit',offset:0,p:['2','2'],q:['2','0','-2']};
 const view=modelReading(original,{simplify:false});assert.equal(view.reduction.changed,false);assert.match(view.formulas[0].expression,/2 \+ 2\*x/);assert.equal(view.reduction.certificate,undefined);
});
test('the supported degree boundary handles a sparse common factor exactly',()=>{
 const p=Array(65).fill('0'),q=Array(65).fill('0');p[0]=p[1]=p[63]=p[64]='1';q[0]=q[63]='1';q[1]=q[64]='-1';
 const original={id:'SFA-12:degree64',offset:-4,p,q},r=simplifyRational(original);assert.equal(r.status,'certified');assert.deepEqual(r.model.p,['1','1']);assert.deepEqual(r.model.q,['1','-1']);assert.ok(verifyReduction(r.certificate,original));
});
