import test from 'node:test';
import assert from 'node:assert/strict';
import {inspectPair,verifyCertificate,polynomial,LIMITS} from '../website/assets/sequence-rational-core.mjs';
const m=(p,q=['1'],offset=0)=>({id:'SINS-01-test',offset,p,q,valuation:p.findIndex(x=>x!=='0')<0?null:p.findIndex(x=>x!=='0')});
test('hand-computable powers-of-two to Fibonacci witness and reverse obstruction',()=>{
 const a=m(['1'],['1','-2']),b=m(['0','1'],['1','-1','-1']),r=inspectPair(a,b);
 assert.equal(r.status,'certified');assert.deepEqual(r.certificate.numerator,['0','1','-2']);assert.deepEqual(r.certificate.denominator,['1','-1','-1']);
 assert.equal(inspectPair(b,a).allowed,false);
 const c=structuredClone(r.certificate);c.numerator[0]='1';assert.equal(verifyCertificate(c),false);
 c.numerator=r.certificate.numerator;c.denominator[0]='0';assert.equal(verifyCertificate(c),false);
});
test('common powers of x cancel without identifying archived offsets',()=>{
 const r=inspectPair(m(['0','0','3'],['2','1'],-3),m(['0','0','0','5'],['7','-2'],11));
 assert.equal(r.status,'certified');assert.notEqual(r.certificate.denominator[0],'0');assert.equal(r.certificate.source.offset,-3);assert.equal(r.certificate.target.offset,11);
});
test('zero source and target cases, rational nonunit constant, arbitrary precision',()=>{
 const z=m(['0']),a=m(['9007199254740993123456789'],['2']);
 assert.equal(inspectPair(z,a).allowed,false);for(const [s,t] of [[a,z],[z,z],[a,a]])assert.equal(inspectPair(s,t).status,'certified');
 assert.equal(inspectPair(a,a).certificate.numerator[0],'18014398509481986246913578');
 assert.match(polynomial(a.p),/9007199254740993123456789/);
});
test('resource bounds and stale model index never produce a false certified witness',()=>{
 const huge=m(Array(LIMITS.degree+2).fill('1'));const r=inspectPair(huge,huge);assert.equal(r.allowed,true);assert.equal(r.status,'unavailable');
 const a=m(['1']);a.valuation=1;assert.equal(inspectPair(a,a).status,'unavailable');
 const wrong=m(['1'],['0','1']);assert.equal(inspectPair(wrong,wrong).status,'unavailable');
 const digits=m(['1'.repeat(129)]);assert.equal(inspectPair(digits,digits).status,'unavailable');
 const boundary=m(['1'.repeat(128)]);assert.equal(inspectPair(boundary,boundary).status,'certified');
});
