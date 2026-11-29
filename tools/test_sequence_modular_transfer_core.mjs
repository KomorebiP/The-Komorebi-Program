import test from 'node:test';
import assert from 'node:assert/strict';
import {inspectModularPair,verifyModularCertificate,verifyModularObstruction,SUPPORTED_MODULI,LIMITS} from '../website/assets/sequence-modular-transfer-core.mjs';
const model=(p,q=['1'],offset=0,id='UWS-01:test-model')=>({id,offset,p:p.map(String),q:q.map(String)});
const mutate=(c,fn)=>{const r=structuredClone(c);fn(r);return r;};
function convolution(a,b){const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c;}
function series(p,q,m,length){const a=[];for(let n=0;n<length;n++){let v=p[n]??0;for(let j=1;j<=n&&j<q.length;j++)v-=q[j]*a[n-j];a.push(((v%m)+m)%m);}return a;}

test('the sixteen archived scopes and unit-denominator eligibility remain explicit',()=>{
 assert.deepEqual(SUPPORTED_MODULI,[2,3,4,5,6,7,8,9,12,16,25,27,30,72,432,900]);
 for(const m of [1,10,'900.0',900.5,NaN]){const r=inspectModularPair(model([1]),model([1]),m);assert.equal(r.status,'excluded');assert.equal(r.allowed,null);}
 for(const [a,b] of [[model([1],[2]),model([1])],[model([1]),model([1],[2])]]){const r=inspectModularPair(a,b,900);assert.equal(r.status,'excluded');assert.equal(r.allowed,null);}
 assert.equal(inspectModularPair(model([1],[2]),model([1]),9).status,'certified');
});

test('positive rational construction preserves offsets and freezes the exact certificate',()=>{
 const a=model([0,2,1],[1,-2],-3,'source'),b=model([0,0,2,1],[1,3],11,'target'),r=inspectModularPair(a,b,8);
 assert.equal(r.status,'certified');assert.equal(r.allowed,true);assert.ok(verifyModularCertificate(r.certificate));
 assert.equal(r.certificate.source.offset,-3);assert.equal(r.certificate.target.offset,11);assert.equal(r.certificate.source_identity,'CONDITIONAL');assert.match(r.certificate.id,/^UWS-01:/);
 a.p[1]='99';assert.equal(r.certificate.source.p[1],'2');assert.ok(Object.isFrozen(r.certificate.source.p));
 assert.equal(verifyModularCertificate(mutate(r.certificate,c=>c.numerator[0]=String(BigInt(c.numerator[0])+1n))),false);
 assert.equal(verifyModularCertificate(mutate(r.certificate,c=>c.denominator[0]='0')),false);
 assert.equal(verifyModularCertificate(mutate(r.certificate,c=>c.unit_denominator_guard.multiplier='2')),false);
 assert.equal(verifyModularCertificate(mutate(r.certificate,c=>c.source_identity='EXACT')),false);
});

test('zero, content, and distinguished-factor obstructions have checkable certificates',()=>{
 for(const [a,b,reason] of [[model([0]),model([1]),'zero_source'],[model([2]),model([1]),'content'],[model([2,1]),model([0,1]),'distinguished_remainder']]){
  const r=inspectModularPair(a,b,4);assert.equal(r.status,'negative');assert.equal(r.allowed,false);assert.equal(r.reason,reason);assert.ok(verifyModularObstruction(r.obstruction));
  assert.equal(verifyModularObstruction(mutate(r.obstruction,c=>c.target.p=['0'])),false);
 }
 for(const m of SUPPORTED_MODULI)for(const a of [model([0]),model([2,3])]){const r=inspectModularPair(a,model([0]),m);assert.equal(r.status,'certified');assert.ok(verifyModularCertificate(r.certificate));}
 const r=inspectModularPair(model([2,1]),model([0,1]),4);
 assert.equal(verifyModularObstruction(mutate(r.obstruction,c=>c.local.remainder=['0'])),false);
 assert.equal(verifyModularObstruction(mutate(r.obstruction,c=>c.local.W=['0','1'])),false);
 // A nonzero integer coefficient can be zero in the coefficient ring. It cannot
 // certify a negative answer: x divides x, despite a purported remainder 4 mod4.
 const forged=mutate(r.obstruction,c=>{c.source.p=['0','1'];c.local.W=['0','1'];c.local.U=['1'];c.local.quotient=['1'];c.local.remainder=['4'];});
 assert.equal(verifyModularObstruction(forged),false);
});

test('modular nilpotent modes require lifting beyond the field valuation',()=>{
 assert.equal(inspectModularPair(model([2,1]),model([0,1]),2).status,'certified');
 assert.equal(inspectModularPair(model([2,1]),model([0,1]),4).status,'negative');
 // 1/(1-2x) has a modular transient; the fixed-GF identity still holds at every index.
 const r=inspectModularPair(model([1],[1,-2]),model([1]),8);assert.equal(r.status,'certified');
 const c=r.certificate,n=c.numerator.map(Number),d=c.denominator.map(Number),a=series([1],[1,-2],8,16),h=series(n,d,8,16);
 assert.deepEqual(convolution(a,h).slice(0,16).map(x=>((x%8)+8)%8),[1,...Array(15).fill(0)]);
});

test('CRT900 has positive witnesses outside rational causal reachability and factor obstructions',()=>{
 const r=inspectModularPair(model([0,1]),model([900]),900);assert.equal(r.status,'certified');assert.ok(verifyModularCertificate(r.certificate));
 const no=inspectModularPair(model([2]),model([1]),900);assert.equal(no.status,'negative');assert.equal(no.obstruction.local.prime,2);assert.ok(verifyModularObstruction(no.obstruction));
 let seed=74813;const random=n=>{seed=(1664525*seed+1013904223)>>>0;return seed%n;};
 for(const m of SUPPORTED_MODULI)for(let i=0;i<12;i++){
  const p=[1,random(m),random(m)],q=[1,random(m)],n=[1,random(m),random(m)],d=[1,random(m)],b=convolution(p,n),s=convolution(q,d),r=inspectModularPair(model(p,q),model(b,s),m);
  assert.equal(r.status,'certified',JSON.stringify({m,p,q,b,s,r}));assert.ok(verifyModularCertificate(r.certificate));
 }
});

test('raw truncated convolution independently decides every degree<=2 pair over Z/4',()=>{
 const polys=Array.from({length:64},(_,i)=>[i%4,Math.floor(i/4)%4,Math.floor(i/16)%4]);
 const filters=Array.from({length:256},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/4**j)%4));
 // For degree<=2 distinguished W, x^(degree(W)*precision)=0; four terms suffice.
 for(const a of polys){
  const image=new Set(filters.map(h=>Array.from({length:4},(_,n)=>a.reduce((s,v,j)=>s+(j<=n?v*h[n-j]:0),0)%4).join(',')));
  for(const b of polys){const r=inspectModularPair(model(a),model(b),4);assert.equal(r.allowed,image.has([...b,0].join(',')),JSON.stringify({a,b,r}));if(r.allowed)assert.ok(verifyModularCertificate(r.certificate));else assert.ok(verifyModularObstruction(r.obstruction));}
 }
});

test('raw odd-prime convolution decides every degree<=1 pair over Z/9',()=>{
 const polys=Array.from({length:81},(_,i)=>[i%9,Math.floor(i/9)]);
 // Here degree(W)<=1 and reduced precision<=2, so x^2 vanishes in its quotient.
 for(const a of polys){
  const image=new Set(polys.map(h=>[a[0]*h[0]%9,(a[0]*h[1]+a[1]*h[0])%9].join(',')));
  for(const b of polys){const r=inspectModularPair(model(a),model(b),9);assert.equal(r.allowed,image.has(b.join(',')),JSON.stringify({a,b,r}));if(r.allowed)assert.ok(verifyModularCertificate(r.certificate));else assert.ok(verifyModularObstruction(r.obstruction));}
 }
});

test('degree, digit, malformed-data and operation limits never become negative answers',()=>{
 for(const a of [model(Array(LIMITS.degree+2).fill(1)),model(['1'.repeat(LIMITS.inputDigits+1)]),model(['1.5']),model([1],[])]){
  const r=inspectModularPair(a,model([1]),900);assert.equal(r.status,'unavailable');assert.equal(r.allowed,null);
 }
 const a=model(['9'.repeat(LIMITS.inputDigits)]),r=inspectModularPair(a,a,900);assert.equal(r.status,'certified');assert.ok(verifyModularCertificate(r.certificate));
 const large=model(Array(257).fill(1),Array(257).fill(1)),capped=inspectModularPair(large,large,900);
 assert.equal(capped.status,'unavailable');assert.equal(capped.allowed,null);assert.match(capped.reason,/resource limit/);
 assert.equal(verifyModularCertificate({...r.certificate,numerator:['1'.repeat(LIMITS.inputDigits+1)]}),false);
});
