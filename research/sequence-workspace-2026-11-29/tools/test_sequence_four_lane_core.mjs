import test from 'node:test';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {existsSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {inspectFourLanePair,verifyFourLaneCertificate,LIMITS} from '../website/assets/sequence-four-lane-core.mjs';
const model=(p,q=['1'],id='UWS-01:test',offset=0)=>({id,offset,p:p.map(String),q:q.map(String),valuation:p.findIndex(x=>BigInt(x)!==0n)<0?null:p.findIndex(x=>BigInt(x)!==0n)});
const mul=(p,q)=>{const a=Array(p.length+q.length-1).fill(0n);p.forEach((x,i)=>q.forEach((y,j)=>a[i+j]+=BigInt(x)*BigInt(y)));return a.map(String);};
const power=(p,n)=>{let a=['1'];while(n--)a=mul(a,p);return a;};
function inspect(a,b,mode='full'){
 const r=inspectFourLanePair(a,b,mode);assert.ok(['certified','excluded'].includes(r.status),JSON.stringify(r));
 assert.equal(verifyFourLaneCertificate(r.certificate,a,b),true);assert.equal(r.allowed,r.certificate.predicates.union);return r;
}
test('double dyadic map merges opposite roots with maximum multiplicity',()=>{
 const q=mul(power(['1','-1'],2),power(['1','1'],3)),r=inspect(model(['0','1'],q),model(['1'],power(['1','-1'],6)));
 assert.equal(r.allowed,true);assert.equal(r.certificate.predicates.causalFull,false);
 assert.deepEqual(r.certificate.packets.source.denominator,power(['1','-1'],3));
 assert.deepEqual(r.certificate.packets.target.denominator,power(['1','-1'],6));
 assert.deepEqual(r.certificate.radical.polynomial,['1','-1']);
 assert.equal(r.certificate.predicates.polynomial,true);
 assert.deepEqual(inspect(model(['0','1'],['1','0','0','0','-1']),model(['1'],['1','-1'])).certificate.packets.source.denominator,['1','-1']);
});
test('a missing fourth-power pole is an exact exclusion outside the causal branch',()=>{
 const r=inspect(model(['0','1'],['1','-1']),model(['1'],['1','-2']));
 assert.equal(r.status,'excluded');assert.equal(r.certificate.predicates.spectral,false);
 assert.deepEqual(r.certificate.packets.source.denominator,['1','-1']);
 assert.deepEqual(r.certificate.packets.target.denominator,['1','-16']);
 assert.ok(r.certificate.division.remainder.some(x=>x!=='0'));
});
test('finite support and zero endpoints distinguish full membership from tail membership',()=>{
 const z=model(['0']),f=model(['1','0','0','0','1']),a=model(['0','0','0','1']);
 for(const target of [f,a]){assert.equal(inspect(z,target).allowed,false);assert.equal(inspect(z,target,'tail').allowed,true);}
 for(const mode of ['full','tail'])for(const source of [z,f,a,model(['0','1'],['1','-2'])])assert.equal(inspect(source,z,mode).allowed,true);
 assert.equal(inspect(a,f).allowed,false);assert.equal(inspect(a,f,'tail').allowed,true);
 assert.equal(inspect(model(['0','0','0','0','1']),model(['1'])).allowed,true);
 assert.equal(inspect(z,z).allowed,true);
});
test('transient comparison uses the reduced GF and ceiling by four',()=>{
 const a=model(['0','1'],['1','-1','-1']),b=model(['1','0','0','0','0','1'],['1','-1','-1']);
 const full=inspect(a,b),tail=inspect(a,b,'tail');assert.equal(full.allowed,false);assert.equal(tail.allowed,true);
 assert.equal(full.certificate.predicates.spectral,true);assert.equal(full.certificate.predicates.transient,false);
 assert.equal(full.certificate.packets.source.transient,0);assert.equal(full.certificate.packets.target.transient,1);
 const c=inspect(model(['0','1','-1'],['1','-1']),model(['1']));
 assert.deepEqual(c.certificate.canonical.source,{p:['0','1'],q:['1'],valuation:1,transient:2});
});
test('the union can be certified by causal full membership with failing packet membership',()=>{
 const r=inspect(model(['1'],['1','-1']),model(['0','1'],['1','-2']));
 assert.equal(r.allowed,true);assert.equal(r.certificate.predicates.causalFull,true);assert.equal(r.certificate.predicates.polynomial,false);
 assert.equal(r.certificate.type,'membership');assert.equal('numerator' in r.certificate,false);assert.match(r.certificate.evidence,/no explicit operator construction/);
});
test('integer P/Q normalization is exact and raw source binding preserves offsets',()=>{
 const a=model(['0','-12','12'],['-8','8'],'UWS-01:negative',-17),b=model(['3'],['2'],'UWS-01:positive',91),r=inspect(a,b);
 assert.deepEqual(r.certificate.canonical.source.p,['0','3']);assert.deepEqual(r.certificate.canonical.source.q,['2']);
 assert.equal(r.certificate.source.offset,-17);assert.equal(r.certificate.target.offset,91);assert.equal(r.certificate.source_identity,'CONDITIONAL');
 const other=structuredClone(a);other.offset++;
 assert.equal(verifyFourLaneCertificate(r.certificate,other,b),false);
 const common=model(['0','6','-6','0'],['4','-4','0']);assert.equal(inspect(common,b).allowed,true);
 const huge=model(['0','9007199254740993123456789'],['2','-2']);assert.equal(inspect(huge,b).allowed,true);
});
test('rejected certificate mutations cover identities, gcd, conclusions and source binding',()=>{
 const a=model(['0','1'],mul(power(['1','-1'],2),power(['1','1'],3))),b=model(['1'],power(['1','-1'],5)),good=inspect(a,b).certificate;
 const changes=[
  c=>c.schema='other',c=>c.id='unscoped',c=>c.domain='Z',c=>c.grammar+=' unrestricted',c=>c.source_identity='EXACT',
  c=>c.source.p[1]='2',c=>c.source.offset++,c=>c.canonical.source.q[0]='2',c=>c.canonical.source.transient++,
  c=>c.packets.source.steps[0].gcd[0]='2',c=>c.packets.source.steps[1].output[0]='2',c=>c.packets.source.steps[0].even[0]='2',
  c=>c.packets.source.steps[0].odd[0]='17',c=>c.packets.source.steps[0].content='0',c=>c.packets.source.transient++,
  c=>c.radical.gcd[0]='2',c=>c.radical.polynomial[0]='2',c=>c.division.scale='0',c=>c.division.quotient[0]='17',
  c=>c.division.remainder=['1'],c=>c.predicates.spectral=false,c=>c.predicates.union=false,c=>c.type='obstruction'
 ];
 for(const change of changes){const c=structuredClone(good);change(c);assert.equal(verifyFourLaneCertificate(c,a,b),false);}
 const obstruction=inspect(model(['0','1'],['1','-1']),model(['1'],['1','-2'])).certificate;
 obstruction.division.remainder=['0'];assert.equal(verifyFourLaneCertificate(obstruction),false);
 const tail=inspect(model(['0']),model(['1']),'tail').certificate;tail.mode='full';assert.equal(verifyFourLaneCertificate(tail),false);
});
test('invalid input and resource unavailability are never exact negative decisions',()=>{
 const a=model(['1']);
 for(const bad of [model(Array(LIMITS.degree+2).fill('1')),model(['1'.repeat(LIMITS.inputDigits+1)])]){
  const r=inspectFourLanePair(bad,a);assert.equal(r.status,'unavailable');assert.equal(r.allowed,null);assert.equal('certificate' in r,false);
 }
 for(const bad of [{...a,valuation:1},model(['1'],['0','1']),{...a,offset:1.5},{...a,p:['1/2']},{...a,p:[]},{...a,id:''}]){
  const r=inspectFourLanePair(bad,a);assert.equal(r.status,'invalid');assert.equal(r.allowed,null);
 }
 assert.equal(inspectFourLanePair(a,a,'all').status,'invalid');assert.equal(verifyFourLaneCertificate({}),false);
 const r=inspect(model(['9'.repeat(LIMITS.inputDigits)]),a);assert.equal(r.allowed,true);
 const c=structuredClone(r.certificate);c.division.scale='1'.repeat(3000);assert.equal(verifyFourLaneCertificate(c),false);
 let seed=917;
 const coefficient=()=>{let s='1';for(let j=1;j<LIMITS.inputDigits;j++){seed=(1664525*seed+1013904223)>>>0;s+=String(seed%10);}return s;};
 const hard=()=>model(Array.from({length:25},coefficient),Array.from({length:25},coefficient));
 const capped=inspectFourLanePair(hard(),hard());assert.equal(capped.status,'unavailable');assert.equal(capped.allowed,null);assert.match(capped.reason,/bit resource limit/);
});

// Independent exact reference: SymPy Q[x] lcm(Q(x),Q(-x)), even extraction,
// repeated twice. This differs from the browser E/O gcd discovery algorithm.
const python=process.env.PYTHON||'python';
const archive=['../research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz','../inputs/rational-models.jsonl.gz'].map(p=>fileURLToPath(new URL(p,import.meta.url))).find(p=>existsSync(p));
test('bounded archived pairs agree with independent SymPy lcm and exact rational reference',t=>{
 assert.ok(archive,'The pinned archived model input is required.');
 const script=String.raw`
import gzip,json,sys
import sympy as sp
assert sp.__version__=='1.14.0', sp.__version__
x=sp.Symbol('x')
def poly(a): return sp.Poly(sum(sp.Rational(v)*x**i for i,v in enumerate(a)),x,domain=sp.QQ)
def mapped(q):
    z=sp.lcm(q,sp.Poly(q.as_expr().subs(x,-x),x,domain=sp.QQ))
    assert all(z.nth(i)==0 for i in range(1,z.degree()+1,2))
    return sp.Poly(sum(z.nth(i)*x**(i//2) for i in range(0,z.degree()+1,2)),x,domain=sp.QQ).monic()
def packet(r):
    p,q=poly(r['p']),poly(r['q']);g=sp.gcd(p,q);p=p.exquo(g);q=q.exquo(g)
    h=0 if p.is_zero else max(0,p.degree()-q.degree()+1)
    return mapped(mapped(q)),(h+3)//4
rows=[]
with gzip.open(sys.argv[1],'rt') as f:
    for i,line in enumerate(f):
        r=json.loads(line)
        if (i<24 or i%683==0) and len(r['p'])<=17 and len(r['q'])<=13:
            p=[str(v) for v in r['p']];q=[str(v) for v in r['q']]
            v=next((j for j,a in enumerate(p) if sp.Rational(a)!=0),None)
            rows.append(dict(id='A'+str(r['id']).zfill(6),offset=r['offset'],p=p,q=q,valuation=v))
rows=rows[:48]
assert len(rows)>=24,len(rows)
packets=[packet(r) for r in rows];checks=[]
for i,s in enumerate(rows):
    for j,t in enumerate(rows):
        sq,sh=packets[i];tq,th=packets[j]
        causal=t['valuation'] is None or (s['valuation'] is not None and t['valuation']>=s['valuation'])
        spectral=sq.rem(tq.sqf_part()).is_zero
        checks.append([i,j,bool(causal or (spectral and sh>=th)),bool(causal or spectral),bool(spectral)])
print(json.dumps(dict(version=sp.__version__,rows=rows,checks=checks)))
`;
 const proc=spawnSync(python,['-B','-c',script,archive],{encoding:'utf8',timeout:60000,maxBuffer:4*1024*1024,windowsHide:true});
 assert.notEqual(proc.error?.code,'ENOENT','Python with the declared SymPy reference is required.');
 assert.equal(proc.status,0,proc.stderr||String(proc.error));
 const ref=JSON.parse(proc.stdout);let checked=0,positive=0,negative=0;
 for(const [i,j,full,tail,spectral] of ref.checks)for(const [mode,want] of [['full',full],['tail',tail]]){
  const r=inspect(ref.rows[i],ref.rows[j],mode);assert.equal(r.allowed,want,`${i}->${j}, ${mode}`);assert.equal(r.certificate.predicates.spectral,spectral);
  checked++;if(want)positive++;else negative++;
 }
 assert.ok(positive>0);assert.ok(negative>0);t.diagnostic(`SymPy ${ref.version}: ${ref.rows.length} archived models; ${checked} full/tail pair decisions and certificate checks; ${positive} positive, ${negative} excluded.`);
});
