"""Independent sparse-polynomial and rational-series checks. Author: Komorebi P."""
import argparse,collections,gzip,hashlib,json,pathlib,subprocess
from fractions import Fraction
D=pathlib.Path(__file__).resolve().parents[1]
def sparse(p):return {i:int(v) for i,v in enumerate(p) if int(v)}
def times(a,b):
    out=collections.defaultdict(int)
    for j,y in b.items():
        for i,x in a.items():out[i+j]+=x*y
    return {i:x for i,x in out.items() if x}
def series(p,q,n=12):
    out=[]
    for k in range(n):out.append((Fraction(int(p[k]) if k<len(p) else 0)-sum(Fraction(int(q[j]))*out[k-j] for j in range(1,min(k+1,len(q)))))/int(q[0]))
    return out
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',type=pathlib.Path,required=True);a=parser.parse_args();out=a.out;out.mkdir(parents=True,exist_ok=True)
    for pin in json.loads((D/'INPUT_SHA256.json').read_bytes())['files']:assert hashlib.sha256((D/pin['path']).read_bytes()).hexdigest()==pin['sha256']
    original=[json.loads(line) for line in gzip.decompress((D/'inputs/rational-models.jsonl.gz').read_bytes()).splitlines()]
    assert len(original)==len({r['id'] for r in original})==41013
    models=[]
    for r in original:
        assert r['q'][0]!=0
        m=dict(id='A%06d'%r['id'],offset=r['offset'],p=list(map(str,r['p'])),q=list(map(str,r['q'])),valuation=next((i for i,x in enumerate(r['p']) if x),None))
        assert list(map(int,m['p']))==r['p'] and list(map(int,m['q']))==r['q'];models.append(m)
    small=sorted((m for m in models if max(len(m['p']),len(m['q']))<=65),key=lambda m:m['id']);byid={m['id']:m for m in models}
    cases=[[small[i],small[(i*7919+13)%len(small)]] for i in range(1024)]
    cases+=[[byid[x],byid[y]] for x,y in [('A000079','A000045'),('A000045','A000079'),('A000004','A000045'),('A000004','A000004'),('A000045','A000004'),('A114969','A000079')]]
    big=sorted((m for m in models if max(len(m['p']),len(m['q']))>257),key=lambda m:m['id'])[:3];cases.extend([[m,m] for m in big])
    synthetic=[(['0'],['1']),(['1'],['2']),(['0','1'],['1','-1']),(['0','0','3'],['2','1']),(['9007199254740993123456789'],['7','-2']),(['1','0','0'],['1','-1','0'])]
    testmodels=[dict(id='SINS-01-synthetic-'+str(i),offset=i-3,p=p,q=q,valuation=next((i for i,x in enumerate(p) if int(x)),None)) for i,(p,q) in enumerate(synthetic)]
    cases.extend([[x,y] for x in testmodels for y in testmodels])
    (out/'cases.json').write_text(json.dumps(cases,separators=(',',':'))+'\n',encoding='utf-8')
    subprocess.run(['node',str(D/'src/produce_witnesses.mjs'),str(out/'cases.json'),str(out/'witnesses.json')],check=True,timeout=60)
    results=json.loads((out/'witnesses.json').read_bytes());counts=collections.Counter();mutations=serieschecks=0
    for (source,target),r in zip(cases,results,strict=True):
        expected=not sparse(target['p']) or bool(sparse(source['p'])) and min(sparse(target['p']))>=min(sparse(source['p']))
        assert r['allowed']==expected;counts[r['status']]+=1
        if r['status']=='certified':
            c=r['certificate'];assert all(c[key][field]==obj[field] for key,obj in [('source',source),('target',target)] for field in ('id','offset','p','q'));assert int(c['denominator'][0])!=0
            lhs=times(times(sparse(c['numerator']),sparse(source['p'])),sparse(target['q']));rhs=times(times(sparse(c['denominator']),sparse(target['p'])),sparse(source['q']));assert lhs==rhs
            hs=series(c['numerator'],c['denominator']);ss=series(source['p'],source['q']);ts=series(target['p'],target['q'])
            assert all(sum(hs[i]*ss[k-i] for i in range(k+1))==ts[k] for k in range(12));serieschecks+=12;mutations+=r['rejected_mutations']
        elif r['status']=='unavailable':assert expected and 'limit' in r['reason']
        else:assert not expected
    assert counts['unavailable']==3
    report=dict(checkpoint='SINS-01',outcome='implementation and finite assertion verified in the stated range',models_serialization_checked=len(models),ordered_test_cases=len(cases),outcomes=dict(counts),independent_series_positions=serieschecks,rejected_mutations=mutations,arithmetic='JS BigInt producer; independent Python sparse integer polynomial identity and Fraction formal-series check',source_identity='CONDITIONAL',scope='1024 deterministic archived pairs with input degree <=64; six named endpoint cases; three large-model guard cases; 36 synthetic pairs. Not all model pairs.',new_oeis_labels=0)
    (out/'audit.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report))
if __name__=='__main__':main()
