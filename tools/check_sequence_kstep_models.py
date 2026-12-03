"""Independent finite coefficient and model-binding audit. Komorebi P."""
from functools import lru_cache
from math import comb
from pathlib import Path
import argparse,hashlib,json,subprocess
from sequence_linear_research import linear_catalogue,coefficients
from sequence_recurrence_channels import channel_catalogue
from sequence_prefix_sums import prefix_catalogue
from sequence_interleaved import interleave_catalogue
ROOT=Path(__file__).resolve().parents[1]

@lru_cache(maxsize=None)
def expected(k,r,c,count):
    base=[1]
    for n in range(1,count):base.append(c*sum(base[max(0,n-k):n]))
    result=base[:]
    for _ in range(1,r):result=[sum(result[j]*base[n-j] for j in range(n+1)) for n in range(count)]
    return result

def denominator(k,r,c):
    # Count bounded positive compositions rather than reusing polynomial powers.
    return [sum(comb(r,m)*(-c)**m*(int(n==0) if m==0 else sum((-1)**h*comb(m,h)*comb(n-k*h-1,m-1) for h in range(min(m,(n-m)//k)+1)) if n>=m else 0) for m in range(r+1)) for n in range(k*r+1)]

def receipt(row):
    r=dict(row,collection='formulas',source_degrees=list(range(len(row['terms']))));payload=[r['id'],r['collection'],r['offset'],r['index_symbol'],r['terms'],r['source_degrees']];r['record_sha256']=hashlib.sha256(json.dumps(payload,separators=(',',':')).encode()).hexdigest();return r

def fixture():
    rows=[receipt(r) for r in linear_catalogue()];oracle={}
    for row in rows:
        k,r,c=row['recurrence_order'],row['power'],row['weight'];standard=row['kind']=='k-bonacci';values=([0]*(k-1)+expected(k,1,1,256))[:256] if standard else expected(k,r,c,256)
        assert values[:len(row['terms'])]==list(map(int,row['terms']));assert list(map(int,row['construction_model']['q']))==denominator(k,r,c)
        oracle[row['id']]=list(map(str,values))
    boundaries=[]
    for identifier in ['KFOR-LR-02-01-01','KFOR-LR-16-04-02','KFOR-KB-16']:
        row=next(r for r in rows if r['id']==identifier);k,r,c=row['recurrence_order'],row['power'],row['weight'];values=coefficients(k,r,c,4104)
        if row['kind']=='k-bonacci':values=([0]*(k-1)+values)[:4104]
        boundaries.append(dict(id=identifier,start=4096,expected=list(map(str,values[4096:4104]))))
    old=[receipt(r) for r in channel_catalogue()+prefix_catalogue()+interleave_catalogue()]
    return dict(records=rows,expected=oracle,boundaries=boundaries,all_models=old+rows)

def audit():
    data=fixture();seed_checks=0
    for row in data['records']:
        m=row['construction_model'];expected_values=data['expected'][row['id']];s=m['homogeneous_start'];assert m['seeds']==expected_values[:s];seed_checks+=s
        for n in range(s,256):assert int(expected_values[n])+sum(int(m['q'][j])*int(expected_values[n-j]) for j in range(1,len(m['q'])))==0
    batch=hashlib.sha256();pairs=0;admitted=0
    for i,a in enumerate(data['all_models']):
        for j,b in enumerate(data['all_models']):
            if i<36 and j<36:continue
            va=next((n for n,v in enumerate(a['construction_model']['p']) if int(v)),None);vb=next((n for n,v in enumerate(b['construction_model']['p']) if int(v)),None);allowed=vb is None or va is not None and vb>=va
            batch.update((json.dumps([a['id'],b['id'],allowed],separators=(',',':'))+'\n').encode());pairs+=1;admitted+=allowed
    run=subprocess.run(['node',str(ROOT/'tools/sequence_kstep_models_bridge.mjs')],input=json.dumps(data),capture_output=True,text=True,encoding='utf-8',timeout=240);assert run.returncode==0,run.stderr;js=json.loads(run.stdout)
    assert pairs==26260 and js['pairs']==pairs and js['prediction_sha256']==batch.hexdigest() and js['admitted']==admitted and js['values']==33280 and js['boundary_values']==24 and js['rejected_mutations']==260
    return dict(record_id='SFA-15:finite-audit',status='PASS',evidence='COMPUTATIONAL',retained_kstep_records=130,new_representations=90,indices=[0,255],python_exact_values=33280,javascript_exact_values=js['values'],stored_prefix_values=3360,full_seed_values=seed_checks,denominator_coefficients=sum(len(r['construction_model']['q']) for r in data['records']),boundary_windows=3,boundary_start=4096,boundary_values=24,ordered_pairs=pairs,pair_population='All ordered pairs among 166 retained declared models with at least one of the 130 newly bound models',browser=js,nonclaims=['Finite evidence is not the unrestricted proof','No new record or OEIS identity','No archived census or modular extension','No global canonical coverage, novelty or minimality'])

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path);args=parser.parse_args();result=audit();raw=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(raw,encoding='utf-8',newline='\n')
    print(raw)
