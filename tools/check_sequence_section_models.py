"""Independent source-index oracle and stated pair-union audit. Komorebi P."""
from pathlib import Path
from math import comb
from functools import lru_cache
import argparse,hashlib,json,subprocess,sys
from sequence_section_models import enrich,source_value,PARENTS,SOURCE
from sequence_linear_research import linear_catalogue
ROOT=Path(__file__).resolve().parents[1]
sys.set_int_max_str_digits(12000)

@lru_cache(maxsize=None)
def source(kind,count):
    if kind in ('fibonacci','lucas','pell'):
        values=[2,1] if kind=='lucas' else [0,1]
        while len(values)<count:values.append((2 if kind=='pell' else 1)*values[-1]+values[-2])
        return values[:count]
    if kind in ('power-two','power-three'):
        values=[1]
        for _ in range(1,count):values.append(values[-1]*(2 if kind=='power-two' else 3))
        return values
    return [comb(n+1,2) if kind=='triangular' else 2*comb(n,2)+n if kind=='square' else 6*comb(n,3)+6*comb(n,2)+n for n in range(count)]

def receipt(row):
    r=dict(row,collection='formulas',source_degrees=[row.get('N',1)*n+row.get('j',0) if row.get('section_model_addition') else n for n in range(len(row['terms']))]);payload=[r['id'],r['collection'],r['offset'],r['index_symbol'],r['terms'],r['source_degrees']];r['record_sha256']=hashlib.sha256(json.dumps(payload,separators=(',',':')).encode()).hexdigest();return r

def fixture():
    # Complete constructor fixtures, not reconstructed historical record bytes.
    # The normal site build separately proves exact preservation of retained data.
    raw=[]
    for kind,parent in PARENTS.items():
        for N in range(2,13):
            for j in range(N):raw.append(dict(id=f'KFOR-S-{kind}-{N:02d}-{j:02d}',kind='classical multisection',source_kind=kind,N=N,j=j,parent=parent,degree=f'{N}n+{j}',offset=0,index_symbol='n',terms=[str(source_value(kind,N*n+j)) for n in range(24)],formulas=[dict(source=SOURCE)]))
    rows=[receipt(r) for r in enrich(raw)];assert len(rows)==616
    expected={r['id']:[str(source(r['source_kind'],3072)[r['N']*n+r['j']]) for n in range(256)] for r in rows}
    pairs=set()
    for a in rows:
        for b in rows:
            if a['N']==b['N'] and (a['source_kind']==b['source_kind'] or a['j']==b['j']):pairs.add((a['id'],b['id']))
    anchor=receipt(next(r for r in linear_catalogue() if r['id']=='KFOR-LR-02-01-01'))
    for r in rows:pairs.add((r['id'],anchor['id']));pairs.add((anchor['id'],r['id']))
    boundaries=[]
    for identifier,start in [('KFOR-S-fibonacci-02-00',4096),('KFOR-S-cube-12-11',4096),('KFOR-S-pell-12-11',1024)]:
        r=next(r for r in rows if r['id']==identifier);values=source(r['source_kind'],r['N']*(start+8)+r['j']);boundaries.append(dict(id=identifier,start=start,expected=[str(values[r['N']*n+r['j']]) for n in range(start,start+8)]))
    return dict(records=rows,anchor=anchor,expected=expected,pairs=sorted(pairs),boundaries=boundaries)

def audit():
    d=fixture();assert len(d['pairs'])==10736
    for r in d['records']:
        m=r['construction_model'];values=d['expected'][r['id']];assert values[:24]==r['terms'];assert m['seeds']==values[:m['homogeneous_start']]
        for n in range(m['homogeneous_start'],256):assert int(values[n])+sum(int(q)*int(values[n-h]) for h,q in enumerate(m['q']) if h)==0
    lookup={r['id']:r for r in d['records']+[d['anchor']]};prediction=hashlib.sha256();allowed=0
    for a,b in d['pairs']:
        # Source definitions have b(0)=0 exactly for j=0 Fibonacci/Pell/polynomials.
        def valuation(r):return int(r.get('section_model_addition',False) and r['j']==0 and r['source_kind'] in ('fibonacci','pell','triangular','square','cube'))
        yes=valuation(lookup[b])>=valuation(lookup[a]);allowed+=yes;prediction.update((json.dumps([a,b,yes],separators=(',',':'))+'\n').encode())
    run=subprocess.run(['node',str(ROOT/'tools/sequence_section_models_bridge.mjs')],input=json.dumps(d),capture_output=True,text=True,encoding='utf-8',timeout=240);assert run.returncode==0,run.stderr;js=json.loads(run.stdout)
    assert js['values']==157696 and js['pairs']==10736 and js['admitted']==allowed and js['prediction_sha256']==prediction.hexdigest() and js['rejected_mutations']==1848
    return dict(record_id='SFA-16:finite-audit',status='PASS',evidence='COMPUTATIONAL',fixture_source='Complete constructor fixtures from retained source definitions; normal build preservation and actual browser workers separately bind retained record bytes.',retained_sections=616,new_representations=1232,indices=[0,255],python_exact_values=157696,javascript_exact_values=js['values'],stored_prefix_values=14784,full_seed_values=sum(r['construction_model']['homogeneous_start'] for r in d['records']),boundary_windows=3,boundary_values=24,ordered_pairs=10736,pair_grammar='Deduplicated union: same source/stride; same stride/residue; both directions to one retained unit-origin anchor.',browser=js,nonclaims=['Finite checks are not the unrestricted proof','Not all 583968 pairs involving new sections among 782 retained models','No new record, external OEIS identity or archived/modular census extension','No novelty, minimality or global canonical distinctness'])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',type=Path);args=p.parse_args();result=audit();raw=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(raw,encoding='utf-8',newline='\n')
    print(raw)
