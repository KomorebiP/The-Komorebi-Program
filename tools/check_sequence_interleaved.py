"""Independent finite coefficient and parity-map checks. Komorebi P."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import argparse,hashlib,json,subprocess
from check_sequence_recurrence_channels import cases,independent_model,convolve
from sequence_recurrence_channels import channel_catalogue
from sequence_prefix_sums import prefix_catalogue,WEIGHTS
from sequence_interleaved import interleave_config,interleave_values,interleave_model,interleave_catalogue,attach_interleave_sections
ROOT=Path(__file__).resolve().parents[1]

def expand(p,q,count):
    out=[]
    for n in range(count):out.append((Fraction(p[n] if n<len(p) else 0)-sum(Fraction(q[j])*out[n-j] for j in range(1,min(len(q),n+1))))/q[0])
    return out

def fixture():
    result=[]
    for i,item in enumerate(cases()):
        c=interleave_config(item['config'],WEIGHTS[i] if i<12 else (-12,-2,-1,0,1,2,12)[i%7]);p,q=independent_model(item['config']);a=expand(p,q,64)
        b=[sum(c['t']**(n-k)*a[k] for k in range(n+1)) for n in range(64)]
        expected=[v for ab in zip(a,b) for v in ab];assert all(v.denominator==1 for v in expected)
        result.append(dict(name=item['name'],config=c,expected=[str(v.numerator) for v in expected]))
    records=deepcopy(channel_catalogue()+prefix_catalogue()+interleave_catalogue());attach_interleave_sections(records)
    for r in records:r['record_sha256']=hashlib.sha256(json.dumps([r['id'],'formulas',0,'n',r['terms'],list(range(24))],separators=(',',':')).encode()).hexdigest()
    return dict(cases=result,records=records)

def audit():
    data=fixture();values=0;sections=0
    for row in data['cases']:
        c=row['config'];direct=interleave_values(c,128);m=interleave_model(c);assert list(map(str,direct))==row['expected'],row['name'];assert expand(list(map(int,m['p'])),list(map(int,m['q'])),128)==direct
        assert m['seeds']==row['expected'][:4*c['d']+2] and m['homogeneous_start']==4*c['d']+2
        for n in range(4*c['d']+2,128):assert direct[n]+sum(int(m['q'][j])*direct[n-j] for j in range(1,len(m['q'])))==0
        values+=128;sections+=128
    unequal=0
    for a,b in combinations(interleave_catalogue(),2):
        p,q=(list(map(int,a['construction_model'][k])) for k in ('p','q'));u,v=(list(map(int,b['construction_model'][k])) for k in ('p','q'));assert convolve(p,v)!=convolve(u,q);unequal+=1
    sample=data['cases'][1];expected=sample['expected'];assert expected[::2]!=expected[1::2]
    bad=interleave_model(sample['config']);bad['q'][2]=str(int(bad['q'][2])+1);assert list(map(str,expand(list(map(int,bad['p'])),list(map(int,bad['q'])),128)))!=expected
    assert list(map(str,interleave_values({**sample['config'],'t':sample['config']['t']+1},128)))!=expected
    run=subprocess.run(['node',str(ROOT/'tools/sequence_interleaved_bridge.mjs')],input=json.dumps(data),capture_output=True,text=True,encoding='utf-8',timeout=120);assert run.returncode==0,run.stderr;js=json.loads(run.stdout);assert js['values']==values and js['relationships']==36 and js['examples']==168
    return dict(record_id='SFA-14:finite-audit',status='PASS',evidence='COMPUTATIONAL',cases=len(data['cases']),indices=[0,127],python_exact_values=values,javascript_exact_values=js['values'],parity_index_checks=sections,within_batch_unequal_cross_products=unequal,browser=js,rejected_arithmetic_controls=['swapped-parity-distinguished','changed-denominator','changed-weight'],nonclaims=['Finite evidence is not the all-index proof','No global canonical coverage','No OEIS identity or novelty','No minimality','No archived census or modular extension'])

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path);args=parser.parse_args();result=audit();raw=json.dumps(result,indent=2)+'\n'
    if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(raw,encoding='utf-8',newline='\n')
    print(raw)
