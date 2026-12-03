"""Independent finite audit of retained classical section constructors. Komorebi P."""
from pathlib import Path
from math import comb,factorial
import argparse,hashlib,json,subprocess,sys
from sequence_classical_sections import PARENTS,SOURCE,enrich,source_values
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(20000)
ROOT=Path(__file__).resolve().parents[1]

def independent(kind,count):
    if kind=='factorial':return [factorial(n) for n in range(count)]
    if kind in ('catalan','central-binomial'):return [comb(2*n,n)//(n+1 if kind=='catalan' else 1) for n in range(count)]
    # Binomial recurrences, not the production Stirling triangle.
    values=[1]
    for n in range(1,count):
        values.append(sum(comb(n-1,k)*values[k] for k in range(n)) if kind=='bell' else sum(comb(n,k)*values[n-k] for k in range(1,n+1)))
    return values

def fixture():
    originals=[];expected={kind:independent(kind,1025 if kind in ('bell','fubini') else 864) for kind in PARENTS}
    for kind,parent in PARENTS.items():
        base=source_values(kind,288)
        for N in range(2,13):
            for j in range(N):originals.append(dict(id=f'KFOR-S-{kind}-{N:02d}-{j:02d}',kind='classical multisection',source_kind=kind,N=N,j=j,parent=parent,degree=f'{N}n+{j}',offset=0,index_symbol='n',terms=[str(base[N*n+j]) for n in range(24)],formulas=[]))
    rows=enrich(originals);references={}
    for r in rows:
        r.update(collection='formulas',source_degrees=[r['N']*n+r['j'] for n in range(24)])
        payload=[r['id'],r['collection'],r['offset'],r['index_symbol'],r['terms'],r['source_degrees']];r['record_sha256']=hashlib.sha256(json.dumps(payload,separators=(',',':')).encode()).hexdigest()
        references[r['id']]=[str(expected[r['source_kind']][r['N']*n+r['j']]) for n in range(72)];assert r['terms']==references[r['id']][:24]
    boundaries=[dict(id='KFOR-S-'+kind+'-02-00',start=512 if kind in ('bell','fubini') else 4096,count=1,expected=[str(expected[kind][1024])] if kind in ('bell','fubini') else [str(comb(16384,8192)//(8193 if kind=='catalan' else 1))]) for kind in ('catalan','central-binomial','bell','fubini')]
    boundaries.append(dict(id='KFOR-S-factorial-02-00',start=1500,count=1,expected=[str(factorial(3000))]))
    return dict(records=rows,expected=references,boundaries=boundaries,scope='Complete constructor fixtures, not reconstructed historical records. Full site preservation and actual-browser tests separately bind retained data.')

def audit():
    data=fixture();run=subprocess.run(['node',str(ROOT/'tools/sequence_classical_sections_bridge.mjs')],input=json.dumps(data),capture_output=True,text=True,encoding='utf-8',timeout=240);assert run.returncode==0,run.stderr
    result=json.loads(run.stdout);assert result['records']==385 and result['exact_values']==27720 and result['rejected_mutations']==1155 and result['boundary_windows']==5
    return dict(record_id='SFA-19:finite-audit',status='PASS',evidence='COMPUTATIONAL',assertion_tested='All 385 complete constructors at local indices 0..71, using independent factorial/binomial and binomial-recurrence references; every stored prefix and nonzero-start window bound to source indices.',parents=list(PARENTS),strides=[2,12],residues='0 <= j < N',scope=data['scope'],browser_engine=result,nonclaims=['Finite checks are not an unrestricted proof.','No new records, rational P/Q models, OEIS identities or archived census endpoints.','Resource exhaustion is unavailable computation, not nonmembership.'])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fixture',action='store_true');p.add_argument('--output',type=Path);args=p.parse_args();result=fixture() if args.fixture else audit();raw=json.dumps(result,indent=None if args.fixture else 2)+'\n'
    if args.output:args.output.parent.mkdir(parents=True,exist_ok=True);args.output.write_text(raw,encoding='utf-8',newline='\n')
    print(raw,end='')
