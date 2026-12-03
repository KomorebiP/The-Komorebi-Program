"""Independent browser/Python coefficient replay. Author: Komorebi P."""
from pathlib import Path
from copy import deepcopy
from math import comb
import hashlib,json,subprocess,unittest,sys
from sequence_authored_kernels import authored_kernel_catalogue
from test_sequence_authored_kernels import independent_values
from sequence_algebraic_kernel_examples import block_values,kernel_generating_coefficients,kernel_coefficients,residue_weighted_values,fibonacci,lucas,pell

ROOT=Path(__file__).resolve().parents[1]
def fixture():
    expected=independent_values(32);records=json.loads((ROOT/'tools/fixtures/sequence-authored-tools-presets.json').read_bytes())['records']
    for row in records:row['expected']=list(map(str,expected[row['source_example']]))
    custom=[]
    for d,r,q,w in [(1,-1,2,[1]),(1,0,0,[2]),(3,2,-2,[1,0,-1]),(8,-3,0,[1,-1,0,2,0,0,0,1])]:
        vals=block_values(d=d,r=r,q=q,weights=w,count=48)
        custom.append(dict(name=f'block-{d}-{r}-{q}',config=dict(kind='block',d=d,r=r,q=q,weights=w,weight='one'),start=24,expected=list(map(str,vals[24:]))))
    for phi,num,den in [([2,1,-1],[3,-2],[1,1]),([-2,3,0,1],[0,1,2],[1,0,-1]),([1],[0,1],[1,-1,-1]),([1,0,0,0,0,0,0,0,1],[1,-1],[1])]:
        vals=kernel_generating_coefficients(phi,num,den,48)
        custom.append(dict(name='kernel-'+str(phi),config=dict(kind='kernel',phi=phi,numerator=num,denominator=den),start=24,expected=list(map(str,vals[24:]))))
    # Independent closed residue values, far beyond the stored source window.
    for kind,weight in [('one',lambda m:1),('linear',lambda m:m+1),('index',lambda m:m),('square',lambda m:m*m),('falling',lambda m:m*(m-1)),('period3',lambda m:int(m%3==0)),('finite2',lambda m:1 if m==0 else 2 if m==1 else 0)]:
        custom.append(dict(name='far-residue-'+kind,config=dict(kind='block',d=2,r=0,q=-2,weights=[1,-1],weight=kind),start=64,expected=[str((-1)**(n%2)*(-2)**(n//2)*weight(n//2)*comb(n,n//2)) for n in range(64,128)]))
    for kind,weight in [('fibonacci',fibonacci),('lucas',lucas),('pell',pell),('mixed',lambda m:fibonacci(m)+2**m)]:
        values=block_values(d=3,r=1,q=-2,weights=[2,0,-1],block_weight=weight,count=48)
        custom.append(dict(name='signed-weight-'+kind,config=dict(kind='block',d=3,r=1,q=-2,weights=[2,0,-1],weight=kind),start=24,expected=list(map(str,values[24:]))))
    values=residue_weighted_values([lambda m:2*(-2)**m*fibonacci(m),lambda m:-(-2)**m*lucas(m)],r=-1,count=48)
    custom.append(dict(name='signed-channels',config=dict(kind='block',d=2,r=-1,q=-2,weights=[2,-1],weight='channels'),start=24,expected=list(map(str,values[24:]))))
    custom.append(dict(name='maximum-block-parameters',config=dict(kind='block',d=1,r=-12,q=12,weights=[12],weight='one'),start=64,expected=[str(12*24**n) for n in range(64,128)]))
    custom.append(dict(name='maximum-constant-kernel',config=dict(kind='kernel',phi=[-12],numerator=[12],denominator=[1,12]),start=64,expected=[str(12*144**n) for n in range(64,128)]))
    values=kernel_coefficients([12]*9,[12]*9,[1]+[12]*8,64)
    custom.append(dict(name='maximum-polynomial-degrees',config=dict(kind='kernel',phi=[12]*9,numerator=[12]*9,denominator=[1]+[12]*8),start=32,expected=list(map(str,values[32:]))))
    return dict(records=records,custom=custom)

def replay(data):
    p=subprocess.run(['node',str(ROOT/'tools/test_sequence_authored_tools_bridge.mjs')],input=json.dumps(data),text=True,encoding='utf-8',capture_output=True,timeout=90)
    return p

class AuthoredToolsTests(unittest.TestCase):
    def test_all_presets_and_independent_custom_and_extended_windows(self):
        data=fixture();p=replay(data);self.assertEqual(p.returncode,0,p.stderr);report=json.loads(p.stdout)
        self.assertEqual(report['records'],25);self.assertEqual(report['custom_cases'],23);self.assertEqual(report['coefficient_comparisons'],1720)
    def test_predecessor_catalogue_survives_appended_reading_representations(self):
        from sequence_atlas import catalogue
        from sequence_library import library_entries
        rows=library_entries(catalogue());self.assertEqual(len(rows),2394);self.assertEqual(sum(len(r['formulas']) for r in rows),9242)
        from sequence_kstep_models import strip_models
        rows=strip_models(deepcopy([r for r in rows if not r.get('recurrence_channel_addition') and not r.get('prefix_sum_addition') and not r.get('interleave_addition')]))
        for row in rows:
            row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith(('SFA-05:','SFA-06:','SFA-07:'))]
            if 'library_relations' in row:
                row['library_relations']=[r for r in row['library_relations'] if not r['key'].startswith(('SFA-05:','SFA-06:','SFA-07:'))]
                if not row['library_relations']:row.pop('library_relations')
        raw=json.dumps(rows,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode('utf-8')
        pin=json.loads((ROOT/'tools/fixtures/sequence-authored-tools-predecessor.json').read_bytes());self.assertEqual(hashlib.sha256(raw).hexdigest(),pin['sha256'])

if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--fixture':
        Path(sys.argv[2]).write_text(json.dumps(fixture())+'\n',encoding='utf-8',newline='\n');print('Independent authored-tools fixture written')
    else:unittest.main()
