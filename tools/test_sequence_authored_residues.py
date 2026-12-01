"""Independent exact checks for residue formulas. Author: Komorebi P."""
from copy import deepcopy
from fractions import Fraction
from math import factorial
from pathlib import Path
import json,unittest
from sequence_authored_residues import (R0_CASES, additional_forms,
    declared_relations, residue_recurrence_values, recurrence_spec)
from sequence_authored_kernels import authored_kernel_catalogue, BLOCKS


def pascal_rows(last):
    rows=[[1]]
    for n in range(last):
        p=rows[-1];rows.append([1]+[p[j-1]+p[j] for j in range(1,len(p))]+[1])
    return rows


def weight(number,m,j):
    if number in (21,32):return m+1
    if number==22:return m
    if number==24:return m*m
    if number==25:return m*(m-1)
    if number==28:return int(m%3==0)
    if number==29:return (1,2)[m] if m<2 else 0
    if number==31:
        a,b=0,1
        for _ in range(m):a,b=b,a+b
        return a+2**m
    if number in (23,26,27,30):
        a,b=(2,1) if number==26 or number==30 and j==1 else (0,1)
        for _ in range(m):a,b=b,a+(2 if number==27 else 1)*b
        return a
    return 1


def direct_block(number,count):
    _,d,r,q,w,_=BLOCKS[number];rows=pascal_rows(count-1)
    return [sum(w[k%d]*q**(k//d)*weight(number,k//d,k%d)*rows[n][k//d]*(-r)**(n-k) for k in range(n+1)) for n in range(count)]


def kernel_values(phi,count,cumulative=False):
    p=[1]+[0]*(count-1);out=[]
    for n in range(count):
        out.append(sum(p[:n+1]) if cumulative else p[n])
        p=[sum(c*p[i-j] for j,c in enumerate(phi) if j<=i) for i in range(count)]
    return out


def check_relations(count=48):
    pascal=pascal_rows(3*(count-1));values={'KFOR-CF-CB-0':[pascal[n][n//2] for n in range(count)]}
    for n in R0_CASES:values[f'KFOR-AK-{n:02d}']=direct_block(n,3*count if n==14 else count)
    values['KFOR-AK-03']=[pascal[3*n][n] for n in range(count)]
    values['KFOR-AK-04']=kernel_values([1,1,1],count)
    values['KFOR-AK-06']=kernel_values([1,1,1],count,True)
    values['KFOR-AK-32']=direct_block(32,count)
    checked=0
    for edge in declared_relations():
        n=int(edge['target_id'].rsplit('-',1)[-1]);a=values[edge['source_id']];b=values[edge['target_id']]
        for k in range(count):
            if n==3:expected=a[3*k]
            elif n==6:expected=(3**k+a[k])//2
            elif n==32:expected=0 if k%2 else 2**(k//2)*(k//2+1)*a[k]
            else:
                d=BLOCKS[n][1];m,j=divmod(k,d);_,_,_,q,w,_=BLOCKS[n]
                expected=w[j]*q**m*weight(n,m,j)*a[k]
            assert expected==b[k],(edge['key'],k,expected,b[k]);checked+=1
    return checked


class ResidueFormulaTests(unittest.TestCase):
    def test_all_15_residue_recurrences_against_pascal_finite_sums(self):
        self.assertEqual(len(R0_CASES),15)
        for n in R0_CASES:self.assertEqual(residue_recurrence_values(n,96),direct_block(n,96),n)

    def test_kernel_closed_sums_and_terminating_hypergeometric(self):
        rows=pascal_rows(3*95);tri=kernel_values([1,1,1],96);mixed=kernel_values([1,0,1,1],96);cumulative=kernel_values([1,1,1],96,True)
        self.assertEqual(kernel_values([1,3,3,1],96),[rows[3*n][n] for n in range(96)])
        for n in range(96):
            self.assertEqual(tri[n],sum(factorial(n)//(factorial(k)**2*factorial(n-2*k)) for k in range(n//2+1)))
            term=Fraction(1);total=term
            for k in range(1,n//2+1):
                term*=Fraction(-n,2)+k-1;term*=Fraction(1-n,2)+k-1;term*=Fraction(4,k*k);total+=term
            self.assertEqual(total,tri[n])
            self.assertEqual(mixed[n],sum(factorial(n)//(factorial(u)*factorial(v)*factorial(n-u-v)) for v in range(n//3+1) for u in range(n//2+1) if 2*u+3*v==n))
            self.assertEqual(2*cumulative[n],3**n+tri[n])

    def test_finite_corrections_and_even_closed_form(self):
        a=direct_block(29,96);b=direct_block(32,96);rows=pascal_rows(95)
        for n in range(96):
            self.assertEqual(a[n],(-1)**n*(1-2*n)-int(n==1)+4*int(n==2)+8*int(n==4))
            self.assertEqual(b[n],0 if n%2 else 2**(n//2)*(n//2+1)*rows[n][n//2])
        self.assertNotEqual(a[:5],[(-1)**n*(1-2*n) for n in range(5)])

    def test_all_15_declared_relationships(self):
        self.assertEqual(check_relations(),15*48)
        edges=declared_relations();self.assertEqual(len({r['key'] for r in edges}),15)
        self.assertTrue(all(r['evidence']=='EXACT' and r['source_id']!=r['target_id'] and r['key'].startswith('SFA-02:') for r in edges))

    def test_exact_addition_scope_and_seed_and_resource_guards(self):
        records=authored_kernel_catalogue()
        self.assertEqual(sum(len(additional_forms(r['source_example'])) for r in records),39)
        self.assertEqual(sum(len(r['formulas']) for r in records),124)
        self.assertEqual(recurrence_spec(25),((1,-3,3),(0,0,2)))
        self.assertEqual(residue_recurrence_values(25,9),[0,0,0,0,0,0,30,0,0])
        for count in [0,257,True,1.5]:
            with self.assertRaises(ValueError):residue_recurrence_values(14,count)
        with self.assertRaises(ValueError):residue_recurrence_values(15)
        with self.assertRaises(ValueError):recurrence_spec(14,3)

    def test_predecessor_terms_and_first_three_forms_are_preserved(self):
        from sequence_atlas import catalogue
        from sequence_library import library_entries
        root=Path(__file__).resolve().parents[1]
        import hashlib
        pins=json.loads((root/'tools/fixtures/sequence-authored-predecessor.json').read_bytes())
        current={r['id']:r for r in library_entries(catalogue())}
        self.assertEqual(len(pins['records']),25)
        for pin in pins['records']:
            after=deepcopy(current[pin['id']]);after.pop('library_relations',None);after['formulas']=after['formulas'][:3]
            digest=hashlib.sha256(json.dumps(after,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode('utf-8')).hexdigest()
            self.assertEqual(digest,pin['sha256'],pin['id'])


if __name__=='__main__':unittest.main()
