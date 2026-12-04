"""Exact independent coefficient expansions and connection checks. Komorebi P."""
from copy import deepcopy
from fractions import Fraction as Q
import unittest
from sequence_authored_reading import explicit_forms,recurrence_values,reading_relations
from test_sequence_authored_residues import kernel_values,direct_block

def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(a,c):return [c*x for x in a]
def shift(a,k):return [Q(0)]*k+a[:len(a)-k]
def mul(a,b):
    out=[Q(0)]*len(a)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:len(a)-i]):
                if y:out[i+j]+=x*y
    return out
def inverse(a):
    if not a[0]:raise ValueError('Nonunit formal denominator')
    out=[1/Q(a[0])]
    for n in range(1,len(a)):out.append(-sum(a[k]*out[n-k] for k in range(1,n+1))/a[0])
    return out
def power(a,k):
    out=[Q(1)]+[Q(0)]*(len(a)-1)
    for _ in range(k):out=mul(out,a)
    return out
def binomial_series(v,exponent,count):
    v=list(map(Q,v))+[Q(0)]*(count-len(v));out=[Q(0)]*count;p=[Q(1)]+[Q(0)]*(count-1);coefficient=Q(1)
    for k in range(count):
        out=add(out,scale(p,coefficient));p=mul(p,v);coefficient*=Q(exponent-k,k+1)
    return out

def radical_values(number,count=128,wrong_branch=False):
    one=[Q(1)]+[Q(0)]*(count-1)
    if number==4:return binomial_series([0,-2,-3],Q(-1,2),count)
    q=2 if number==13 else 1
    delta=binomial_series([0,0,-4*q],Q(1,2),count)
    if wrong_branch:delta=scale(delta,-1)
    unit=add(one,delta);di=inverse(delta);ui=inverse(unit)
    if number in (12,13):return mul(add(unit,scale(shift(one,1),-2 if number==12 else 2)),mul(di,ui))
    A=scale(shift(power(di,3),2),2)
    B=scale(shift(mul(add(one,scale(delta,2)),power(ui,2)),1),2)
    if number==22:return mul(A,add(one,B))
    if number==24:return add(mul(add(A,scale(shift(power(di,5),4),12)),add(one,B)),scale(shift(mul(power(di,3),power(ui,3)),5),16))
    raise ValueError('Unknown radical representation')

def expected_values(count=128):
    return {3:kernel_values([1,3,3,1],count),4:kernel_values([1,1,1],count),
            6:kernel_values([1,1,1],count,True),**{n:direct_block(n,count) for n in (12,13,22,24)}}

def check_connections(count=32,changed_channel=False,shifted_target=False):
    data={n:direct_block(n,5*count) for n in (13,14,17,19,22,23,24,26,30)}
    from math import comb
    checked=0
    for n in range(128):assert data[24][n]==(n//2)*data[22][n],'linear-to-square';checked+=1
    for m in range(count):
        for i in range(2):
            for j in range(5):
                assert comb(2*m+i,m)*data[19][5*m+j+int(shifted_target)]==comb(5*m+j,m)*data[13][2*m+i],'geometric-block-map';checked+=1
        for i in range(3):
            for j in range(4):
                assert comb(3*m+i,m)*data[17][4*m+j]==comb(4*m+j,m)*data[14][3*m+i],'unweighted-block-map';checked+=1
        assert comb(3*m,m)*data[30][2*m]==comb(2*m,m)*data[23][3*m],'Fibonacci-even';checked+=1
        assert data[30][2*m+(0 if changed_channel else 1)]==data[26][2*m+1],'Lucas-odd';checked+=1
    return checked

class AuthoredReadingTests(unittest.TestCase):
    def test_regular_recurrences_and_forward_residual(self):
        expected=expected_values()
        for n in (3,4,6):self.assertEqual(recurrence_values(n),expected[n])
        b=expected[6];self.assertEqual(b[:3],[1,2,6])
        for n in range(125):self.assertEqual((n+3)*b[n+3],(5*n+11)*b[n+2]-3*(n+1)*b[n+1]-9*(n+1)*b[n])
    def test_six_explicit_generating_functions(self):
        expected=expected_values();terms=[Q(1)]
        for n in range(127):terms.append(terms[-1]*Q(27,4)*Q(3*n+1,3)*Q(3*n+2,3)/(Q(2*n+1,2)*(n+1)))
        self.assertEqual(terms,expected[3])
        for n in (4,12,13,22,24):self.assertEqual(radical_values(n),expected[n],n)
    def test_five_cross_record_connections(self):self.assertEqual(check_connections(),896)
    def test_rejected_sign_seed_branch_and_index_controls(self):
        expected=expected_values();wrong=recurrence_values(3);wrong[0]+=1;self.assertNotEqual(wrong,expected[3])
        self.assertNotEqual(2*expected[3][1],3*(-1)*2*expected[3][0])
        self.assertNotEqual(binomial_series([0,-2,3],Q(-1,2),12),expected[4][:12])
        with self.assertRaisesRegex(ValueError,'Nonunit'):radical_values(12,16,wrong_branch=True)
        with self.assertRaisesRegex(AssertionError,'geometric-block-map'):check_connections(32,shifted_target=True)
        with self.assertRaisesRegex(AssertionError,'Lucas-odd'):check_connections(32,changed_channel=True)
    def test_records_and_resource_guards(self):
        forms=[f for n in range(33) for f in explicit_forms(n)];self.assertEqual(len(forms),10);self.assertEqual(len({f['id'] for f in forms}),10)
        self.assertTrue(all(f['id'].startswith('SFA-05:') and f['latex'] and f['note'] for f in forms));self.assertEqual(len(reading_relations()),5)
        for bad in (0,129,True,1.5):
            with self.assertRaises(ValueError):recurrence_values(3,bad)
        with self.assertRaises(ValueError):recurrence_values(5)
    def test_predecessor_representation_and_record_preservation(self):
        from sequence_atlas import catalogue
        from sequence_library import library_entries
        import hashlib,json
        from pathlib import Path
        records=library_entries(catalogue());self.assertEqual(len(records),2394);self.assertEqual(sum(len(r['formulas']) for r in records),9362)
        from sequence_kstep_models import strip_models
        original=strip_models(deepcopy([r for r in records if not r.get('recurrence_channel_addition') and not r.get('prefix_sum_addition') and not r.get('interleave_addition')]))
        for row in original:
            row['formulas']=[f for f in row['formulas'] if not f.get('id','').startswith(('SFA-05:','SFA-06:','SFA-07:'))]
            if 'library_relations' in row:
                row['library_relations']=[r for r in row['library_relations'] if not r['key'].startswith(('SFA-05:','SFA-06:','SFA-07:'))]
                if not row['library_relations']:row.pop('library_relations')
        pin=json.loads((Path(__file__).resolve().parents[1]/'tools/fixtures/sequence-authored-tools-predecessor.json').read_bytes())
        self.assertEqual(hashlib.sha256(json.dumps(original,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()).hexdigest(),pin['sha256'])
if __name__=='__main__':unittest.main()
