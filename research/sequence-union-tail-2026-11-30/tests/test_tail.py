import copy,json,sys,unittest
from unittest.mock import patch
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import construct_tail as p
import check_tail as c

def m(i,n,q=(1,),offset=None):return dict(id=i,offset=-i if offset is None else offset,p=list(n),q=list(q))
class TailTests(unittest.TestCase):
    def checked(self,a,b,**kwargs):
        out=p.construct(a,b,**kwargs);self.assertEqual(out['status'],'constructed',out);cert=out['certificate']
        result=c.verify(cert,{a['id']:a,b['id']:b});self.assertEqual(result['status'],'PASS');self.assertFalse(result['archived_bindings'])
        self.assertEqual(result['raw_boundary_values_checked'],4*cert['boundary']['lane_cutoff'])
        costs=cert['description_bytes'];self.assertEqual(sum(costs[k] for k in ['source','target','operator','boundary','other_payload']),costs['full_payload'])
        self.assertEqual(costs['full_payload'],p.compact(cert));return cert
    def test_zero_to_finite_sharp_degree_and_minimal_cutoffs(self):
        a,b=m(1,[0]),m(2,[0]*32+[1]);cert=self.checked(a,b,max_shift=0,max_degree=0)
        self.assertEqual(cert['operators'],[[]]*4);self.assertEqual(cert['residuals'][0],['0']*8+['1'])
        self.assertEqual(cert['boundary']['lane_thresholds'],[9,0,0,0]);self.assertEqual(cert['boundary']['lane_cutoff'],9)
        self.assertEqual(cert['boundary']['safe_local_cutoff'],36);self.assertEqual(cert['boundary']['minimal_local_cutoff'],33)
        self.assertFalse(c.verify(cert)['archived_bindings']);self.assertFalse(c.verify(cert)['model_bindings_checked'])
    def test_zero_and_finite_source_transients(self):
        cert=self.checked(m(1,[0]),m(2,[0]),max_shift=0,max_degree=0);self.assertEqual(cert['boundary']['lane_cutoff'],0)
        self.checked(m(1,[0]*5+[1]),m(2,[1]),max_shift=0,max_degree=0)
        # Nonfinite source has a finite transient in all four lanes. With k=0,
        # that source transient is retained and corrected by negative DATA.
        cert=self.checked(m(1,[2,0,0,0,-1],[1,-1]),m(2,[1],[1,-1]),max_shift=0,max_degree=0)
        self.assertEqual(cert['residuals'],[['-1']]*4);self.assertEqual(cert['boundary']['lane_cutoff'],1)
    def test_repeated_poles_proper_source_improper_target(self):
        cert=self.checked(m(1,[0,1],[1,0,-1]),m(2,[2,-2,1],[1,-2,1]),max_shift=0,max_degree=1)
        self.assertEqual(cert['residuals'],[['1'],['0'],['0'],['0']]);self.assertEqual(cert['boundary']['lane_cutoff'],1)
        self.assertTrue(any(t['degree']==1 for row in cert['operators'] for t in row))
    def test_nonreduced_cancellation_offsets_and_fractional_operator(self):
        a=m(1,[0,2,0,-2],[1,0,-2,0,1],offset=-9);b=m(2,[2,-1],[1,-1],offset=13)
        cert=self.checked(a,b,max_shift=0,max_degree=0)
        self.assertEqual(cert['source']['p'],list(map(str,a['p'])));self.assertEqual(cert['source']['offset'],-9);self.assertEqual(cert['target']['offset'],13)
        self.assertTrue(any(F(t['coefficient']).denominator==2 for row in cert['operators'] for t in row))
    def test_unavailable_has_only_declared_bounded_meaning(self):
        for a,b in [(m(1,[0]),m(2,[1],[1,-1])),(m(1,[0,1]),m(2,[1],[1,-1])),(m(1,[0,1],[1,-1,-1]),m(2,[1],[1,-1]))]:
            self.assertEqual(p.construct(a,b,max_shift=0,max_degree=0)['status'],'unavailable')
        a,b=m(1,[0]),m(2,[0]*16+[1]);self.assertEqual(p.construct(a,b,max_shift=0,max_degree=0,residual_degree=0)['status'],'unavailable')
        self.checked(a,b,max_shift=0,max_degree=0,residual_degree=8)
    def test_input_caps_and_syntax(self):
        b=m(2,[0])
        for a in [m(1,[1]*34),m(1,['9'*257])]:self.assertEqual(p.construct(a,b)['status'],'unavailable')
        for a in [m(1,[]),m(1,['1e300']),m(1,['1/2']),m(1,[True]),m(1,[1],[0,1])]:
            with self.assertRaises(ValueError):p.construct(a,b)
        for kwargs in [dict(max_shift=4),dict(max_degree=4),dict(residual_degree=9),dict(residual_degree=True)]:
            with self.assertRaises(ValueError):p.construct(m(1,[0]),b,**kwargs)
    def test_sealed_packet_output_guard(self):
        root=Path(__file__).resolve().parents[1]
        with patch.object(Path,'is_file',return_value=True):
            with self.assertRaisesRegex(ValueError,'outside'):p.guard_output(root/'inside.json',root)
            p.guard_output(root.parent/'sut01-operator.json',root)
        with patch.object(Path,'is_file',return_value=False):p.guard_output(root/'inside.json',root)
    def test_rejected_mutations_are_not_merely_cost_mismatches(self):
        a,b=m(1,[0,1],[1,0,-1]),m(2,[2,-1],[1,-1]);cert=self.checked(a,b,max_shift=0,max_degree=0)
        changes=[
            lambda x:x['boundary'].__setitem__('lane_cutoff',2),
            lambda x:x['boundary'].__setitem__('safe_local_cutoff',3),
            lambda x:x['boundary'].__setitem__('minimal_local_cutoff',2),
            lambda x:x['boundary']['lane_thresholds'].__setitem__(0,0),
            lambda x:x['boundary']['values'][0].__setitem__(0,'2'),
            lambda x:x['residuals'][0].__setitem__(0,'2'),
            lambda x:x['operators'][0][0].__setitem__('coefficient','2'),
            lambda x:x['operators'][0][0].__setitem__('shift',4),
            lambda x:x['operators'][0][0].__setitem__('coefficient','1e10000'),
            lambda x:x['source'].__setitem__('offset',999),
            lambda x:x['source_lanes']['numerators'][1].__setitem__(0,'2'),
            lambda x:x.__setitem__('scope','full'),
            lambda x:x.__setitem__('source_identity','EXACT'),
            lambda x:x['boundary'].__setitem__('classification','source-derived')]
        for change in changes:
            bad=copy.deepcopy(cert);change(bad);p.costs(bad)
            with self.assertRaises(ValueError):c.verify(bad,{1:a,2:b})
        bad=copy.deepcopy(cert);bad['description_bytes']['operator']+=1
        with self.assertRaises(ValueError):c.verify(bad,{1:a,2:b})
    def test_independent_raw_recurrence_oracle_all_indices_in_range(self):
        pairs=[(m(1,[0]),m(2,[1,0,0,0,3])),(m(1,[0,1],[1,0,-1]),m(2,[2,-2,1],[1,-2,1])),(m(1,[2,0,0,0,-1],[1,-1]),m(2,[1],[1,-1])),(m(1,[0,2,0,-2],[1,0,-2,0,1]),m(2,[2,-1],[1,-1]))]
        def stream(row,count):
            pp,qq=list(map(F,row['p'])),list(map(F,row['q']));v=[]
            for n in range(count):v.append(((pp[n] if n<len(pp) else 0)-sum(qq[j]*v[n-j] for j in range(1,min(n,len(qq)-1)+1)))/qq[0])
            return v
        checks=0
        for a,b in pairs:
            cert=self.checked(a,b,max_shift=0,max_degree=1);aa,bb=stream(a,80),stream(b,64)
            for r,terms in enumerate(cert['operators']):
                e=list(map(F,cert['residuals'][r]))
                for n in range(16):
                    value=sum(F(t['coefficient'])*n**t['degree']*aa[4*(n+t['shift'])+t['source_lane']] for t in terms)
                    self.assertEqual(bb[4*n+r]-value,e[n] if n<len(e) else 0);checks+=1
        self.assertEqual(checks,256)
if __name__=='__main__':unittest.main()
