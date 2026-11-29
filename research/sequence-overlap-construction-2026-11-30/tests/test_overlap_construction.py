import copy,json,sys,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
import overlap
from construct import construct,lanes
from check_operator import verify

def m(i,p,q):return dict(id=i,offset=-i,p=p,q=q)
class OverlapTests(unittest.TestCase):
    def test_all_miniature_pairs_direct_oracle(self):
        # Zero, finite transients, multiple lane classes, excluded modular
        # endpoint and unequal valuations; every ordered pair, not a sample.
        labels=[[1,0,None,0,0,0],[2,0,0,1,0,0],[3,0,1,0,1,1],[4,0,0,0,2,2],[5,0,2,2,1,1],[6,0,1,1,2,0]]
        adj=[[0],[0,1],[1,2]];classes=[0,1,2,1,-1,2];targets=[[0],[0,1],[0,2]]
        cm=dict(factors=[4],pairs=0,overlap_with_rational_causal=0)
        raw=[0]*4
        for i,a in enumerate(labels):
            for j,b in enumerate(labels):
                if i==j:continue
                c=b[2] is None or a[2] is not None and b[2]>=a[2];p=b[5] in adj[a[4]];f=c or p and a[3]>=b[3];t=c or p
                mod=classes[i]>=0 and classes[j]>=0 and classes[j] in targets[classes[i]]
                for k,test in enumerate([mod,mod and c,mod and f,mod and t]):raw[k]+=int(test)
        cm['pairs'],cm['overlap_with_rational_causal']=raw[:2]
        result=overlap.calculate(dict(labels=labels,radicalTargetsBySourceGroup=adj),dict(prime_powers={'4':dict(classes=classes,targets=targets)},moduli={'4':cm}))
        self.assertEqual([result['moduli'][0][k] for k in ['modular','causal_intersection','full_intersection','tail_intersection']],raw)

class OperatorTests(unittest.TestCase):
    def checked(self,a,b,**kwargs):
        out=construct(a,b,**kwargs);self.assertEqual(out['status'],'constructed');cert=out['certificate'];self.assertEqual(verify(cert,{a['id']:a,b['id']:b})['exact_operator_identities'],4);return cert
    def test_polynomial_weight(self):self.checked(m(1,[0,1],[1,0,-1]),m(2,[1800,-1080],[1,-2,1]))
    def test_zero_and_improper_transients(self):
        self.checked(m(1,[0],[1]),m(2,[0],[1]));self.checked(m(1,[0,0,0,0,0,1],[1]),m(2,[1],[1]));self.checked(m(1,[0,1],[1]),m(2,[1],[1]))
    def test_shifts_and_repeated_poles(self):
        self.checked(m(1,[0,1],[1,-1,-1]),m(2,[1],[1,-1,-1]));self.checked(m(1,[1],[1,-1]),m(2,[1],[1,-2,1]))
    def test_nonreduced_input_and_offsets(self):self.checked(m(1,[1,1],[1,0,-1]),m(2,[1],[1,-1]))
    def test_failure_has_only_bounded_meaning(self):
        for a,b in [(m(1,[0],[1]),m(2,[1],[1])),(m(1,[1],[1,-1]),m(2,[1],[1,-2])),(m(1,[1],[1,-1]),m(2,[1],[1,-2,1]))]:
            self.assertEqual(construct(a,b,max_degree=0,max_shift=0)['status'],'unavailable')
    def test_caps_and_rejected_mutations(self):
        for coefficients in [[],['1e300']]:
            with self.assertRaises(ValueError):construct(m(1,coefficients,[1]),m(2,[0],[1]))
        self.assertEqual(construct(m(1,[1]*34,[1]),m(2,[1],[1]))['status'],'unavailable')
        a,b=m(1,[0,1],[1,0,-1]),m(2,[1800,-1080],[1,-2,1]);cert=self.checked(a,b)
        for key in ['coefficient','shift','degree','source_lane']:
            bad=copy.deepcopy(cert);term=bad['operators'][0][0];term[key]='1801' if key=='coefficient' else (0 if key=='source_lane' else 4)
            with self.assertRaises(ValueError):verify(bad,{1:a,2:b})
        bad=copy.deepcopy(cert);bad['operators'][0][0]['coefficient']='1e10000'
        with self.assertRaises(ValueError):verify(bad,{1:a,2:b})
        for path,value in [(('source','offset'),999),(('source_lanes','denominator'),['1','-2']),(('target_lanes','numerators'),[['0']]*4),(('scope',),'tail'),(('models_sha256',),'bad')]:
            bad=copy.deepcopy(cert);where=bad
            for k in path[:-1]:where=where[k]
            where[path[-1]]=value
            with self.assertRaises(ValueError):verify(bad,{1:a,2:b})
if __name__=='__main__':unittest.main()
