import sys,unittest
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from union import calculate
class ProducerTests(unittest.TestCase):
 def test_all_miniature_pairs_against_direct_oracle(self):
  labels=[[1,0,None,0,0,0],[2,0,0,1,0,0],[3,0,1,0,1,1],[4,0,0,0,2,2],[5,0,2,2,1,1],[6,0,1,1,2,0]];adj=[[0],[0,1],[0,1,2]]
  factors={2:[2],3:[3],4:[4],5:[5],6:[2,3],7:[7],8:[8],9:[9],12:[4,3],16:[16],25:[25],27:[27],30:[2,3,5],72:[8,9],432:[16,27],900:[4,9,25]}
  classes={2:[3,1,2,0,-1,1],3:[3,2,0,1,0,2],5:[3,0,2,1,1,0],7:[3,2,1,0,0,2]};pps={}
  for pp,p in [(2,2),(3,3),(4,2),(5,5),(7,7),(8,2),(9,3),(16,2),(25,5),(27,3)]:pps[str(pp)]=dict(classes=classes[p],targets=[list(range(c,4)) for c in range(4)])
  sets={m:set() for m in factors};rs={k:set() for k in ['causal','full','tail']}
  for i,a in enumerate(labels):
   for j,b in enumerate(labels):
    if i==j:continue
    c=b[2] is None or a[2] is not None and b[2]>=a[2];p=b[5] in adj[a[4]]
    for key,ok in [('causal',c),('full',c or p and a[3]>=b[3]),('tail',c or p)]:
     if ok:rs[key].add((i,j))
    for m,fs in factors.items():
     if all(pps[str(q)]['classes'][i]>=0 and pps[str(q)]['classes'][j]>=0 and pps[str(q)]['classes'][j] in pps[str(q)]['targets'][pps[str(q)]['classes'][i]] for q in fs):sets[m].add((i,j))
  mod=dict(prime_powers=pps,moduli={str(m):dict(factors=fs,pairs=len(sets[m])) for m,fs in factors.items()})
  result=calculate(dict(labels=labels,radicalTargetsBySourceGroup=adj),mod);combined=set().union(*sets.values())
  self.assertEqual(result['modular_union'],len(combined));self.assertEqual(result['universe'],30)
  for k,s in rs.items():self.assertEqual(result['intersections'][k],len(combined&s));self.assertEqual(result['outside'][k],len(combined-s));self.assertEqual(result['typed_unions'][k],len(combined|s))
  self.assertTrue(all(not any(r['projection_failures'].values()) for r in result['per_modulus']))
if __name__=='__main__':unittest.main()
