"""Orthogonal producer edge checks; not a corpus success-rate test."""
import importlib.util,sys,unittest
from pathlib import Path
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'src'))
import reuse_codec as codec
def model(p,q,offset=0,id='A000035'):return dict(id=id,offset=offset,p=list(map(str,p)),q=list(map(str,q)))
def terms(p,q,n):
 out=[]
 for j in range(n):out.append((F(p[j]) if j<len(p) else 0)/F(q[0])-sum(F(q[i])*out[j-i] for i in range(1,min(j,len(q)-1)+1))/F(q[0]))
 return out
class ProducerTests(unittest.TestCase):
 def test_all_eight_words_against_raw_recurrence(self):
  fixtures=[model([0],[1]),model([0,0,6,-3],[2]),model([1,2],[2,-3,1]),model([10**40+7,-11],[3,1,-5]),model([0,1],[1,-2,1])]
  checks=0
  for m in fixtures:
   raw=terms(m['p'],m['q'],34)
   for c in [-2,-1,1,2]:
    for k in [1,2]:
     p,q=codec.advance_raw(m,dict(gain=str(c),shift=k));actual=terms(p,q,32)
     self.assertEqual(actual,[c*x for x in raw[k:k+32]]);checks+=32
  self.assertEqual(checks,1280)
 def test_exact_reduction_and_raw_presentation_restoration(self):
  source=model([1],[1,-1]);target=model([0,2,-2,0],[0,1,-2,1])
  # Nonunit constant source with a padded, scaled target: S^1(1/(2-x))=1/(4-2x).
  source=model([1],[2,-1],offset=-2);target=model([3,0],[12,-6,0],offset=8,id='A000045')
  op=dict(id='SRB01:G:p1:k1',gain='1',shift=1);e=codec.bank_entry(source,target,op)
  self.assertEqual(e['restorer'],['12']);self.assertEqual((e['p_length'],e['q_length'],e['offset']),(2,3,8))
  p,q=codec.normalized([2,-2],[2,-4,2]);self.assertEqual((p,q),([F(1)],[F(1),F(-1)]))
 def test_false_words_and_zero_transients_stay_distinct(self):
  a=model([1,7,0],[1]);b=model([7],[1],id='A000045');bank={'one':dict(id='one',gain='1',shift=1),'two':dict(id='two',gain='1',shift=2)}
  row=codec.find_matches(dict(id='SRB01:test:1',source=a['id'],target=b['id']),{a['id']:a,b['id']:b},bank)
  self.assertEqual(row['matches'],['one']);self.assertEqual(row['checked_ops'],2)
  with self.assertRaisesRegex(ValueError,'raw restoration'):codec.bank_entry(a,b,bank['two'])
 def test_greedy_literal_fallback_does_not_transmit_an_unneeded_source(self):
  a=model([1],[1,-1]);b=model([1],[1,-1],id='A000045');t=dict(id='SRB01:test:1',source=a['id'],target=b['id']);op=dict(id='SRB01:G:p1:k1',gain='1',shift=1)
  bundle=codec.encode([t],{a['id']:a,b['id']:b},{},[],{op['id']:op},{t['id']:dict(matches=[op['id']])})
  self.assertEqual(bundle['sources'],{});self.assertEqual(bundle['targets'][b['id']]['kind'],'literal')
if __name__=='__main__':unittest.main()
