import collections,pathlib,sys,unittest
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parents[1]/'src'))
from audit_inventory import causal_count
class CountingControls(unittest.TestCase):
    def test_weighted_count_against_explicit_endpoint_enumeration(self):
        for values in ([None],[0],[None,0,0,1],[0,1,2,2,None,None]):
            explicit=sum(i!=j and (b is None or a is not None and b>=a) for i,a in enumerate(values) for j,b in enumerate(values))
            self.assertEqual(causal_count(collections.Counter(values)),explicit)
    def test_nonself_not_canonical_deduplication(self):
        self.assertEqual(causal_count(collections.Counter([0,0,0])),6)
        self.assertEqual(causal_count(collections.Counter([None,0])),1)
if __name__=='__main__':unittest.main()
