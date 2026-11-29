"""Independent finite controls for the compact modular index. Komorebi P."""
import copy
from collections import Counter
import importlib.util
from pathlib import Path
import sys
import unittest

SRC=Path(__file__).resolve().parents[1]/"src"
sys.path.insert(0,str(SRC))
from build_modular_index import build, source_recount, FACTORS, archived_functions
from verify_modular_index import verify, target_recount

def rows():
    return [{"id":i,"offset":0,"p":p,"q":q} for i,(p,q) in enumerate([
        ([0],[1]),([1],[1]),([0,1],[1]),([2],[1]),([2,1],[1]),([0,2],[1]),([900],[1]),([1],[2]),([3,1],[1])])]

class ModularIndexTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows=rows()
        cls.index,cls.audit=build(cls.rows)

    def test_class_and_opposite_orientation_checks(self):
        report=verify(self.index,self.audit,self.rows)
        self.assertEqual(report["status"],"PASS")
        self.assertEqual(source_recount(self.index,self.rows),target_recount(self.index,self.rows))

    def test_tiny_counts_against_ordered_pair_loop(self):
        signature,admissible=archived_functions()
        for m,components in FACTORS.items():
            total=intersection=eligible=0
            for a in self.rows:
                if any(a["q"][0]%self.index["prime_powers"][str(q)]["prime"]==0 for q in components):
                    continue
                eligible+=1
                for b in self.rows:
                    if a["id"]==b["id"] or any(b["q"][0]%self.index["prime_powers"][str(q)]["prime"]==0 for q in components):
                        continue
                    good=True
                    for q in components:
                        c=self.index["prime_powers"][str(q)]
                        good &= admissible(signature(a["p"],c["prime"],c["exponent"]),signature(b["p"],c["prime"],c["exponent"]),c["prime"],c["exponent"])
                    if good:
                        total+=1
                        av=next((i for i,x in enumerate(a["p"]) if x),None)
                        bv=next((i for i,x in enumerate(b["p"]) if x),None)
                        intersection += bv is None or av is not None and av<=bv
            r=self.index["moduli"][str(m)]
            self.assertEqual((r["eligible"],r["pairs"],r["overlap_with_rational_causal"],r["outside_rational_causal"]),(eligible,total,intersection,total-intersection))

    def test_adjacency_mutations_are_rejected(self):
        for remove in (True,False):
            index=copy.deepcopy(self.index)
            adjacency=index["prime_powers"]["4"]["targets"]
            changed=False
            for a in adjacency:
                if remove and a:
                    a.pop();changed=True;break
                if not remove:
                    missing=next((i for i in range(len(adjacency)) if i not in a),None)
                    if missing is not None:
                        a.append(missing);a.sort();changed=True;break
            self.assertTrue(changed)
            with self.assertRaises(AssertionError):
                verify(index,self.audit,self.rows)

    def test_binding_nonunit_and_companion_mutations_are_rejected(self):
        index=copy.deepcopy(self.index)
        index["prime_powers"]["4"]["classes"][7]=0
        with self.assertRaises(AssertionError):verify(index,self.audit,self.rows)
        audit=copy.deepcopy(self.audit)
        audit["prime_powers"]["4"]["classes"][0]["content"]+=1
        with self.assertRaises(AssertionError):verify(self.index,audit,self.rows)
        index=copy.deepcopy(self.index)
        index["moduli"]["900"]["pairs"]+=1
        with self.assertRaises(AssertionError):verify(index,self.audit,self.rows)

if __name__=="__main__":
    unittest.main()
