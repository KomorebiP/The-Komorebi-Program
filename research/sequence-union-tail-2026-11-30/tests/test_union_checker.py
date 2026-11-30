"""Tiny direct endpoint oracle and rejected-result controls. Komorebi P."""
import copy
from math import gcd
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from check_union import independent_counts,verify_result,verify_examples,MODULI,BASIS

PP={2:(2,1),3:(3,1),4:(2,2),5:(5,1),7:(7,1),8:(2,3),9:(3,2),16:(2,4),25:(5,2),27:(3,3)}
FACTORS={m:[m] for m in PP}
FACTORS.update({6:[2,3],12:[4,3],30:[2,3,5],72:[8,9],432:[16,27],900:[4,9,25]})

def fixture():
    # Exact monomial numerators a*x^v; denominator constants include guarded 2.
    raw=[(0,0,1),(1,0,1),(2,1,1),(1,2,1),(3,0,1),(5,1,1),(7,4,1),(900,0,1),(1,0,2)]
    labels=[[i+1,-i,None if a==0 else v,0 if a==0 else (v+4)//4,0,0] for i,(a,v,q) in enumerate(raw)]
    lane={"labels":labels,"counts":{"target_radical_groups":1},"radicalTargetsBySourceGroup":[[0]]}
    mod={"ids":[r[0] for r in labels],"prime_powers":{},"moduli":{}}
    for m,(p,k) in PP.items():
        signatures=[]
        for a,v,q in raw:
            if gcd(q,m)!=1:
                signatures.append(None)
            else:
                s=next((s for s in range(k) if a%p**(s+1)),k)
                signatures.append((s,None if s==k else v))
        unique=sorted(set(s for s in signatures if s is not None),key=lambda s:(s[0],-1 if s[1] is None else s[1]))
        classes=[-1 if s is None else unique.index(s) for s in signatures]
        admitted=lambda s,t:t[0]==k or s[0]<=t[0] and s[1] is not None and t[1] is not None and s[1]<=t[1]
        targets=[[j for j,t in enumerate(unique) if admitted(s,t)] for s in unique]
        mod["prime_powers"][str(m)]={"prime":p,"exponent":k,"classes":classes,"targets":targets}
    for m in MODULI:
        pairs=0
        for i in range(len(raw)):
            for j in range(len(raw)):
                if i==j:
                    continue
                good=True
                for q in FACTORS[m]:
                    info=mod["prime_powers"][str(q)]
                    a,b=info["classes"][i],info["classes"][j]
                    good &= a>=0 and b>=0 and b in info["targets"][a]
                pairs+=good
        mod["moduli"][str(m)]={"factors":FACTORS[m],"pairs":pairs}
    return lane,mod

def direct(lane,mod):
    labels=lane["labels"]
    rational={key:0 for key in ("causal","full","tail")}
    intersections=dict(rational)
    union=0
    for i,a in enumerate(labels):
        for j,b in enumerate(labels):
            if i==j:
                continue
            causal=b[2] is None or a[2] is not None and a[2]<=b[2]
            packet=b[5] in lane["radicalTargetsBySourceGroup"][a[4]]
            rs={"causal":causal,"full":causal or packet and a[3]>=b[3],"tail":causal or packet}
            memberships=[]
            for m in MODULI:
                yes=True
                for q in mod["moduli"][str(m)]["factors"]:
                    info=mod["prime_powers"][str(q)]
                    s,t=info["classes"][i],info["classes"][j]
                    yes &= s>=0 and t>=0 and t in info["targets"][s]
                memberships.append(yes)
            member=any(memberships)
            union+=member
            for key,value in rs.items():
                rational[key]+=value
                intersections[key]+=value and member
    return rational,union,intersections

class UnionCheckerTests(unittest.TestCase):
    def test_direct_all_pairs_oracle(self):
        lane,mod=fixture()
        result=independent_counts(lane,mod)
        rational,union,intersections=direct(lane,mod)
        self.assertEqual(result["rational"],rational)
        self.assertEqual(result["modular_union"],union)
        self.assertEqual(result["intersections"],intersections)
        self.assertEqual(result["basis_primes"],BASIS)
        self.assertTrue(verify_result(result,result))

    def test_every_result_count_and_scope_mutation_is_rejected(self):
        lane,mod=fixture()
        expected=independent_counts(lane,mod)
        for path in [("modular_union",),("cohort",),("rational","full"),("intersections","tail"),("outside","causal"),("typed_unions","full"),("per_modulus",0,"pairs"),("per_modulus",0,"outside_union"),("per_modulus",3,"projection_failures","5")]:
            bad=copy.deepcopy(expected)
            at=bad
            for key in path[:-1]:at=at[key]
            at[path[-1]]+=1
            with self.assertRaises(AssertionError):verify_result(bad,expected)
        for key,value in [("source_identity","EXACT"),("unit","distinct formulas")]:
            bad={**expected,key:value}
            with self.assertRaises(AssertionError):verify_result(bad,expected)
        bad=copy.deepcopy(expected)
        bad["per_modulus"][0]["outside_union"]=False
        with self.assertRaises(AssertionError):verify_result(bad,expected)

    def test_example_identity_modulus_and_claim_mutations_are_rejected(self):
        lane,mod=fixture()
        example={"record_id":"SUT01:union-example:A000001:A000008:2","source":1,"target":8,"witness_modulus":2,"outside":"causal class"}
        self.assertEqual(verify_examples({"examples":[example]},lane,mod),1)
        for key,value in [("target",1),("witness_modulus",7),("outside","full and tail rational unions"),("record_id","wrong")]:
            e={**example,key:value}
            with self.assertRaises(AssertionError):verify_examples({"examples":[e]},lane,mod)

    def test_wrong_predecessor_total_and_prime_projection_are_rejected(self):
        lane,mod=fixture()
        bad=copy.deepcopy(mod)
        bad["moduli"]["900"]["pairs"]+=1
        with self.assertRaises(AssertionError):independent_counts(lane,bad)
        # Delete a field incidence while keeping the higher-precision relation.
        bad=copy.deepcopy(mod)
        table=bad["prime_powers"]["2"]["targets"]
        changed=False
        for source,targets in enumerate(table):
            for target in list(targets):
                if source!=target:
                    targets.remove(target);changed=True;break
            if changed:break
        self.assertTrue(changed)
        with self.assertRaises(AssertionError):independent_counts(lane,bad)

if __name__=="__main__":
    unittest.main()
