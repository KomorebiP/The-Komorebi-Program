"""Independent monic-division and target-oriented index checker. Komorebi P.

Does not import archived polynomial routines, Hensel, or admissible().
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
import gzip
import json
from math import gcd
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
PP={2:(2,1),3:(3,1),4:(2,2),5:(5,1),7:(7,1),8:(2,3),9:(3,2),16:(2,4),25:(5,2),27:(3,3)}
FACTORS={m:[m] for m in PP}
FACTORS.update({6:[2,3],12:[4,3],30:[2,3,5],72:[8,9],432:[16,27],900:[4,9,25]})

def normalized(values,m):
    a=[int(v)%m for v in values]
    while len(a)>1 and a[-1]==0:
        a.pop()
    return a or [0]

def monic_division(P,W,m):
    """Separate monic division; no inverse of a nonunit is used."""
    a=normalized(P,m)
    w=normalized(W,m)
    assert w[-1]==1
    q=[0]*max(1,len(a)-len(w)+1)
    while a!=[0] and len(a)>=len(w):
        j=len(a)-len(w)
        q[j]=a[-1]
        for i in range(len(w)):
            a[i+j]=(a[i+j]-q[j]*w[i])%m
        while len(a)>1 and a[-1]==0:
            a.pop()
    return normalized(q,m),a

def label_valuation(P):
    for i,c in enumerate(P):
        if c:
            return i
    return None

def validate_assignment(P,cls,p,k):
    M=p**k
    a=normalized(P,M)
    s=0
    while s<k and all(c%p**(s+1)==0 for c in a):
        s+=1
    assert cls["content"]==s
    w=cls["W"]
    if s==k:
        assert a==[0] and w==[]
        return
    assert w and w[-1]==1
    assert normalized(w,p)==[0]*(len(w)-1)+[1]
    h=p**(k-s)
    u,r=monic_division([c//p**s for c in a],w,h)
    assert r==[0] and u[0]%p!=0

def incidence(source,target,p,k):
    s=source["content"]
    t=target["content"]
    if t==k:
        return True
    if s>t:
        return False
    W=source["W"]
    V=target["W"]
    if len(W)>len(V):
        return False
    return monic_division(V,W,p**(k-t))[1]==[0]

def target_recount(index,rows):
    """Reverse the builder's summation: group targets and intersect source masks."""
    n=len(rows)
    valuations=[label_valuation(r["p"]) for r in rows]
    exact=defaultdict(int)
    for i,v in enumerate(valuations):
        exact[v]|=1<<i
    prefix={None:(1<<n)-1}
    running=0
    for v in sorted(v for v in exact if v is not None):
        running|=exact[v]
        prefix[v]=running
    sources={}
    for m,component in index["prime_powers"].items():
        masks=[0]*len(component["targets"])
        for i,c in enumerate(component["classes"]):
            if c>=0:
                masks[c]|=1<<i
        reverse=[0]*len(masks)
        for s,allowed in enumerate(component["targets"]):
            for t in allowed:
                reverse[t]|=masks[s]
        sources[m]=reverse
    result={}
    for modulus,components in sorted(FACTORS.items()):
        keys=list(map(str,components))
        eligible=0
        target_groups=Counter()
        excluded=[]
        for i,row in enumerate(rows):
            cs=tuple(index["prime_powers"][q]["classes"][i] for q in keys)
            if -1 in cs:
                excluded.append(row["id"])
            else:
                eligible|=1<<i
                target_groups[(cs,valuations[i])]+=1
        all_pairs=intersection=0
        for (cs,v),count in target_groups.items():
            admitted_sources=eligible
            for q,c in zip(keys,cs):
                admitted_sources &= sources[q][c]
            all_pairs+=count*admitted_sources.bit_count()
            intersection+=count*(admitted_sources & prefix[v]).bit_count()
        size=eligible.bit_count()
        result[str(modulus)]={"factors":components,"eligible":size,"pairs":all_pairs-size,
            "overlap_with_rational_causal":intersection-size,"outside_rational_causal":all_pairs-intersection,"excluded_ids":excluded}
    return result

def verify(index,audit,rows,inventory=None):
    assert index["schema"]==audit["schema"]==1
    assert index["source_identity"]==audit["source_identity"]=="CONDITIONAL"
    ids=[r["id"] for r in rows]
    assert ids==sorted(set(ids)) and index["ids"]==ids
    assert set(index["prime_powers"])==set(audit["prime_powers"])==set(map(str,PP))
    assignments=pairs=edges=0
    for modulus,(p,k) in PP.items():
        m=str(modulus)
        component=index["prime_powers"][m]
        companion=audit["prime_powers"][m]
        assert (component["prime"],component["exponent"])==(p,k)
        classes=companion["classes"]
        assert len(component["classes"])==len(rows) and len(component["targets"])==len(classes)
        counts=Counter()
        excluded=[]
        checked=set()
        for row,c in zip(rows,component["classes"]):
            if gcd(row["q"][0],modulus)!=1:
                assert c==-1
                excluded.append(row["id"])
                continue
            assert isinstance(c,int) and 0<=c<len(classes)
            counts[c]+=1
            key=(tuple(row["p"]),c)
            if key not in checked:
                validate_assignment(row["p"],classes[c],p,k)
                checked.add(key)
            assignments+=1
        assert excluded==companion["excluded_ids"]
        assert len(counts)==len(classes) and all(counts[i]==c["labels"] and c["labels"]>0 for i,c in enumerate(classes))
        for i,source in enumerate(classes):
            allowed=component["targets"][i]
            assert allowed==sorted(set(allowed)) and all(isinstance(c,int) and 0<=c<len(classes) for c in allowed)
            actual=set(allowed)
            for j,target in enumerate(classes):
                assert (j in actual)==incidence(source,target,p,k),(modulus,i,j)
                pairs+=1
            edges+=len(allowed)
    counts=target_recount(index,rows)
    assert counts==index["moduli"]
    if inventory is not None:
        expected={str(r["modulus"]):r for r in inventory["modular"]}
        assert set(expected)==set(counts)
        for m,result in counts.items():
            for key in ("eligible","pairs","overlap_with_rational_causal","outside_rational_causal"):
                assert result[key]==expected[m][key],(m,key)
            assert result["excluded_ids"]==([114969] if int(m)%2==0 else [])
    return {"status":"PASS","eligible_label_prime_power_assignments":assignments,"class_incidence_decisions":pairs,"class_edges":edges,
        "moduli_recounted":len(counts),"method":"independent monic-division class certificates; every class edge and omission; target-oriented weighted bitset counts; no Hensel replay"}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index",required=True)
    parser.add_argument("--audit",required=True)
    args=parser.parse_args()
    index=json.loads((ROOT/args.index).read_text(encoding="utf-8"))
    audit=json.loads((ROOT/args.audit).read_text(encoding="utf-8"))
    with gzip.open(ROOT/"workspaces/continuation_05_sequence_hub/inputs/rational-models.jsonl.gz","rt",encoding="utf-8") as stream:
        rows=sorted(map(json.loads,stream),key=lambda r:r["id"])
    inventory=json.loads((ROOT/"workspaces/continuation_05_sequence_hub/data/inventory.json").read_text(encoding="utf-8"))
    print(json.dumps(verify(index,audit,rows,inventory),indent=2))

if __name__=="__main__":
    main()
