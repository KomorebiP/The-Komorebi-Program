"""SUT-01 independent incoming-incidence modular-union checker. Komorebi P.

No producer import. Frozen predecessor predicates are checked by their hashes;
this checker does not replace the predecessor algebra or source-binding audit.
"""
from __future__ import annotations
import argparse
from collections import defaultdict
import hashlib
import json
from math import prod
from pathlib import Path
import time

PINS={
    "lane-index.json":"2469c06edbd5bc8a88607cb27e42690a32a70421cff51fd35933a380a5c4b2c7",
    "modular-membership-index.json":"698f95338382fef1c9f5682f9d3b2ba5f8478f8c66b083aca95051f79ce503d5",
    "sov01-scope-overlaps.json":"5779f7e1c90b71af78a4b44f309c5fe67ff0145a360280e8d7f06a285dbdc821",
}
MODULI=[2,3,4,5,6,7,8,9,12,16,25,27,30,72,432,900]
BASIS=[2,3,5,7]
MODEL_SHA="6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8"
UNIT="ordered nonself model-label endpoint pairs"
PROJECTION_PROOF=(
    "If p divides m, reduce a regular rational witness N/D and its polynomial "
    "cross-product identity modulo p. Endpoint denominator constants and D(0) "
    "remain units. Thus M_m is contained in M_p on the same label universe, "
    "including guarded exclusions and zero endpoints. Every declared modulus "
    "has a prime divisor in {2,3,5,7}, and these four prime scopes themselves "
    "occur among the sixteen, so their union equals the union of all sixteen."
)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def load_inputs(folder):
    objects=[]
    for name,pin in PINS.items():
        raw=(Path(folder)/name).read_bytes()
        if digest(raw)!=pin:
            raise ValueError("changed frozen input: "+name)
        objects.append(json.loads(raw))
    lane,mod,sov=objects
    assert lane["source_models_sha256"]==MODEL_SHA
    assert len(mod["ids"])==sov["cohort"]==41013
    assert lane["source_identity"]==mod["source_identity"]==sov["source_identity"]=="CONDITIONAL"
    assert sov["unit"]==UNIT
    assert sorted(map(int,mod["moduli"]))==MODULI
    return lane,mod,sov

def group_masks(values):
    masks=defaultdict(int)
    for i,value in enumerate(values):
        masks[value]|=1<<i
    return masks

def mask_union(values):
    answer=0
    for value in values:
        answer |= value
    return answer

def incoming_tables(lane,mod):
    """Transpose relations before any endpoint union or overlap is counted."""
    labels=lane["labels"]
    assert [row[0] for row in labels]==mod["ids"]
    assert mod["ids"]==sorted(set(mod["ids"]))
    n=len(labels)
    source_groups=group_masks(row[4] for row in labels)
    radicals=lane.get("counts",{}).get("target_radical_groups",1+max(row[5] for row in labels))
    packet=[0]*radicals
    for source,targets in enumerate(lane["radicalTargetsBySourceGroup"]):
        assert targets==sorted(set(targets))
        for target in targets:
            assert 0<=target<radicals
            packet[target] |= source_groups.get(source,0)
    components={}
    for modulus,info in mod["prime_powers"].items():
        assert len(info["classes"])==n
        assert info["prime"] in BASIS and info["prime"]**info["exponent"]==int(modulus)
        groups=group_masks(info["classes"])
        incoming=[0]*len(info["targets"])
        assert all(c==-1 or 0<=c<len(incoming) for c in info["classes"])
        for source,targets in enumerate(info["targets"]):
            assert targets==sorted(set(targets))
            for target in targets:
                assert 0<=target<len(incoming)
                incoming[target] |= groups.get(source,0)
        components[int(modulus)]=incoming
    return packet,components

def independent_counts(lane,mod,sov=None):
    labels=lane["labels"]
    n=len(labels)
    allbits=(1<<n)-1
    packet,components=incoming_tables(lane,mod)
    declared=sorted(map(int,mod["moduli"]))
    assert declared==MODULI
    factors={m:mod["moduli"][str(m)]["factors"] for m in declared}
    prime_divisors={}
    for m,fs in factors.items():
        assert fs and len(fs)==len(set(fs)) and prod(fs)==m
        ps=[mod["prime_powers"][str(q)]["prime"] for q in fs]
        assert len(ps)==len(set(ps))
        prime_divisors[m]=sorted(ps)
    valuations=group_masks(row[2] for row in labels)
    heights=group_masks(row[3] for row in labels)
    causal_sources={v:allbits if v is None else mask_union(bits for w,bits in valuations.items() if w is not None and w<=v) for v in valuations}
    full_height={h:mask_union(bits for k,bits in heights.items() if k>=h) for h in heights}
    rational={key:0 for key in ("causal","full","tail")}
    intersections=dict(rational)
    modular_union=0
    per_modulus={m:{"modulus":m,"pairs":0,"outside_union":0,"projection_failures":{str(p):0 for p in prime_divisors[m]}} for m in declared}
    per_intersection={m:dict(rational) for m in declared}
    cache={m:{} for m in declared}
    universe=range(n)
    for target in universe:
        _,_,v,h,_,radical=labels[target]
        c=causal_sources[v]
        rs={"causal":c,"full":c|(packet[radical]&full_height[h]),"tail":c|packet[radical]}
        masks={}
        for m in declared:
            signature=tuple(mod["prime_powers"][str(q)]["classes"][target] for q in factors[m])
            if signature not in cache[m]:
                mask=allbits
                for q,k in zip(factors[m],signature):
                    mask &= components[q][k] if k>=0 else 0
                cache[m][signature]=mask
            masks[m]=cache[m][signature]
        full_union=mask_union(masks.values())
        prime_union=mask_union(masks[p] for p in BASIS)
        # Check the exact relation before removing the target's diagonal.
        assert full_union==prime_union,("prime-union reduction",labels[target][0])
        nonself=allbits^(1<<target)
        full_union &= nonself
        modular_union += full_union.bit_count()
        for key,bits in rs.items():
            rational[key] += (bits&nonself).bit_count()
            intersections[key] += (bits&full_union).bit_count()
        for m in declared:
            bits=masks[m]&nonself
            row=per_modulus[m]
            row["pairs"] += bits.bit_count()
            row["outside_union"] += (bits&~full_union).bit_count()
            for p in prime_divisors[m]:
                # Nonzero would be an implementation/index contradiction, not
                # a mathematical counterexample to reduction of a valid witness.
                row["projection_failures"][str(p)] += (bits&~masks[p]).bit_count()
            for key,r in rs.items():
                per_intersection[m][key] += (bits&r).bit_count()
    assert rational["causal"]<=rational["full"]<=rational["tail"]
    assert intersections["causal"]<=intersections["full"]<=intersections["tail"]<=modular_union
    for m,row in per_modulus.items():
        assert row["pairs"]==mod["moduli"][str(m)]["pairs"],("predecessor pair total",m)
        assert row["outside_union"]==0 and not any(row["projection_failures"].values()),("projection",m,row)
    if sov is not None:
        assert sov["cohort"]==n and rational==sov["rational"]
        expected={r["modulus"]:r for r in sov["moduli"]}
        assert set(expected)==set(declared)
        for m,row in per_modulus.items():
            assert row["pairs"]==expected[m]["modular"]
            for key,value in per_intersection[m].items():
                assert value==expected[m][key+"_intersection"],("SOV intersection",m,key)
    return {"cohort":n,"moduli":declared,"basis_primes":BASIS,"rational":rational,
        "modular_union":modular_union,"intersections":intersections,
        "outside":{key:modular_union-value for key,value in intersections.items()},
        "typed_unions":{key:rational[key]+modular_union-value for key,value in intersections.items()},
        "per_modulus":[per_modulus[m] for m in declared]}

def verify_result(result,expected):
    """Check every required count and field, tolerating harmless provenance keys."""
    def identical(actual,wanted,path):
        assert type(actual) is type(wanted),("union result type",path)
        if isinstance(wanted,dict):
            assert actual.keys()==wanted.keys(),("union result keys",path)
            for key,value in wanted.items():identical(actual[key],value,path+(key,))
        elif isinstance(wanted,list):
            assert len(actual)==len(wanted),("union result length",path)
            for i,(a,w) in enumerate(zip(actual,wanted)):identical(a,w,path+(i,))
        else:
            assert actual==wanted,("union result value",path)
    for key,value in expected.items():
        assert key in result,("union result missing",key)
        identical(result[key],value,(key,))
    if "source_identity" in result:
        assert result["source_identity"]=="CONDITIONAL"
    if "unit" in result:
        assert result["unit"]==UNIT
    if "universe" in result:
        assert type(result["universe"]) is int and result["universe"]==expected["cohort"]*(expected["cohort"]-1)
    return True

def verify_examples(result,lane,mod):
    labels=lane["labels"]
    lookup={row[0]:i for i,row in enumerate(labels)}
    examples=result.get("examples",[])
    assert isinstance(examples,list)
    scopes={"causal class":["causal"],"full rational union":["full"],"tail rational union":["tail"],"full and tail rational unions":["full","tail"]}
    for e in examples:
        a,b,m=e["source"],e["target"],e["witness_modulus"]
        assert type(a) is type(b) is type(m) is int
        assert a in lookup and b in lookup and a!=b and m in MODULI
        assert e["record_id"]=="SUT01:union-example:A%06d:A%06d:%d"%(a,b,m)
        source,target=labels[lookup[a]],labels[lookup[b]]
        for q in mod["moduli"][str(m)]["factors"]:
            info=mod["prime_powers"][str(q)]
            sc,tc=info["classes"][lookup[a]],info["classes"][lookup[b]]
            assert sc>=0 and tc>=0 and tc in info["targets"][sc]
        c=target[2] is None or source[2] is not None and source[2]<=target[2]
        p=target[5] in lane["radicalTargetsBySourceGroup"][source[4]]
        membership={"causal":c,"full":c or p and source[3]>=target[3],"tail":c or p}
        assert e["outside"] in scopes and all(not membership[k] for k in scopes[e["outside"]])
    return len(examples)

def check(folder,result):
    lane,mod,sov=load_inputs(folder)
    started=time.monotonic()
    expected=independent_counts(lane,mod,sov)
    verify_result(result,expected)
    examples=verify_examples(result,lane,mod)
    assert expected["rational"]=={"causal":1359887866,"full":1419567794,"tail":1432502749}
    return {"record_id":"SUT01:independent-union-check:v1","author":"Komorebi P.","status":"PASS",
        "source_identity":"CONDITIONAL","unit":UNIT,"cohort":expected["cohort"],"moduli":len(MODULI),
        "basis_primes":BASIS,"input_sha256":PINS,"counts":expected,
        "examples_checked":examples,
        "method":"independent transposed incoming class incidences; target masks; OR all sixteen and OR four primes before diagonal removal; SOV per-modulus overlap checks",
        "projection_argument":PROJECTION_PROOF,
        "non_claims":["Not an exact rational/integer operator union","No new OEIS identities, coverage or unique-formula total","No universal solution-space transfer or compression optimum","No formal-kernel or external verification"],
        "elapsed_seconds":round(time.monotonic()-started,3)}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs",type=Path,required=True)
    parser.add_argument("--result",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    raw=args.result.read_bytes()
    report=check(args.inputs,json.loads(raw))
    report["result_sha256"]=digest(raw)
    # Write a receipt only after an actual supplied result has passed every check.
    if args.output.exists():
        raise FileExistsError("refusing to overwrite an earlier check")
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"status":report["status"],"counts":report["counts"],"elapsed_seconds":report["elapsed_seconds"]}))

if __name__=="__main__":
    main()
