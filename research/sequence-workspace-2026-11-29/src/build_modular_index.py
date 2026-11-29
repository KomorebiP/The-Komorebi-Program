"""Compact exact CU2 modular membership index. Author: Komorebi P.

The archived signature/admissible functions are imported, never run as scripts.
No ordered label-pair expansion is performed. Source identity is CONDITIONAL.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import importlib.util
import json
from math import gcd
from pathlib import Path
import platform
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
DELTA = "workspaces/continuation_09_sequence_workspace"
MODEL_PATH = "workspaces/continuation_05_sequence_hub/inputs/rational-models.jsonl.gz"
INVENTORY_PATH = "workspaces/continuation_05_sequence_hub/data/inventory.json"
PINS = {
    MODEL_PATH: "6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8",
    INVENTORY_PATH: "661eef2b936ca1698d1fadc9cf1ac1f23253613f26e88c46913b331f6ac0fc23",
    "workspaces/congruential_v2/src/core.py": "128cb828262ab8dc178da0d159afcbe96993e8d27ca14780d166175c9a9ade05",
    "workspaces/congruential_v2/src/census.py": "6bae4f986c2899a15f9a876d3f69133a938579557ed2d63a548745c38e12d532",
}
PRIME_POWERS = {2:(2,1),3:(3,1),4:(2,2),5:(5,1),7:(7,1),8:(2,3),9:(3,2),16:(2,4),25:(5,2),27:(3,3)}
FACTORS = {m:[m] for m in PRIME_POWERS}
FACTORS.update({6:[2,3],12:[4,3],30:[2,3,5],72:[8,9],432:[16,27],900:[4,9,25]})
FACTORS = dict(sorted(FACTORS.items()))
DOMAIN = "regular rational series over Z/mZ; unit endpoint denominator constants; aligned local index zero"
SCOPE = "ordered nonself label endpoint pairs; unrestricted regular rational causal multiplier; source binding CONDITIONAL"

def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def archived_functions():
    def load(name, path):
        spec = importlib.util.spec_from_file_location(name, path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module
    core = load("uws01_archived_core", ROOT/"workspaces/congruential_v2/src/core.py")
    previous = sys.modules.get("core")
    sys.modules["core"] = core
    try:
        census = load("uws01_archived_census", ROOT/"workspaces/congruential_v2/src/census.py")
    finally:
        if previous is None:
            sys.modules.pop("core", None)
        else:
            sys.modules["core"] = previous
    return census.signature, census.admissible

def valuation(P):
    return next((i for i, c in enumerate(P) if c), None)

def load_inputs():
    for name, expected in PINS.items():
        assert digest(ROOT/name) == expected, ("pinned input mismatch", name)
    with gzip.open(ROOT/MODEL_PATH, "rt", encoding="utf-8") as stream:
        rows = [json.loads(line) for line in stream]
    rows.sort(key=lambda r:r["id"])
    assert len(rows) == 41013 and len({r["id"] for r in rows}) == 41013
    inventory = json.loads((ROOT/INVENTORY_PATH).read_text(encoding="utf-8"))
    assert inventory["cohort_labels"] == 41013
    return rows, inventory

def class_masks(classes, count):
    masks = [0]*count
    for i, c in enumerate(classes):
        if c >= 0:
            masks[c] |= 1 << i
    return masks

def source_recount(index, rows):
    """Count by source joint class; exact intersections are Python integer bitsets."""
    n = len(rows)
    values = [valuation(r["p"]) for r in rows]
    vmasks = defaultdict(int)
    for i, v in enumerate(values):
        vmasks[v] |= 1 << i
    suffix = {None:vmasks[None]}
    running = vmasks[None]
    for v in sorted((v for v in vmasks if v is not None), reverse=True):
        running |= vmasks[v]
        suffix[v] = running
    targets = {}
    for m, component in index["prime_powers"].items():
        masks = class_masks(component["classes"], len(component["targets"]))
        targets[m] = [sum(masks[j] for j in allowed) for allowed in component["targets"]]
    totals = {}
    for m, components in FACTORS.items():
        keys = [str(q) for q in components]
        joint = Counter()
        joint_values = Counter()
        eligible_mask = 0
        excluded = []
        for i, row in enumerate(rows):
            cs = tuple(index["prime_powers"][q]["classes"][i] for q in keys)
            if min(cs) < 0:
                excluded.append(row["id"])
                continue
            eligible_mask |= 1 << i
            joint[cs] += 1
            joint_values[(cs, values[i])] += 1
        admitted = {}
        total = intersection = 0
        for cs, count in joint.items():
            mask = eligible_mask
            for q, c in zip(keys, cs):
                mask &= targets[q][c]
            admitted[cs] = mask
            total += count*mask.bit_count()
        for (cs, v), count in joint_values.items():
            intersection += count*(admitted[cs] & suffix[v]).bit_count()
        eligible = eligible_mask.bit_count()
        totals[str(m)] = {"factors":components,"eligible":eligible,"pairs":total-eligible,
            "overlap_with_rational_causal":intersection-eligible,
            "outside_rational_causal":total-intersection,"excluded_ids":excluded}
    return totals

def build(rows, expected=None, progress=False):
    signature, admissible = archived_functions()
    index = {"schema":1,"author":"Komorebi P.","namespace":"UWS-01", "source_identity":"CONDITIONAL",
        "domain":DOMAIN,"scope":SCOPE,"ids":[r["id"] for r in rows],"prime_powers":{},"moduli":{}}
    audit = {"schema":1,"author":"Komorebi P.","source_identity":"CONDITIONAL","domain":DOMAIN,
        "scope":SCOPE,"source_sha256":PINS[MODEL_PATH],"prime_powers":{}}
    numerators = [tuple(r["p"]) for r in rows]
    for m, (p,k) in PRIME_POWERS.items():
        started = time.monotonic()
        cache = {}
        bindings = []
        for row, P in zip(rows, numerators):
            if row["q"][0] % p == 0:
                bindings.append(None)
                continue
            if P not in cache:
                cache[P] = signature(P,p,k)
            bindings.append(cache[P])
        signatures = sorted(set(a for a in bindings if a is not None))
        ids = {a:i for i,a in enumerate(signatures)}
        classes = [-1 if a is None else ids[a] for a in bindings]
        counts = Counter(classes)
        adjacency = [[j for j,b in enumerate(signatures) if admissible(a,b,p,k)] for a in signatures]
        index["prime_powers"][str(m)] = {"prime":p,"exponent":k,"classes":classes,"targets":adjacency}
        audit["prime_powers"][str(m)] = {"classes":[{"content":a[0],"W":list(a[1]),"labels":counts[i]} for i,a in enumerate(signatures)],
            "excluded_ids":[r["id"] for r,c in zip(rows,classes) if c < 0]}
        if progress:
            print(json.dumps({"modulus":m,"classes":len(signatures),"class_edges":sum(map(len,adjacency)),"seconds":round(time.monotonic()-started,3)}), flush=True)
    index["moduli"] = source_recount(index, rows)
    if expected is not None:
        compare_expected(index["moduli"], expected)
    return index, audit

def compare_expected(actual, inventory):
    expected = {str(r["modulus"]):r for r in inventory["modular"]}
    assert set(actual) == set(expected) == {str(m) for m in FACTORS}
    for m, result in actual.items():
        for key in ("eligible","pairs","overlap_with_rational_causal","outside_rational_causal"):
            assert result[key] == expected[m][key], (m,key,result[key],expected[m][key])
        assert result["pairs"] == result["overlap_with_rational_causal"]+result["outside_rational_causal"]
        assert result["excluded_ids"] == ([114969] if int(m)%2 == 0 else [])
    assert tuple(actual["900"][k] for k in ("pairs","overlap_with_rational_causal","outside_rational_causal")) == (984131333,984104292,27041)

def contract():
    artifacts = [f"{DELTA}/src/build_modular_index.py",f"{DELTA}/src/verify_modular_index.py",f"{DELTA}/tests/test_modular_index.py",*PINS]
    return {"claim_id":"UWS-01-modular-membership-index", "mathematics":{
        "assertion_tested":"Every one of 41013 pinned rational labels is assigned to its exact CU2 principal-ideal class or guarded exclusion at ten prime powers; all class incidences and six CRT intersections reproduce all sixteen archived eligible, ordered nonself pair, rational-causal intersection and outside counts.",
        "coefficient_domain":"Z/p^kZ and six specified CRT products; exact integer arithmetic",
        "conventions":DOMAIN+"; "+SCOPE+"; ascending polynomial coefficients; sorted numeric label IDs; -1 is an excluded class",
        "inputs":[MODEL_PATH,INVENTORY_PATH,"CU1-T05 and CU2-T01-T02; archived exact signature/admissible functions"],
        "bounds":{"labels":41013,"prime_powers":10,"moduli":16,"wall_seconds":180,"log_bytes":1048576,"materialized_label_pairs":0},
        "non_claims":["No new OEIS source identities or coverage","No exact integer equality inferred from modular membership","No bounded-cost or minimum multiplier assertion","No universal singular recurrence-space transfer completeness","No Lean verification"]},
        "execution_artifacts":artifacts,"software":[{"name":"Python","version":platform.python_version()}],
        "randomness":{"used":False,"generator":"","seed":None}}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out")
    parser.add_argument("--emit-contract")
    args = parser.parse_args()
    if args.emit_contract:
        path = ROOT/args.emit_contract
        path.resolve().relative_to((ROOT/DELTA).resolve())
        assert not path.exists(), "contract already exists"
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(json.dumps(contract(),indent=2)+"\n",encoding="utf-8")
        return
    if not args.out:
        parser.error("--out is required")
    out = ROOT/args.out
    out.resolve().relative_to((ROOT/DELTA/"results").resolve())
    names = ["modular-membership-index.json","modular-membership-audit.json","modular-index-summary.json","modular-index-verification.json"]
    assert not any((out/name).exists() for name in names), "refusing to overwrite results"
    out.mkdir(parents=True,exist_ok=True)
    started = time.monotonic()
    rows, inventory = load_inputs()
    index, audit = build(rows,inventory,progress=True)
    from verify_modular_index import verify
    verification = verify(index,audit,rows,inventory)
    for name, payload in [(names[0],index),(names[1],audit),(names[3],verification)]:
        (out/name).write_text(json.dumps(payload,separators=(",",":"))+"\n",encoding="utf-8")
    summary = {"schema":1,"status":"completed","author":"Komorebi P.","source_identity":"CONDITIONAL",
        "labels":len(rows),"moduli":16,"prime_powers":10,"materialized_label_pairs":0,
        "class_edges":sum(sum(map(len,c["targets"])) for c in index["prime_powers"].values()),
        "seconds":time.monotonic()-started,"python":platform.python_version(),"inputs":PINS,
        "outputs":{name:{"bytes":(out/name).stat().st_size,"sha256":digest(out/name)} for name in (names[0],names[1],names[3])},
        "counts":index["moduli"],"verification":verification}
    (out/names[2]).write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
    print(json.dumps({"status":"completed","seconds":summary["seconds"],"outputs":summary["outputs"],"verification":verification}),flush=True)

if __name__ == "__main__":
    main()
