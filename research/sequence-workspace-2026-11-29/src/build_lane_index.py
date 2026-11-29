"""SWS09 compact fixed-model four-lane membership index. Author: Komorebi P.

This adapts the pinned factorization-free Round II algorithm without importing
its executable census modules. It writes only a new result directory. All
polynomial arithmetic is exact; source identity remains CONDITIONAL.
"""
from __future__ import annotations

import argparse
import bisect
import collections
import gzip
import hashlib
import json
import math
import pathlib
import platform
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[3]
DELTA = pathlib.Path(__file__).resolve().parents[1]
PREFIX = "workspaces/continuation_09_sequence_workspace/"
MODELS = "publication/research/sequence-federation-2026-11-28/inputs/rational-models.jsonl.gz"
PINS = {
    MODELS: "6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8",
    "publication/research/sequence-federation-2026-11-28/inputs/rational-lanes4.json": "b7b9178413a842e5bedf8be3abe6b710041b99fd5e36def768ac5a83afb82b3a",
    "publication/research/sequence-federation-2026-11-28/inputs/rational-canonical.json": "9cf5a467b6ec6e31cd229988d204e457d14b1a22b5f0042f9115a0ad1755295a",
    "publication/research/sequence-federation-2026-11-28/inputs/round2-proofs.md": "9e01e10cd10e13d46ee7fdf66f6dd3a5be95ddb35620603aa9d1a33b391dfac2",
    "workspaces/Round_II/src/bridge2.py": "8142dbf1862d6ebf7176f8e9966c1d6d9ace8a72d9c51ead2d7bf685014e2de1",
    "workspaces/Komorebi_Round2_Coverage_Census_v2/src/dyadic.py": "c54706c2ddaf5c24c2d1e551dac0813ff0da78031e1dd921226ac8e96045ff2f",
    "workspaces/Komorebi_Round2_Coverage_Census_v2/src/shift_census.py": "25ee29b13768182cffa422d97da06622825e9cc604367cb7e6f8bafb2312dccf",
    "workspaces/Komorebi_Round2_Coverage_Census_v2/PROOFS.md": "cf6b03c616f3d7751b3442121d3037701625d78ccdf3f11ff2ebfef990b90cdf",
}
EXPECTED = {
    "labels": 41013, "source_mapped_groups": 10293, "target_radical_groups": 9001,
    "causal_pairs": 1359887866, "polynomial_full_pairs": 271056776,
    "polynomial_tail_pairs": 325295546, "full_union_pairs": 1419567794,
    "tail_union_pairs": 1432502749,
}
SCOPE = (
    "Ordered nonself label endpoints on 41,013 fixed aligned-local reduced rational "
    "models over Q. Union of regular causal rational multipliers and four-lane "
    "packets using all aligned source lanes, with arbitrary rational polynomial-in-"
    "lane-index forward shifts and independent target-lane reconstruction. Full "
    "index additionally imposes the source packet transient bound on the polynomial "
    "branch; eventual-tail ignores finite initial differences. Not independent "
    "same-lane causal multipliers, modular transfers, compression or universal "
    "solution-space maps. OEIS source identity remains CONDITIONAL."
)
PRIMES = (65521, 1000003, 1000033, 1000037, 1000039, 1000081, 1000099, 1000117)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return tuple(a or [0])


def primitive(a):
    a = trim(a)
    if not any(a):
        return (0,)
    content = math.gcd(*a)
    if a[0] != 0:
        content = content if a[0] > 0 else -content
    else:
        content = content if a[-1] > 0 else -content
    return tuple(c // content for c in a)


def poly_hash(a):
    return digest(encoded([str(c) for c in a]))


def mul(a, b):
    """Exact sparse product / signed Kronecker product from the pinned helper."""
    aa = [(i, c) for i, c in enumerate(a) if c]
    bb = [(i, c) for i, c in enumerate(b) if c]
    if not aa or not bb:
        return (0,)
    if len(aa) * len(bb) < 50000:
        out = [0] * (len(a) + len(b) - 1)
        for i, c in aa:
            for j, d in bb:
                out[i + j] += c * d
        return trim(out)
    width = (max(abs(c).bit_length() for c in a) +
             max(abs(c).bit_length() for c in b) +
             min(len(a), len(b)).bit_length() + 9) // 8
    base = 1 << (8 * width)

    def pack(poly):
        positive = b"".join(max(c, 0).to_bytes(width, "little") for c in poly)
        negative = b"".join(max(-c, 0).to_bytes(width, "little") for c in poly)
        return int.from_bytes(positive, "little") - int.from_bytes(negative, "little")

    product = pack(a) * pack(b)
    sign = 1 if product >= 0 else -1
    count = len(a) + len(b) - 1
    raw = abs(product).to_bytes(count * width, "little")
    carry = 0
    out = []
    for i in range(count):
        c = int.from_bytes(raw[i * width:(i + 1) * width], "little") + carry
        carry = 0
        if c >= base // 2:
            c -= base
            carry = 1
        out.append(sign * c)
    if carry:
        raise ArithmeticError("Kronecker carry bound failed")
    return trim(out)


def exact_quotient(a, b):
    """Descending integer division; Gauss applies to primitive divisors."""
    a, b = trim(a), trim(b)
    if not any(b):
        raise ZeroDivisionError("zero polynomial divisor")
    if not any(a):
        return (0,)
    if len(a) < len(b):
        return None
    if b == (1,):
        return a
    remainder = list(a)
    result = [0] * (len(a) - len(b) + 1)
    nonzero = [(i, c) for i, c in enumerate(b) if c]
    for k in range(len(result) - 1, -1, -1):
        value, rem = divmod(remainder[k + len(b) - 1], b[-1])
        if rem:
            return None
        result[k] = value
        if value:
            for i, c in nonzero:
                remainder[k + i] -= value * c
    return trim(result) if not any(remainder) else None


def gcd_certificate(a, b):
    """Exact SymPy candidate, exact division, good-prime coprimality witness."""
    from sympy.polys.domains import ZZ
    from sympy.polys.euclidtools import dup_gcd
    from sympy.polys.galoistools import gf_gcd
    a, b = trim(a), trim(b)
    if not any(b):
        g = primitive(a)
    elif not any(a):
        g = primitive(b)
    elif len(a) == 1 or len(b) == 1:
        g = (1,)
    else:
        g = primitive(tuple(reversed(dup_gcd(list(reversed(a)), list(reversed(b)), ZZ))))
    x, y = exact_quotient(a, g), exact_quotient(b, g)
    if x is None or y is None:
        raise ArithmeticError("GCD candidate does not divide exactly")
    if (len(x) == 1 and x[0]) or (len(y) == 1 and y[0]):
        return g, None
    for prime in PRIMES:
        if x[-1] % prime and y[-1] % prime:
            gx = [c % prime for c in reversed(x)]
            gy = [c % prime for c in reversed(y)]
            if len(gf_gcd(gx, gy, prime, ZZ)) == 1:
                return g, prime
    raise ArithmeticError("No good-prime GCD certificate within the declared prime bank")


def mapped_with_certificate(q):
    q = primitive(q)
    if q[0] == 0:
        raise ValueError("packet denominator must be regular at zero")
    even, odd = trim(q[::2]), trim(q[1::2])
    g, prime = gcd_certificate(even, odd)
    product = mul(q, tuple(c * (-1 if i % 2 else 1) for i, c in enumerate(q)))
    if any(product[1::2]):
        raise ArithmeticError("parity product is not even")
    quotient = exact_quotient(product[::2], g)
    if quotient is None:
        raise ArithmeticError("packet parity quotient is not exact")
    return primitive(quotient), {"gcd": [str(c) for c in g], "coprime_prime": prime}


def radical_with_certificate(q):
    q = primitive(q)
    derivative = trim([i * c for i, c in enumerate(q) if i])
    g, prime = gcd_certificate(q, derivative)
    quotient = exact_quotient(q, g)
    if quotient is None:
        raise ArithmeticError("radical quotient is not exact")
    return primitive(quotient), {"gcd": [str(c) for c in g], "coprime_prime": prime}


def at(poly, value):
    result = 0
    for coefficient in reversed(poly):
        result = result * value + coefficient
    return abs(result)


def adjacency(sources, radicals):
    """Complete degree/evaluation sieve, then exact polynomial division."""
    values = [tuple(at(q, x) for x in (2, 3, -2, 5)) for q in radicals]
    buckets = collections.defaultdict(list)
    for i, value in enumerate(values):
        buckets[value[0]].append(i)
    keys = sorted(k for k in buckets if k)
    result, checks = [], 0
    for number, source in enumerate(sources):
        value = tuple(at(source, x) for x in (2, 3, -2, 5))
        candidates = (range(len(radicals)) if not value[0] else
                      (i for key in keys[:bisect.bisect_right(keys, value[0])]
                       if value[0] % key == 0 for i in buckets[key]))
        accepted = []
        for i in candidates:
            target, probe = radicals[i], values[i]
            if len(target) > len(source) or (len(target) == len(source) and target != source):
                continue
            if any((a != 0 if b == 0 else a % b != 0) for a, b in zip(value[1:], probe[1:])):
                continue
            checks += 1
            if exact_quotient(source, target) is not None:
                accepted.append(i)
        result.append(sorted(accepted))
        if number % 2000 == 0:
            print("source groups", number, "exact candidates", checks, flush=True)
    return result, checks


def validate_models(rows, expected_count=None):
    previous = -1
    for row in rows:
        if type(row.get("id")) is not int or row["id"] <= previous:
            raise ValueError("model IDs must be strictly increasing integers")
        previous = row["id"]
        if type(row.get("offset")) is not int:
            raise ValueError("an archived offset is missing")
        for name in ("p", "q"):
            poly = row.get(name)
            if not isinstance(poly, list) or not poly or any(type(c) is not int for c in poly):
                raise ValueError("polynomial arrays must contain exact integers")
            if tuple(poly) != trim(poly):
                raise ValueError("source polynomial is not trimmed")
        if row["q"][0] == 0:
            raise ValueError("source denominator vanishes at zero")
        if not any(row["p"]) and (row["p"] != [0] or row["q"] != [1]):
            raise ValueError("zero model must use its canonical presentation")
    if expected_count is not None and len(rows) != expected_count:
        raise ValueError("wrong model population")


def label_row(model, source_group, radical_group):
    p, q = model["p"], model["q"]
    valuation = next((i for i, c in enumerate(p) if c), None)
    transient = 0 if valuation is None else max(0, len(p) - len(q) + 1)
    return [model["id"], model["offset"], valuation, (transient + 3) // 4,
            source_group, radical_group]


def aggregate(labels, targets):
    """Count disjoint causal and polynomial-outside-causal sets by histograms."""
    source = collections.defaultdict(collections.Counter)
    target = collections.defaultdict(collections.Counter)
    valuations = collections.Counter()
    for _, _, v, h, s, t in labels:
        source[s][h, v] += 1
        target[t][h, v] += 1
        valuations[v] += 1
    causal = sum(a * b for v, a in valuations.items() for w, b in valuations.items()
                 if w is None or (v is not None and w >= v)) - len(labels)
    polynomial_full = polynomial_tail = extra_full = extra_tail = 0
    for s, group_targets in enumerate(targets):
        for t in group_targets:
            for (hs, vs), ns in source[s].items():
                for (ht, vt), nt in target[t].items():
                    amount = ns * nt
                    polynomial_tail += amount
                    if hs >= ht:
                        polynomial_full += amount
                    if vt is not None and (vs is None or vs > vt):
                        extra_tail += amount
                        if hs >= ht:
                            extra_full += amount
    return {
        "labels": len(labels), "source_mapped_groups": len(targets),
        "target_radical_groups": len(target), "causal_pairs": causal,
        "polynomial_full_pairs": polynomial_full - len(labels),
        "polynomial_tail_pairs": polynomial_tail - len(labels),
        "polynomial_full_outside_causal": extra_full,
        "polynomial_tail_outside_causal": extra_tail,
        "full_union_pairs": causal + extra_full, "tail_union_pairs": causal + extra_tail,
        "radical_incidence_edges": sum(map(len, targets)),
    }


def pinned_inputs(root=ROOT):
    result = []
    for name, expected in PINS.items():
        raw = (root / name).read_bytes()
        if digest(raw) != expected:
            raise ValueError("changed pinned input: " + name)
        result.append({"path": name, "bytes": len(raw), "sha256": expected})
    return result


def build(root=ROOT):
    started = time.monotonic()
    provenance = pinned_inputs(root)
    rows = [json.loads(line) for line in gzip.decompress((root / MODELS).read_bytes()).splitlines()]
    validate_models(rows, EXPECTED["labels"])
    if max(len(row[name]) - 1 for row in rows for name in ("p", "q")) > 19602:
        raise ValueError("input degree exceeds the declared run bound")
    if max(len(str(abs(c))) for row in rows for name in ("p", "q") for c in row[name]) > 87:
        raise ValueError("input coefficient exceeds the declared run bound")
    inputs = sorted({primitive(row["q"]) for row in rows}, key=lambda q: (len(q), q))
    mapped, bindings, transform_cache = {}, [], {}

    def transform(q):
        if q not in transform_cache:
            transform_cache[q] = mapped_with_certificate(q)
        return transform_cache[q]

    for number, q in enumerate(inputs):
        q2, first = transform(q)
        q4, second = transform(q2)
        mapped[q] = q4
        bindings.append({"input_q_sha256": poly_hash(q), "q2": [str(c) for c in q2],
                         "first": first, "second": second})
        if number % 2000 == 0:
            print("mapped denominators", number, "elapsed", round(time.monotonic() - started, 3), flush=True)
    source_polys = sorted(set(mapped.values()), key=lambda q: (len(q), q))
    source_ids = {q: i for i, q in enumerate(source_polys)}
    radical_info = [radical_with_certificate(q) for q in source_polys]
    radical_polys = sorted({q for q, _ in radical_info}, key=lambda q: (len(q), q))
    radical_ids = {q: i for i, q in enumerate(radical_polys)}
    source_radical = [radical_ids[q] for q, _ in radical_info]
    for binding, q in zip(bindings, inputs, strict=True):
        binding["source_group"] = source_ids[mapped[q]]
    labels = []
    for model in rows:
        sid = source_ids[mapped[primitive(model["q"])]]
        labels.append(label_row(model, sid, source_radical[sid]))
    targets, candidates = adjacency(source_polys, radical_polys)
    counts = aggregate(labels, targets)
    for key, value in EXPECTED.items():
        if counts[key] != value:
            raise AssertionError(f"archived count mismatch {key}: {counts[key]} != {value}")
    index = {"schema": 1, "author": "Komorebi P.", "record_id": "SWS09:four-lane-index:v1", "source_identity": "CONDITIONAL",
             "scope": SCOPE, "source_models_sha256": PINS[MODELS],
             "label_columns": ["id", "offset", "valuation_or_null", "h4", "sourceMappedGroup", "targetRadicalGroup"],
             "counts": counts, "labels": labels, "radicalTargetsBySourceGroup": targets}
    audit = {"schema": 1, "author": "Komorebi P.", "record_id": "SWS09:four-lane-audit:v1",
             "scope": SCOPE, "source_identity": "CONDITIONAL", "source_provenance": provenance,
             "normalization": "Ascending powers; primitive integer Q with positive constant. Input P/Q is the pinned reduced aligned-local model. h4=ceil(max(0,deg(P)-deg(Q)+1)/4), zero h4=0.",
             "gcd_certificate": "Exact quotient identities and a prime preserving quotient degrees where the two quotients have modular gcd 1; a nonzero constant quotient needs no prime.",
             "sourceGroups": [{"id": i, "q4": [str(c) for c in q], "sha256": poly_hash(q),
                               "radical_group": source_radical[i], "radical_gcd": radical_info[i][1]}
                              for i, q in enumerate(source_polys)],
             "radicalGroups": [{"id": i, "polynomial": [str(c) for c in q], "sha256": poly_hash(q)}
                               for i, q in enumerate(radical_polys)],
             "denominatorBindings": bindings, "unique_input_denominators": len(inputs),
             "exact_divisibility_candidates": candidates, "counts": counts,
             "non_claims": ["No new OEIS labels or source identity proofs", "No modular membership", "No minimum-cost compression or operator synthesis", "No independent human referee or Lean verification"],
             "elapsed_seconds": time.monotonic() - started}
    return index, audit


def contract():
    import sympy
    artifacts = list(PINS) + [PREFIX + "src/build_lane_index.py", PREFIX + "src/verify_lane_index.py", PREFIX + "tests/test_lane_index.py"]
    return {"claim_id": "SWS09-four-lane-index-v1",
            "mathematics": {"assertion_tested": "Exact compact group incidence for all 41,013 pinned aligned-local models; independent certificate, edge completeness, label binding and histogram union checks; deterministic unit tests and rejected mutations.",
                            "coefficient_domain": "Q[x] and Q[[x]], exact integer polynomial arithmetic",
                            "conventions": SCOPE,
                            "inputs": ["All 41,013 pinned reduced rational endpoint models", "Pinned Round II four-lane theorem and factorization-free helpers"],
                            "bounds": {"labels": 41013, "unique_q": 12958, "input_degree_max": 19602, "input_coefficient_decimal_digits_max": 87, "lanes": 4, "wall_seconds": 180},
                            "non_claims": ["Not an all-pairs row expansion", "No new coverage", "Source identity remains CONDITIONAL", "No modular claim, historical novelty, universal solution-space transfer, independent human referee or Lean"]},
            "execution_artifacts": artifacts,
            "software": [{"name": "Python", "version": platform.python_version()}, {"name": "SymPy", "version": sympy.__version__}],
            "randomness": {"used": False, "generator": "", "seed": None}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", help="new project-relative directory below this delta's results/")
    parser.add_argument("--print-contract", action="store_true")
    args = parser.parse_args()
    if args.print_contract:
        print(json.dumps(contract(), indent=2))
        return
    if not args.output or pathlib.Path(args.output).is_absolute():
        parser.error("--output must be project-relative")
    output = (ROOT / args.output).resolve()
    if not output.is_relative_to(DELTA / "results"):
        parser.error("output must be below the isolated delta results directory")
    names = ["lane-index.json", "lane-index.json.gz", "lane-index-audit.json", "lane-index-audit.json.gz", "summary.json", "verification.json", "unit-tests.json"]
    if any((output / name).exists() for name in names):
        parser.error("refusing to overwrite an existing lane-index result")
    output.mkdir(parents=True, exist_ok=True)
    import unittest
    test_suite = unittest.defaultTestLoader.discover(str(DELTA / "tests"), pattern="test_lane_index.py")
    tested = unittest.TextTestRunner(verbosity=2).run(test_suite)
    (output / "unit-tests.json").write_bytes(encoded({"methods": tested.testsRun, "failures": len(tested.failures), "errors": len(tested.errors), "successful": tested.wasSuccessful()}))
    if not tested.wasSuccessful():
        raise AssertionError("lane-index unit tests failed")
    index, audit = build()
    sizes = {}
    for name, value in [("lane-index.json", index), ("lane-index-audit.json", audit)]:
        raw = encoded(value)
        (output / name).write_bytes(raw)
        packed = gzip.compress(raw, mtime=0)
        (output / (name + ".gz")).write_bytes(packed)
        sizes[name] = {"bytes": len(raw), "sha256": digest(raw), "gzip_bytes": len(packed), "gzip_sha256": digest(packed)}
    import verify_lane_index
    verification = verify_lane_index.verify(ROOT / MODELS, output / "lane-index.json", output / "lane-index-audit.json")
    (output / "verification.json").write_bytes(encoded(verification))
    pinned_inputs()
    summary = {"record_id": "SWS09:lane-export-run:v1", "outcome": "implementation and finite assertion verified in the stated range", "counts": index["counts"], "files": sizes, "verification": verification, "source_identity": "CONDITIONAL", "input_hashes_unchanged": True}
    (output / "summary.json").write_bytes(encoded(summary))
    print(json.dumps(summary, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
