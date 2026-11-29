"""Independent certificate and complete-incidence checker. Author: Komorebi P.

No producer imports, SymPy imports, floating point or executable archive imports.
Ascending constant-term division, balanced integer polynomial products and a
separate modular Euclidean checker validate the supplied algebraic certificates.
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
import re
import time

MODEL_SHA256 = "6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8"
PRIMES = {65521, 1000003, 1000033, 1000037, 1000039, 1000081, 1000099, 1000117}
EXPECTED = {"labels": 41013, "source_mapped_groups": 10293, "target_radical_groups": 9001,
            "causal_pairs": 1359887866, "polynomial_full_pairs": 271056776,
            "polynomial_tail_pairs": 325295546, "full_union_pairs": 1419567794,
            "tail_union_pairs": 1432502749}


def _trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return tuple(a or [0])


def _primitive(a):
    a = _trim(a)
    if not any(a):
        return (0,)
    scale = math.gcd(*a)
    sign = a[0] if a[0] else a[-1]
    return tuple(c // (scale if sign > 0 else -scale) for c in a)


def _poly(value):
    if not isinstance(value, list) or not value or any(not isinstance(c, str) or not re.fullmatch(r"0|-?[1-9][0-9]*", c) for c in value):
        raise ValueError("invalid decimal-string polynomial")
    out = tuple(map(int, value))
    if out != _trim(out):
        raise ValueError("untrimmed audit polynomial")
    return out


def _hash(poly):
    raw = (json.dumps([str(c) for c in poly], separators=(",", ":")) + "\n").encode()
    return hashlib.sha256(raw).hexdigest()


def _multiply(a, b):
    """Balanced base encoding, distinct from producer's byte-plane packing."""
    if not any(a) or not any(b):
        return (0,)
    bits = (max(abs(c).bit_length() for c in a) + max(abs(c).bit_length() for c in b)
            + min(len(a), len(b)).bit_length() + 2)
    base = 1 << bits
    left = sum(c << (bits * i) for i, c in enumerate(a) if c)
    right = sum(c << (bits * i) for i, c in enumerate(b) if c)
    packed = left * right
    result = []
    for _ in range(len(a) + len(b) - 1):
        digit = packed % base
        if digit >= base // 2:
            digit -= base
        result.append(digit)
        packed = (packed - digit) // base
    if packed:
        raise ArithmeticError("independent balanced product overflow")
    return _trim(result)


def _quotient(numerator, denominator):
    """Independent ascending division using the nonzero constant term."""
    numerator, denominator = _trim(numerator), _trim(denominator)
    if denominator[0] == 0:
        raise ValueError("checker division requires a nonzero constant term")
    if not any(numerator):
        return (0,)
    if len(numerator) < len(denominator):
        return None
    if len(numerator) == len(denominator):
        ratio, rem = divmod(numerator[0], denominator[0])
        return (ratio,) if not rem and tuple(c * ratio for c in denominator) == numerator else None
    remainder = list(numerator)
    out = []
    support = [(j, c) for j, c in enumerate(denominator) if c]
    for k in range(len(numerator) - len(denominator) + 1):
        value, rem = divmod(remainder[k], denominator[0])
        if rem:
            return None
        out.append(value)
        if value:
            for j, c in support:
                remainder[k + j] -= value * c
    return _trim(out) if not any(remainder) else None


def _mod_coprime(a, b, prime):
    left = {i: c % prime for i, c in enumerate(a) if c % prime}
    right = {i: c % prime for i, c in enumerate(b) if c % prime}
    while right:
        degree = max(right)
        inverse = pow(right[degree], -1, prime)
        remainder = dict(left)
        while remainder and max(remainder) >= degree:
            step = max(remainder) - degree
            coefficient = remainder[max(remainder)] * inverse % prime
            for i, c in right.items():
                key = i + step
                updated = (remainder.get(key, 0) - coefficient * c) % prime
                if updated:
                    remainder[key] = updated
                else:
                    remainder.pop(key, None)
        left, right = right, remainder
    return bool(left) and max(left) == 0


def _check_gcd(a, b, certificate):
    g = _poly(certificate["gcd"])
    if not any(g) or _primitive(g) != g or g[0] == 0:
        raise ValueError("noncanonical gcd certificate")
    left, right = _quotient(a, g), _quotient(b, g)
    if left is None or right is None:
        raise ValueError("gcd does not divide its claimed inputs")
    prime = certificate.get("coprime_prime")
    if (len(left) == 1 and left[0]) or (len(right) == 1 and right[0]):
        if prime is not None:
            raise ValueError("unexpected prime in a constant-quotient certificate")
    else:
        if type(prime) is not int or prime not in PRIMES or not left[-1] % prime or not right[-1] % prime:
            raise ValueError("bad good-prime degree guard")
        if not _mod_coprime(left, right, prime):
            raise ValueError("quotients are not coprime modulo the supplied prime")
    return g


def _check_map(q, mapped, certificate):
    g = _check_gcd(_trim(q[::2]), _trim(q[1::2]), certificate)
    product = _multiply(q, [c if i % 2 == 0 else -c for i, c in enumerate(q)])
    if any(product[1::2]):
        raise ValueError("claimed parity product is not even")
    quotient = _quotient(product[::2], g)
    if quotient is None or _primitive(quotient) != mapped:
        raise ValueError("mapped packet denominator identity failed")


def _evaluate(poly, value):
    return abs(sum(c * pow(value, i) for i, c in enumerate(poly) if c))


def check_edges(sources, radicals, claimed):
    """Completeness checked with different probes and ascending exact division."""
    if len(claimed) != len(sources):
        raise ValueError("wrong incidence row population")
    values = [tuple(_evaluate(q, x) for x in (-3, 7, -5)) for q in radicals]
    buckets = collections.defaultdict(list)
    for i, probe in enumerate(values):
        buckets[probe[0]].append(i)
    keys = sorted(k for k in buckets if k)
    tested = edges = 0
    for sid, source in enumerate(sources):
        row = claimed[sid]
        if not isinstance(row, list) or any(type(i) is not int or not 0 <= i < len(radicals) for i in row) or sorted(set(row)) != row:
            raise ValueError("invalid, repeated or unsorted radical incidence")
        probe = tuple(_evaluate(source, x) for x in (-3, 7, -5))
        candidates = (range(len(radicals)) if probe[0] == 0 else
                      (i for key in keys[:bisect.bisect_right(keys, probe[0])]
                       if probe[0] % key == 0 for i in buckets[key]))
        actual = []
        for target in candidates:
            divisor = radicals[target]
            if len(divisor) > len(source):
                continue
            if any((s != 0 if t == 0 else s % t != 0) for s, t in zip(probe[1:], values[target][1:])):
                continue
            tested += 1
            if _quotient(source, divisor) is not None:
                actual.append(target)
        if sorted(actual) != row:
            raise ValueError("incomplete or incorrect radical incidence row " + str(sid))
        edges += len(row)
        if sid % 2000 == 0:
            print("checked incidence groups", sid, "candidates", tested, flush=True)
    return {"exact_candidate_divisions": tested, "verified_incidence_edges": edges}


def count_with_bitsets(labels, outgoing):
    """Orthogonal to producer histograms: count incoming label masks per target."""
    sources = [0] * len(outgoing)
    incoming = collections.defaultdict(int)
    transient = collections.defaultdict(int)
    valuation = collections.defaultdict(int)
    for i, (_, _, v, h, source, _) in enumerate(labels):
        bit = 1 << i
        sources[source] |= bit
        transient[h] |= bit
        valuation[v] |= bit
    for s, targets in enumerate(outgoing):
        for target in targets:
            incoming[target] |= sources[s]
    ge, mask = {}, 0
    for h in sorted(transient, reverse=True):
        mask |= transient[h]
        ge[h] = mask
    greater, mask = {}, valuation.get(None, 0)
    for v in sorted((v for v in valuation if v is not None), reverse=True):
        greater[v] = mask
        mask |= valuation[v]
    all_labels = (1 << len(labels)) - 1
    causal = full = tail = extra_full = extra_tail = 0
    for _, _, v, h, _, target in labels:
        admitted = incoming[target]
        if not admitted:
            raise ValueError("a label lacks its own polynomial identity incidence")
        outside = 0 if v is None else greater[v]
        causal += len(labels) - 1 if v is None else (all_labels ^ outside).bit_count() - 1
        tail += admitted.bit_count() - 1
        full += (admitted & ge[h]).bit_count() - 1
        extra_tail += (admitted & outside).bit_count()
        extra_full += (admitted & outside & ge[h]).bit_count()
    return {"labels": len(labels), "source_mapped_groups": len(sources),
            "target_radical_groups": len(incoming), "causal_pairs": causal,
            "polynomial_full_pairs": full, "polynomial_tail_pairs": tail,
            "polynomial_full_outside_causal": extra_full,
            "polynomial_tail_outside_causal": extra_tail,
            "full_union_pairs": causal + extra_full, "tail_union_pairs": causal + extra_tail,
            "radical_incidence_edges": sum(map(len, outgoing))}


def verify(models_path, index_path, audit_path):
    started = time.monotonic()
    if any(p < 2 or any(p % d == 0 for d in range(2, math.isqrt(p) + 1)) for p in PRIMES):
        raise ValueError("the declared certificate prime bank contains a nonprime")
    raw = pathlib.Path(models_path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != MODEL_SHA256:
        raise ValueError("wrong source model bytes")
    models = [json.loads(line) for line in gzip.decompress(raw).splitlines()]
    index = json.loads(pathlib.Path(index_path).read_bytes())
    audit = json.loads(pathlib.Path(audit_path).read_bytes())
    if index.get("schema") != 1 or index.get("source_models_sha256") != MODEL_SHA256 or audit.get("schema") != 1:
        raise ValueError("unsupported index or source binding")
    if index.get("label_columns") != ["id", "offset", "valuation_or_null", "h4", "sourceMappedGroup", "targetRadicalGroup"]:
        raise ValueError("wrong label column contract")
    sources, radicals = [], []
    for i, group in enumerate(audit["sourceGroups"]):
        q = _poly(group["q4"])
        if group["id"] != i or _primitive(q) != q or q[0] <= 0 or _hash(q) != group["sha256"]:
            raise ValueError("source group identity failed")
        sources.append(q)
    for i, group in enumerate(audit["radicalGroups"]):
        q = _poly(group["polynomial"])
        if group["id"] != i or _primitive(q) != q or q[0] <= 0 or _hash(q) != group["sha256"]:
            raise ValueError("radical group identity failed")
        radicals.append(q)
    if sources != sorted(set(sources), key=lambda q: (len(q), q)) or radicals != sorted(set(radicals), key=lambda q: (len(q), q)):
        raise ValueError("group canonical ordering failed")
    for group, q in zip(audit["sourceGroups"], sources, strict=True):
        derivative = _trim([i * c for i, c in enumerate(q) if i])
        gcd = _check_gcd(q, derivative, group["radical_gcd"])
        radical = _quotient(q, gcd)
        if radical is None or _primitive(radical) != radicals[group["radical_group"]]:
            raise ValueError("radical support identity failed")
    unique_q = {_primitive(row["q"]) for row in models}
    bindings = {b["input_q_sha256"]: b for b in audit["denominatorBindings"]}
    if len(bindings) != len(audit["denominatorBindings"]) or set(bindings) != {_hash(q) for q in unique_q}:
        raise ValueError("input denominator binding population failed")
    source_for_q = {}
    for number, q in enumerate(sorted(unique_q, key=lambda q: (len(q), q))):
        binding = bindings[_hash(q)]
        q2 = _poly(binding["q2"])
        _check_map(q, q2, binding["first"])
        sid = binding["source_group"]
        if type(sid) is not int or not 0 <= sid < len(sources):
            raise ValueError("bad mapped source group locator")
        _check_map(q2, sources[sid], binding["second"])
        source_for_q[q] = sid
        if number % 2000 == 0:
            print("checked denominator certificates", number, flush=True)
    if set(source_for_q.values()) != set(range(len(sources))):
        raise ValueError("unbound source group")
    if len(index["labels"]) != len(models):
        raise ValueError("label population failed")
    for model, label in zip(models, index["labels"], strict=True):
        v = next((i for i, c in enumerate(model["p"]) if c), None)
        h = 0 if v is None else max(0, len(model["p"]) - len(model["q"]) + 1)
        sid = source_for_q[_primitive(model["q"])]
        expected = [model["id"], model["offset"], v, (h + 3) // 4, sid,
                    audit["sourceGroups"][sid]["radical_group"]]
        if label != expected:
            raise ValueError("label, offset, valuation, transient or group binding failed")
    checked = check_edges(sources, radicals, index["radicalTargetsBySourceGroup"])
    counts = count_with_bitsets(index["labels"], index["radicalTargetsBySourceGroup"])
    if counts != index["counts"] or counts != audit["counts"] or any(counts[k] != v for k, v in EXPECTED.items()):
        raise ValueError("independent count or archived receipt mismatch")
    return {"record_id": "SWS09:independent-lane-check:v1", "outcome": "implementation and finite assertion verified in the stated range", "arithmetic": "standard-library exact integer arithmetic; separate balanced products, ascending division and modular Euclid", "source_models": len(models), "denominator_bindings": len(bindings), "source_groups": len(sources), "radical_groups": len(radicals), **checked, "counts": counts, "elapsed_seconds": time.monotonic() - started, "source_identity": "CONDITIONAL"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models", required=True)
    parser.add_argument("--index", required=True)
    parser.add_argument("--audit", required=True)
    args = parser.parse_args()
    print(json.dumps(verify(args.models, args.index, args.audit), separators=(",", ":")))


if __name__ == "__main__":
    main()
