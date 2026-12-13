"""Group the published complete S-unit tables by exact radical."""

import argparse
import csv
import hashlib
import json
import re
from collections import Counter
from math import gcd, prod
from pathlib import Path


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
TRIAL_DIVISORS = (2, *range(3, 3164, 2))
SOURCES = {
    "radical_le_10000000": (
        "solutions_uptoRadical_10000000.txt",
        "c28a87a2015c987d6665647117094cab4e9072a7d23301c5d89f892d3d2b2fb3",
        432_408,
    ),
    "first_16_prime_support": (
        "solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47_53.txt",
        "80f3cd4e2535285f9a5c5811d9646b60523f7caef6fb0506202af761a743da98",
        1_663_449,
    ),
}
ROW = re.compile(rb"(\d+): (\d+) \+ (\d+) = (\d+) \([\d.]+\)\s*")


def squarefree_factors(radical, smooth):
    remaining = radical
    factors = []
    if smooth:
        candidates = PRIMES
    else:
        candidates = TRIAL_DIVISORS
    for divisor in candidates:
        if not smooth and divisor * divisor > remaining:
            break
        if remaining % divisor == 0:
            factors.append(divisor)
            remaining //= divisor
            assert remaining % divisor != 0
    if not smooth and remaining > 1:
        factors.append(remaining)
        remaining = 1
    assert remaining == 1
    return factors


def read_table(label, source_root):
    filename, expected_hash, expected_rows = SOURCES[label]
    smooth = label == "first_16_prime_support"
    path = source_root / filename
    digest = hashlib.sha256()
    radical_counts = Counter()
    maximum_heights = {}
    current = 0
    current_rows = set()
    row_count = 0
    with path.open("rb") as source:
        for line in source:
            digest.update(line)
            if line.startswith(b"#") or not line.strip():
                continue
            match = ROW.fullmatch(line)
            assert match, line
            radical, a, b, c = map(int, match.groups())
            assert 0 < a <= b < c and a+b == c and gcd(a, b) == 1
            assert radical >= current
            if radical != current:
                if current:
                    radical_counts[current] = len(current_rows)
                    maximum_heights[current] = max(row[2] for row in current_rows)
                current = radical
                factors = squarefree_factors(radical, smooth)
                current_rows = set()
            assert (a, b, c) not in current_rows
            remaining = a*b*c
            for prime in factors:
                assert remaining % prime == 0
                while remaining % prime == 0:
                    remaining //= prime
            assert remaining == 1
            current_rows.add((a, b, c))
            row_count += 1
    radical_counts[current] = len(current_rows)
    maximum_heights[current] = max(row[2] for row in current_rows)
    assert digest.hexdigest() == expected_hash
    assert row_count == sum(radical_counts.values()) == expected_rows
    return path, radical_counts, maximum_heights


def maximum_on(counts, heights, eligible):
    feasible = [radical for radical in counts if eligible(radical)]
    maximum = max(counts[radical] for radical in feasible)
    witnesses = sorted(r for r in feasible if counts[r] == maximum)
    return {"maximum": maximum, "radicals": witnesses,
            "largest_c_in_each_witness_fiber": {str(r): heights[r] for r in witnesses}}


def write_witnesses(path, label, witnesses, writer):
    with path.open("rb") as source:
        for line in source:
            match = ROW.fullmatch(line)
            if match:
                fields = tuple(map(int, match.groups()))
                if fields[0] in witnesses:
                    writer.writerow((label, *fields))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources", type=Path, default=Path(".radical-source-cache"))
    parser.add_argument("--witnesses", type=Path, default=Path("radical_fiber_witnesses.csv"))
    args = parser.parse_args()
    results = {}
    all_counts = {}
    with args.witnesses.open("w", encoding="utf-8", newline="") as destination:
        writer = csv.writer(destination, lineterminator="\n")
        writer.writerow(("source_scope", "radical", "a", "b", "c"))
        for label in SOURCES:
            path, counts, heights = read_table(label, args.sources)
            all_counts[label] = counts
            smooth = label == "first_16_prime_support"
            limits = [prod(PRIMES[:i]) for i in range(1, 17)] if smooth else [10**i for i in range(1, 8)]
            if smooth:
                # Exact support containment, since each prefix is squarefree.
                maxima = {str(i): maximum_on(counts, heights, lambda r: limit % r == 0)
                          for i, limit in enumerate(limits, 1)}
            else:
                assert max(counts) <= limits[-1]
                maxima = {str(limit): maximum_on(counts, heights, lambda r: r <= limit) for limit in limits}
            overall = list(maxima.values())[-1]
            results[label] = {"validated_rows": sum(counts.values()), "fibers": len(counts),
                              "radical_30": counts[30], "overall": overall, "maxima": maxima}
            write_witnesses(path, label, set(overall["radicals"]) | {30}, writer)

    small = all_counts["radical_le_10000000"]
    smooth = all_counts["first_16_prime_support"]
    overlap = {r for r in smooth if r <= 10**7}
    full_support = prod(PRIMES)
    assert {r for r in small if full_support % r == 0} == overlap
    assert all(small[r] == smooth[r] for r in overlap)
    results["overlap_fibers_with_matching_counts"] = len(overlap)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
