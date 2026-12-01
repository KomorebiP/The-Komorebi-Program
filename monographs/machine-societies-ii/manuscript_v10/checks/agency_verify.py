#!/usr/bin/env python3
"""Author: Komorebi P. Exact finite checks for declared agency models.

The direct oracles enumerate final balances, transfer grid points, physical
allocations, or coalition allocations. They do not filter their enumeration
using the proposed characterization. Universal claims require the proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path


def compositions(total, length):
    """All nonnegative integer vectors of exact total, lexicographic order."""
    if length == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, length - 1):
            yield (first,) + tail


def encode(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, (list, tuple)):
        return [encode(x) for x in value]
    if isinstance(value, dict):
        return {str(k): encode(v) for k, v in value.items()}
    return value


def case_hash(rows):
    return hashlib.sha256(json.dumps(encode(rows), separators=(",", ":"),
                                    sort_keys=True).encode()).hexdigest()


def affordable_oracle(values, outside, wealth, signatories):
    allocations = list(compositions(sum(wealth), len(wealth)))
    transfers = [tuple(b - e for b, e in zip(balance, wealth))
                 for balance in allocations]
    accepted = [t for t in transfers
                if all(values[i] + t[i] >= outside[i] for i in signatories)]
    return accepted, len(allocations)


def check_liquidity():
    rows = []
    counts = Counter()
    for n in range(1, 4):
        for wealth in product((0, 1), repeat=n):
            for values in product((-1, 0, 2), repeat=n):
                for outside in product((0, 1), repeat=n):
                    for mask in range(1 << n):
                        signatories = tuple(i for i in range(n) if mask & (1 << i))
                        accepted, visits = affordable_oracle(values, outside, wealth,
                                                              signatories)
                        lower = tuple(max(-wealth[i], outside[i] - values[i])
                                      if i in signatories else -wealth[i]
                                      for i in range(n))
                        expected = sum(lower) <= 0
                        assert bool(accepted) == expected, (values, outside, wealth,
                                                            signatories, lower)
                        counts["cases"] += 1
                        counts[f"n{n}"] += 1
                        counts["balance_vectors_visited"] += visits
                        counts["accepted_transfer_vectors"] += len(accepted)
                        counts["feasible_cases"] += expected
                        rows.append((values, outside, wealth, mask, len(accepted)))
    assert counts["cases"] == 14424
    for payer, expected in ((2, False), (3, True)):
        accepted, _ = affordable_oracle((-3, 5), (0, 0), (0, payer), (0, 1))
        assert bool(accepted) == expected
    return {"counts": dict(counts), "case_digest": case_hash(rows),
            "liquidity_counterexample": {"v": [-3, 5], "outside": [0, 0],
             "initial_wealth": [0, 2], "agreement": False,
             "with_buyer_wealth_3": True}}


def bargaining_case(vw, vb, dw, db, ew, eb, numerator):
    beta = F(numerator, 4)
    a, b = dw - vw, vb - db
    lo, hi = max(a, -ew), min(b, eb)
    if lo > hi:
        return None, 0
    proposed = min(F(hi), max(F(lo), a + beta * (b - a)))
    # Directly score every affordable quarter-unit transfer satisfying both
    # participation conditions. Positive integer powers remove root operations.
    scores = {}
    for ticks in range(-4 * ew, 4 * eb + 1):
        w = F(ticks, 4)
        gain_w, gain_b = vw + w - dw, vb - w - db
        if gain_w < 0 or gain_b < 0:
            continue
        scores[w] = gain_w ** numerator * gain_b ** (4 - numerator)
    assert scores
    best = max(scores.values())
    winners = [w for w, score in scores.items() if score == best]
    assert winners == [proposed], (vw, vb, dw, db, ew, eb, numerator, winners,
                                   proposed)
    return proposed, len(scores)


def check_bargaining():
    rows = []
    counts = Counter()
    for vw, vb in product((-1, 0, 2), repeat=2):
        for dw, db in product((0, 1), repeat=2):
            for ew, eb in product(range(4), repeat=2):
                for numerator in (1, 2, 3):
                    w, visits = bargaining_case(vw, vb, dw, db, ew, eb, numerator)
                    counts["cases"] += 1
                    counts["feasible_cases"] += w is not None
                    counts["participating_grid_points_scored"] += visits
                    rows.append((vw, vb, dw, db, ew, eb, numerator, w))
    assert counts["cases"] == 1728
    for vw, vb in product((-1, 0, 2), repeat=2):
        for db in (0, 1):
            for ew, eb in product(range(4), repeat=2):
                for numerator in (1, 2, 3):
                    beta = F(numerator, 4)
                    previous = None
                    for dw in range(4):
                        w, _ = bargaining_case(vw, vb, dw, db, ew, eb, numerator)
                        if previous is not None and w is not None:
                            assert w >= previous[1]
                            counts["outside_option_comparisons"] += 1
                            old_dw, old_w = previous
                            old_a, new_a, b = old_dw - vw, dw - vw, vb - db
                            old_raw = old_a + beta * (b - old_a)
                            new_raw = new_a + beta * (b - new_a)
                            if old_w == old_raw and w == new_raw:
                                assert w - old_w == (1 - beta) * (dw - old_dw)
                                counts["unclipped_increments"] += 1
                        previous = (dw, w) if w is not None else None
    example = []
    for dw in (0, 2):
        w, _ = bargaining_case(-2, 10, dw, 2, 0, 8, 2)
        example.append({"worker_outside": dw, "payment": w,
                        "worker_payoff": -2 + w, "buyer_payoff": 10 - w})
    assert [x["payment"] for x in example] == [F(5), F(6)]
    return {"counts": dict(counts), "case_digest": case_hash(rows),
            "outside_option_example": encode(example)}


def check_awareness():
    counts = Counter()
    for perceived_u, perceived_d in product((-1, 0, 2), repeat=2):
        for eu, ed in product((F(0), F(1, 2), F(2)), repeat=2):
            for du, dd in product((-1, 0, 1), repeat=2):
                u, d = perceived_u + du * eu, perceived_d + dd * ed
                counts["error_parameter_cases"] += 1
                if perceived_u >= perceived_d:
                    assert u - d >= -eu - ed
                    counts["accepted_cases"] += 1
    for eu, ed in product((F(0), F(1, 2), F(2)), repeat=2):
        u, d = -eu, ed
        assert u - d == -eu - ed
        counts["tight_witnesses"] += 1
    retention = []
    for rho in (F(0), F(1, 4), F(1, 2), F(1)):
        for w in range(9):
            t = (rho * w, (1 - rho) * w, -F(w))
            assert sum(t) == 0
            assert all(balance >= 0 for balance in (t[0], t[1], 8 + t[2]))
            perceived, actual = F(w - 2), rho * w - 2
            counts["retention_cases"] += 1
            if perceived >= 0 and actual < 0:
                counts["accepted_actual_loss_cases"] += 1
            retention.append((rho, w, perceived, actual))
    assert counts["error_parameter_cases"] == 729
    assert counts["accepted_cases"] == 486
    assert counts["accepted_actual_loss_cases"] == 15
    return {"counts": dict(counts), "retention_grid": encode(retention),
            "named_example": {"payment": 3, "retention_fraction": "1/3",
                              "perceived_gain": 1, "actual_gain": -1,
                              "transfers": [1, 2, -3]}}


def good_payoff(actor, good, n):
    if good == (actor - 1) % n:
        return 1
    if good == actor:
        return 0
    return -1


def check_cycles():
    counts = Counter()
    for n in range(3, 8):
        strictly_improving = []
        for allocation in permutations(range(n)):
            gains = [good_payoff(i, allocation[i], n) for i in range(n)]
            counts["good_permutations"] += 1
            if all(g > 0 for g in gains):
                strictly_improving.append(allocation)
        assert strictly_improving == [tuple((i - 1) % n for i in range(n))]
        for i, j in combinations(range(n), 2):
            counts["first_bilateral_swaps"] += 1
            assert min(good_payoff(i, j, n), good_payoff(j, i, n)) < 0
    assert counts["good_permutations"] == 5910
    assert counts["first_bilateral_swaps"] == 55

    rows = []
    for n in (3, 4):
        for endowments in product(range(3), repeat=n):
            resource = sum(endowments)
            for gains in product((1, 2), repeat=n):
                for cost in range(resource + 2):
                    feasible = []
                    if cost <= resource:
                        for remaining in compositions(resource - cost, n):
                            counts["service_allocations_visited"] += 1
                            if all(g + r >= e for g, r, e in
                                   zip(gains, remaining, endowments)):
                                feasible.append(remaining)
                    expected = cost <= sum(min(e, g) for e, g in
                                           zip(endowments, gains))
                    assert bool(feasible) == expected, (endowments, gains, cost)
                    if feasible:
                        assert all(sum(g + r - e for g, r, e in
                                       zip(gains, remaining, endowments)) ==
                                   sum(gains) - cost for remaining in feasible)
                    counts["overhead_cases"] += 1
                    counts["feasible_overhead_cases"] += bool(feasible)
                    counts["participating_service_allocations"] += len(feasible)
                    rows.append((endowments, gains, cost, len(feasible)))
    assert counts["overhead_cases"] == 8856
    scale = []
    for n in range(3, 13):
        costs = {"clearing": F(6 + n), "pooled": 1 + F(3 * n, 2)}
        feasible = {m: 3 * n - k for m, k in costs.items() if k <= 2 * n}
        best = max(feasible.values())
        winners = sorted(m for m, v in feasible.items() if v == best)
        scale.append({"n": n, "costs": costs, "feasible_net_gains": feasible,
                      "maximizers": winners})
    assert scale[0]["maximizers"] == ["pooled"]
    assert scale[7]["maximizers"] == ["clearing", "pooled"]
    assert scale[9]["maximizers"] == ["clearing"]
    return {"counts": dict(counts), "case_digest": case_hash(rows),
            "institution_scale_example": encode(scale)}


def core_oracle(n, proper_values, grand):
    subsets = [(c, n * proper_values[len(c) - 1])
               for k in range(1, n) for c in combinations(range(n), k)]
    feasible, visits = [], 0
    for ticks in compositions(n * grand, n):
        visits += 1
        if all(sum(ticks[i] for i in coalition) >= value
               for coalition, value in subsets):
            feasible.append(ticks)
    return feasible, visits


def check_core():
    counts = Counter()
    rows = []
    for n in range(2, 5):
        for proper_values in product(range(3), repeat=n - 1):
            for grand in range(9):
                feasible, visits = core_oracle(n, proper_values, grand)
                expected = all(grand * k >= n * proper_values[k - 1]
                               for k in range(1, n))
                assert bool(feasible) == expected, (n, proper_values, grand)
                counts["cases"] += 1
                counts["allocation_vectors_visited"] += visits
                counts["feasible_cases"] += bool(feasible)
                counts["stable_allocation_vectors"] += len(feasible)
                rows.append((n, proper_values, grand, len(feasible)))
    assert counts["cases"] == 351
    examples = []
    for grand, expected in ((5, False), (6, True)):
        feasible, visits = core_oracle(3, (0, 4), grand)
        assert bool(feasible) == expected
        examples.append({"n": 3, "proper_values": [0, 4], "grand": grand,
                         "stable_allocations": [tuple(F(t, 3) for t in x)
                                                for x in feasible],
                         "allocation_vectors_visited": visits})
    assert examples[1]["stable_allocations"] == [(F(2), F(2), F(2))]
    return {"counts": dict(counts), "case_digest": case_hash(rows),
            "empty_core_counterexample_and_boundary": encode(examples)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    destination = args.output / "agency_results.json"
    if destination.exists():
        raise RuntimeError("Refusing to replace a recorded result.")
    result = {"author": "Komorebi P.", "claim_id": "MSII_V10_AGENCY_EXCHANGE",
              "arithmetic": "Exact integers and fractions.Fraction; no randomness",
              "liquidity": check_liquidity(), "bargaining": check_bargaining(),
              "awareness": check_awareness(), "cycles": check_cycles(),
              "coalition_stability": check_core(),
              "limits": "Finite implementation evidence under the frozen contract; universal claims require the separate proofs. No actual market formation, welfare, legitimacy, or empirical behavior is established."}
    destination.write_text(json.dumps(encode(result), indent=2) + "\n")
    assert json.loads(destination.read_text()) == encode(result)
    print(json.dumps({"status": "passed", "counts": {
        name: result[name]["counts"] for name in
        ("liquidity", "bargaining", "awareness", "cycles", "coalition_stability")
    }}, indent=2))


if __name__ == "__main__":
    main()
