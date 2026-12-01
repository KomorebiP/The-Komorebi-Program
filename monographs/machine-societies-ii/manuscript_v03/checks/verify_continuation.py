#!/usr/bin/env python3
"""Exact continuation checks for Komorebi Machine Societies II v0.3.

Author: Komorebi P.
Finite assertions only: the separate manuscript supplies the all-horizon proof.
Run from the package root; all paths are derived from this file's location.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "manuscript_v03" / "evidence"
SOURCE = ROOT / "source_v01" / "machine_labor_four_slot_verifier.py"
CHECKSUMS = ROOT / "source_v01" / "SHA256SUMS.txt"
STATES = tuple((c, k) for c in range(1, 5) for k in (0, 1))
INITIAL = (4, 0)
MAX_HORIZON = 12


def actions(state, mandatory=False):
    """Derive the exact positive-quantity upper bound independently."""
    c, k = state
    result = []
    for m in (0, 1):
        for d in range(2 - k):
            residual = c - m - 2 * d
            if residual < 0:
                continue
            if not mandatory:
                result.append((m, d, 0))
            largest_positive = (residual - 1) // (2 - k)
            for q in range(1, largest_positive + 1):
                result.append((m, d, q))
    return tuple(result)


def successor(state, action):
    c, k = state
    m, d, _ = action
    return (4 if m else max(1, c - 2), max(k, d))


def archive_module():
    spec = importlib.util.spec_from_file_location("archived_v01", SOURCE)
    if spec is None or spec.loader is None:
        raise RuntimeError("Cannot load the preserved verifier.")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def reachable_states():
    reached = {INITIAL}
    while True:
        expanded = reached | {
            successor(s, a) for s in reached for a in actions(s)
        }
        if expanded == reached:
            return reached
        reached = expanded


def kernel_by_deletion():
    current = set(STATES)
    sequence = [sorted(current)]
    while True:
        nxt = {
            s for s in current
            if any(successor(s, a) in current for a in actions(s, True))
        }
        sequence.append(sorted(nxt))
        if nxt == current:
            return current, sequence
        current = nxt


def reach_from(state, adjacency):
    reached = set()
    frontier = set(adjacency[state])
    while frontier:
        reached |= frontier
        frontier = {
            t for s in frontier for t in adjacency[s]
        } - reached
    return reached


def kernel_by_cycles(archived):
    """Independent graph characterization, using the archived action function."""
    adjacency = {
        state: {
            tuple(archived.update(*state, 0, *a)[:2])
            for a in archived.admissible(*state, require_service=True)
        }
        for state in STATES
    }
    reachable = {state: reach_from(state, adjacency) for state in STATES}
    cyclic = {state for state in STATES if state in reachable[state]}
    return {
        state for state in STATES
        if state in cyclic or bool(reachable[state] & cyclic)
    }, cyclic


def forward(horizon, mandatory=False, terminal=None):
    """Counts all action histories by merging equal states, not histories."""
    counts = {INITIAL: 1}
    best = {INITIAL: (0, ())}
    for _ in range(horizon):
        next_counts = defaultdict(int)
        next_best = {}
        for state, count in counts.items():
            for action in actions(state, mandatory):
                nxt = successor(state, action)
                next_counts[nxt] += count
                value = best[state][0] + action[2]
                path = best[state][1] + (action,)
                if nxt not in next_best or value > next_best[nxt][0]:
                    next_best[nxt] = (value, path)
        counts, best = dict(next_counts), next_best
    allowed = [
        state for state in counts if terminal is None or state in terminal
    ]
    total_count = sum(counts[state] for state in allowed)
    if not allowed:
        return {"histories": 0, "maximum": None, "witness": None}
    winner = max(allowed, key=lambda s: best[s][0])
    return {
        "histories": total_count,
        "maximum": best[winner][0],
        "witness": [list(a) for a in best[winner][1]],
        "terminal_state": list(winner),
    }


def backward_value(horizon, mandatory, terminal, archived):
    """Backward recursion with archived actions and an independent transition."""
    @lru_cache(None)
    def solve(h, c, k):
        if h == 0:
            return 0 if terminal is None or (c, k) in terminal else None
        candidates = []
        for m, d, q in archived.admissible(c, k, require_service=mandatory):
            nxt_c = 4 if m else max(c - 2, 1)
            nxt_k = int(bool(k or d))
            tail = solve(h - 1, nxt_c, nxt_k)
            if tail is not None:
                candidates.append(q + tail)
        return max(candidates) if candidates else None
    return solve(horizon, *INITIAL)


def enumerate_small(horizon, mandatory=False, terminal=None, archived=None):
    """Full history expansion for H<=4, an orthogonal counting check."""
    paths = [(INITIAL, 0)]
    for _ in range(horizon):
        nxt_paths = []
        for state, total in paths:
            for action in archived.admissible(*state, require_service=mandatory):
                c, k, value = archived.update(*state, total, *action)
                nxt_paths.append(((c, k), value))
        paths = nxt_paths
    accepted = [
        value for state, value in paths
        if terminal is None or state in terminal
    ]
    return len(accepted), max(accepted, default=None)


def value_path(path):
    state = INITIAL
    total = 0
    for action in path:
        assert action in actions(state)
        state = successor(state, action)
        total += action[2]
    return total, state


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    source_hash = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    expected_hashes = {}
    for line in CHECKSUMS.read_text().splitlines():
        if line.strip():
            digest, filename = line.split(maxsplit=1)
            expected_hashes[filename.lstrip("*")] = digest
    assert expected_hashes[SOURCE.name] == source_hash
    archived = archive_module()
    catalog_checks = 0
    for state in STATES:
        for mandatory in (False, True):
            own = set(actions(state, mandatory))
            old = set(archived.admissible(*state, require_service=mandatory))
            assert own == old, (state, mandatory, own, old)
            for action in own:
                assert successor(state, action) == tuple(
                    archived.update(*state, 0, *action)[:2]
                )
            catalog_checks += 1

    reachable = reachable_states()
    assert reachable == {(c, k) for c in (1, 2, 4) for k in (0, 1)}
    kernel, deletion = kernel_by_deletion()
    expected_kernel = {(4, 0), (3, 1), (4, 1)}
    assert kernel == expected_kernel
    graph_kernel, cyclic = kernel_by_cycles(archived)
    assert graph_kernel == kernel
    assert kernel & reachable == {(4, 0), (4, 1)}

    potential_certificate = []
    for state in sorted(reachable):
        c, k = state
        if k != 1:
            continue
        phi = int(c == 4)
        for action in actions(state):
            nxt = successor(state, action)
            q = action[2]
            slack = 2 + phi - int(nxt[0] == 4) - q
            assert slack >= 0
            potential_certificate.append({
                "state": list(state), "action": list(action),
                "next_state": list(nxt), "slack": slack,
            })
    assert len(potential_certificate) == 12
    for state in reachable:
        for m, d, q in actions(state):
            if state[1] == 0:
                assert q <= 1
            if d == 1:
                assert q == 0

    rows = []
    small_crosschecks = 0
    for horizon in range(MAX_HORIZON + 1):
        row = {"H": horizon}
        for name, mandatory, terminal in (
            ("free", False, None),
            ("terminal", False, kernel),
            ("mandatory", True, None),
            ("mandatory_terminal", True, kernel),
        ):
            result = forward(horizon, mandatory, terminal)
            independent = backward_value(horizon, mandatory, terminal, archived)
            assert result["maximum"] == independent
            if horizon <= 4:
                full = enumerate_small(horizon, mandatory, terminal, archived)
                assert (result["histories"], result["maximum"]) == full
                small_crosschecks += 1
            row[name] = result
        expected_free = 0 if horizon == 0 else 2 * horizon - 1
        expected_terminal = max(horizon, 2 * horizon - 2)
        assert row["free"]["maximum"] == expected_free
        assert row["terminal"]["maximum"] == expected_terminal
        assert row["mandatory"]["maximum"] == horizon
        assert row["mandatory_terminal"]["maximum"] == horizon
        assert row["mandatory_terminal"]["histories"] == 1
        canonical_service = [(1, 0, 1)] * horizon
        value, final = value_path(canonical_service)
        assert value == horizon and final in kernel
        if horizon >= 1:
            canonical_discovery = [(1, 1, 0)] + [(1, 0, 2)] * (horizon - 1)
            value, final = value_path(canonical_discovery)
            assert value == 2 * horizon - 2 and final in kernel
        rows.append(row)

    pairs = set()
    all_pairs = set()
    for first in actions(INITIAL):
        intermediate = successor(INITIAL, first)
        for second in actions(intermediate):
            final = successor(intermediate, second)
            pair = (first[2], second[2])
            all_pairs.add(pair)
            if final in kernel:
                pairs.add(pair)
    assert pairs == {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
    discount_rows = []
    for delta in map(Fraction, ["0", "1/4", "1/3", "1/2", "51/100", "3/4", "1"]):
        terminal = max(q0 + delta * q1 for q0, q1 in pairs)
        free = max(q0 + delta * q1 for q0, q1 in all_pairs)
        assert terminal == 1 + delta
        assert free == max(1 + delta, 3 * delta)
        discount_rows.append({
            "delta": str(delta), "terminal": str(terminal), "free": str(free),
        })

    pipeline_rows = []
    for budget in range(25):
        feasible = []
        for x in range(budget + 1):
            for y in range(x + 1):
                for z in range(y + 1):
                    if x + 2 * y + z <= budget:
                        feasible.append((x, y, z))
        best_implemented = max(z for x, y, z in feasible)
        best_candidates = max(x for x, y, z in feasible)
        candidate_winners = [
            (x, y, z) for x, y, z in feasible if x == best_candidates
        ]
        assert best_implemented == budget // 4
        assert best_candidates == budget
        assert candidate_winners == [(budget, 0, 0)]
        pipeline_rows.append({
            "budget": budget, "feasible_triples": len(feasible),
            "max_implemented": best_implemented,
            "candidate_maximizing_triple": [budget, 0, 0],
        })

    shares = [Fraction(3, 5), Fraction(2, 5)]
    split_matrix = [
        [Fraction(1, 2), Fraction(0)],
        [Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(1)],
    ]
    duplicate_matrix = [
        [Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1)],
    ]
    def apply_matrix(matrix, vector):
        return [sum(a * b for a, b in zip(row, vector)) for row in matrix]
    split = apply_matrix(split_matrix, shares)
    duplicated = apply_matrix(duplicate_matrix, shares)
    assert split == [Fraction(3, 10), Fraction(3, 10), Fraction(2, 5)]
    assert sum(split) == 1
    assert sum(duplicated) == Fraction(8, 5)

    alpha, beta = Fraction(1, 10), Fraction(2, 5)
    cost, price, value = Fraction(4), Fraction(5), Fraction(7)
    audit_cost, holding_rate, bond = Fraction(1, 2), Fraction(1, 50), Fraction(7, 2)
    honest = (1 - alpha) * price - cost - (alpha + holding_rate) * bond
    fraud = beta * price - (1 - beta + holding_rate) * bond
    buyer = (1 - alpha) * (value - price) - audit_cost
    assert honest == Fraction(2, 25)
    assert fraud == Fraction(-17, 100)
    assert honest - fraud == Fraction(1, 4)
    assert buyer == Fraction(13, 10)
    discrimination = 1 - alpha - beta
    incentive_lower = cost / discrimination - price
    participation_upper = ((1 - alpha) * price - cost) / (alpha + holding_rate)
    fraud_nonpositive_lower = beta * price / (1 - beta + holding_rate)
    assert incentive_lower == 3
    assert participation_upper == Fraction(25, 6)
    assert fraud_nonpositive_lower == Fraction(100, 31)
    verification_example = {
        "inputs": {k: str(v) for k, v in {
            "alpha": alpha, "beta": beta, "cost": cost, "price": price,
            "value": value, "audit_cost": audit_cost, "holding_rate": holding_rate,
            "bond": bond,
        }.items()},
        "honest_payoff": str(honest), "fraud_payoff": str(fraud),
        "honest_advantage": str(honest - fraud), "buyer_payoff": str(buyer),
        "weak_truthful_incentive_lower": str(incentive_lower),
        "participation_upper": str(participation_upper),
        "fraud_nonpositive_lower": str(fraud_nonpositive_lower),
        "liquidity_requirement": "bond <= available liquidity W",
        "boundary_note":
            "At b=3, honest and fraud both give 7/50. Weak truthful incentive is not strict deterrence relative to abstention.",
    }

    result = {
        "claim_id": "MSII_V03_TERMINAL_CONTINUATION",
        "status": "all_finite_assertions_passed",
        "arithmetic": "exact Python integers and fractions.Fraction",
        "action_catalogue_checks": catalog_checks,
        "full_states": [list(s) for s in STATES],
        "reachable_states": [list(s) for s in sorted(reachable)],
        "service_viability_kernel": [list(s) for s in sorted(kernel)],
        "kernel_deletion_sequence": [
            [list(s) for s in layer] for layer in deletion
        ],
        "cycle_states": [list(s) for s in sorted(cyclic)],
        "potential_certificate": potential_certificate,
        "dynamic_programming_horizons": [0, MAX_HORIZON],
        "forward_backward_comparisons": 4 * (MAX_HORIZON + 1),
        "full_history_crosschecks_H_le_4": small_crosschecks,
        "rows": rows,
        "terminal_two_period_output_pairs": [list(p) for p in sorted(pairs)],
        "discount_rows": discount_rows,
        "pipeline_rows": pipeline_rows,
        "claim_split": {
            "initial_shares": [str(v) for v in shares],
            "conservative_split": [str(v) for v in split],
            "conservative_total": str(sum(split)),
            "duplicate_output": [str(v) for v in duplicated],
            "duplicate_total": str(sum(duplicated)),
        },
        "verification_example": verification_example,
        "nonclaims": [
            "Finite DP does not establish all-horizon formulas; the separate manuscript proof does.",
            "The terminal promise concerns uninterrupted q>=1 service in this deterministic model only.",
            "No stochastic reliability, decentralization, claim funding, welfare, or empirical society claim is tested.",
            "H=0 is checked as a recurrence base case; the stated free formula 2H-1 applies only for H>=1.",
        ],
    }
    (OUT / "continuation_results.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )
    provenance = {
        "source": str(SOURCE.relative_to(ROOT)),
        "sha256": source_hash,
        "matched_original_checksum_record": True,
        "preserved_source_modified": False,
        "independent_action_construction":
            "Positive q upper bound derived from residual budget; compared with archived bounded enumeration.",
        "algorithms":
            "Forward exact counts/maxima, independent backward recursion, full histories H<=4, kernel deletion and cycle reachability.",
    }
    (OUT / "continuation_provenance.json").write_text(
        json.dumps(provenance, indent=2) + "\n"
    )
    print("Service viability kernel:", sorted(kernel))
    print("H | free | terminal | mandatory | mandatory+terminal | terminal histories")
    for row in rows:
        print(row["H"], row["free"]["maximum"], row["terminal"]["maximum"],
              row["mandatory"]["maximum"], row["mandatory_terminal"]["maximum"],
              row["terminal"]["histories"])
    print("Pipeline checked at all integer budgets B=0..24.")
    print("Claim split totals:", str(sum(split)), "and", str(sum(duplicated)))
    print("Verification payoffs:", honest, fraud, buyer)
    print("All finite continuation assertions passed.")


if __name__ == "__main__":
    main()
