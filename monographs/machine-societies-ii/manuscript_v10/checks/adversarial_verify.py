#!/usr/bin/env python3
"""Exact bounded checks for the adversarial-institutions increment.

Author: Komorebi P.  All mathematical arithmetic is integer/Fraction.
The contract is frozen before recorded execution. This is finite evidence,
not a replacement for the separate universal proofs.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
from pathlib import Path


def encoded(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {str(k): encoded(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [encoded(v) for v in value]
    return value


def event_payoffs(r, d, ch, cf, lam, alpha, kappa, benefit, audit_cost, eta):
    """Enumerate no audit / flagged audit / passing audit separately."""
    def submission(cost, flag):
        return sum(prob * pay for prob, pay in (
            (1-eta, r-cost-lam*d),
            (eta*flag, -d-cost-lam*d),
            (eta*(1-flag), r-cost-lam*d),
        ))
    buyer = sum(prob * pay for prob, pay in (
        (1-eta, benefit),
        (eta*alpha, -audit_cost),
        (eta*(1-alpha), benefit-audit_cost),
    ))
    return submission(ch, alpha), submission(cf, kappa), buyer


def interval(r, d, wealth, ch, cf, lam, outside, alpha, kappa,
             benefit, audit_cost):
    margin = r-ch-lam*d-outside
    if d > wealth or r+d == 0 or margin < 0:
        return None
    lo = F(ch-cf, 1) / ((kappa-alpha)*(r+d))
    bounds = [F(1), F(benefit)/(audit_cost+alpha*benefit)]
    if alpha:
        bounds.append(margin/(alpha*(r+d)))
    hi = min(bounds)
    return (lo, hi) if lo <= hi else None


def audit_interval_checks():
    cases = probes = existence_probes = feasible = 0
    boundary_histogram = Counter()
    for (r, d, wealth, costs, lam, outside, alpha, kappa,
         benefit, audit_cost) in product(
        (0, 2, 5), (0, 1, 3), (0, 2, 4),
        ((1, 0), (2, 0), (2, 1), (4, 1)),
        (F(0), F(1, 4)), (0, 1),
        (F(0), F(1, 4), F(1, 2)), (F(1, 2), F(1)),
        (0, 2), (1, 2),
    ):
        if not alpha < kappa:
            continue
        ch, cf = costs
        args = (r, d, ch, cf, lam, alpha, kappa, benefit, audit_cost)
        expected = interval(r, d, wealth, ch, cf, lam, outside,
                            alpha, kappa, benefit, audit_cost)
        cases += 1
        feasible += expected is not None

        def direct(eta):
            h, f, buyer = event_payoffs(*args, eta)
            return d <= wealth and h >= f and h >= outside and buyer >= 0

        # Direct outcomes at the contract's fixed quarter grid.
        for eta in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
            actual = direct(eta)
            predicted = expected is not None and expected[0] <= eta <= expected[1]
            assert actual == predicted, (args, wealth, outside, eta, expected)
            probes += 1

        # An independent exact one-dimensional feasibility oracle uses only
        # the event evaluator, affine endpoint differences, and root cells.
        p0 = event_payoffs(*args, F(0))
        p1 = event_payoffs(*args, F(1))
        g0 = (p0[0]-p0[1], p0[0]-outside, p0[2])
        g1 = (p1[0]-p1[1], p1[0]-outside, p1[2])
        cuts = {F(0), F(1)}
        for a, b in zip(g0, g1):
            if a != b:
                root = -a/(b-a)
                if 0 <= root <= 1:
                    cuts.add(root)
        ordered = sorted(cuts)
        candidates = ordered + [(a+b)/2 for a, b in zip(ordered, ordered[1:])]
        answers = [direct(q) for q in candidates]
        existence_probes += len(candidates)
        assert any(answers) == (expected is not None), (args, cuts, expected)
        if expected:
            assert direct(expected[0]) and direct(expected[1])
            boundary_histogram['singleton' if expected[0] == expected[1]
                               else 'positive_length'] += 1
    return dict(parameter_cases=cases, quarter_probability_checks=probes,
                affine_cell_probes=existence_probes,
                nonempty_intervals=feasible,
                interval_types=dict(boundary_histogram))


@lru_cache(None)
def coupled_distribution(x):
    """Exact constructive rounding; key is a tuple of rational marginals."""
    fractional = [i for i, v in enumerate(x) if v.denominator != 1]
    if not fractional:
        return ((tuple(int(v) for v in x), F(1)),)
    if len(fractional) == 1:
        i = fractional[0]
        lo, hi = list(x), list(x)
        lo[i], hi[i] = F(0), F(1)
        return ((tuple(int(v) for v in lo), 1-x[i]),
                (tuple(int(v) for v in hi), x[i]))
    i, j = fractional[:2]
    plus, minus = min(1-x[i], x[j]), min(x[i], 1-x[j])
    xp, xm = list(x), list(x)
    xp[i] += plus
    xp[j] -= plus
    xm[i] -= minus
    xm[j] += minus
    merged = defaultdict(F)
    for point, mass in coupled_distribution(tuple(xp)):
        merged[point] += mass*minus/(plus+minus)
    for point, mass in coupled_distribution(tuple(xm)):
        merged[point] += mass*plus/(plus+minus)
    return tuple(sorted(merged.items()))


def audit_capacity_checks():
    vector_cases = feasible_vectors = schedules = constructed_atoms = 0
    population = []
    quarter = tuple(F(i, 4) for i in range(5))
    for n in range(1, 5):
        for m in range(n+1):
            subsets = [x for x in product((0, 1), repeat=n) if sum(x) <= m]
            # Orthogonal oracle: all unordered four-ticket schedules drawn
            # from the permitted binary subsets. Each ticket has mass 1/4.
            attained = set()
            schedule_count = 0
            for tickets in combinations_with_replacement(subsets, 4):
                attained.add(tuple(F(sum(t[i] for t in tickets), 4)
                                   for i in range(n)))
                schedule_count += 1
            schedules += schedule_count
            feasible_count = 0
            for eta in product(quarter, repeat=n):
                vector_cases += 1
                predicted = sum(eta) <= m
                assert (eta in attained) == predicted, (n, m, eta)
                if not predicted:
                    continue
                feasible_vectors += 1
                feasible_count += 1
                dist = coupled_distribution(eta)
                assert sum(p for _, p in dist) == 1
                assert all(p > 0 and sum(point) <= m for point, p in dist)
                for i in range(n):
                    assert sum(p*point[i] for point, p in dist) == eta[i]
                constructed_atoms += len(dist)
            population.append(dict(n=n, slots=m, attained_grid_vectors=len(attained),
                                   feasible_vectors=feasible_count,
                                   four_ticket_schedules=schedule_count))
    return dict(marginal_vector_cases=vector_cases,
                feasible_vectors=feasible_vectors,
                constructive_support_atoms=constructed_atoms,
                exhaustive_four_ticket_schedules=schedules,
                populations=population)


def joint_payoff(dist, changed, alpha, kappa, dependence):
    """Enumerate the actual audit subset and flags, not payoff differences.

    All projects have r=d=5, cH=4, cF=0. The entire population's
    contractual payoff is recorded, so unchanged projects cancel later.
    """
    answer = F(0)
    n = len(next(iter(dist))[0])
    grid = (F(1, 8), F(3, 8), F(5, 8), F(7, 8))
    for selected, selection_mass in dist:
        indices = [i for i, bit in enumerate(selected) if bit]
        if dependence == 'independent':
            draws = product(grid, repeat=len(indices))
            atom_mass = F(1, 4**len(indices))
        else:
            draws = [(u,)*len(indices) for u in grid]
            atom_mass = F(1, 4)
        for uniforms in draws:
            flags = {i for i, u in zip(indices, uniforms)
                     if u < (kappa if i in changed else alpha)}
            payoff = sum((-5 if i in flags else 5)
                         -(0 if i in changed else 4) for i in range(n))
            answer += selection_mass*atom_mass*payoff
    return answer


def coalition_checks():
    payoff_comparisons = gain_comparisons = captured_cases = 0
    schedules = 0
    for n in range(1, 4):
        for eta in product((F(0), F(1, 2), F(1)), repeat=n):
            dist = coupled_distribution(eta)
            schedules += 1
            for alpha, kappa, dependence in product(
                (F(0), F(1, 4)), (F(1, 2), F(1)),
                ('independent', 'common_uniform')):
                base = joint_payoff(dist, frozenset(), alpha, kappa, dependence)
                slacks = [q*(kappa-alpha)*10-4 for q in eta]
                for mask in product((0, 1), repeat=n):
                    changed = frozenset(i for i, bit in enumerate(mask) if bit)
                    if not changed:
                        continue
                    alternative = joint_payoff(dist, changed, alpha, kappa, dependence)
                    expected_gain = -sum(slacks[i] for i in changed)
                    assert alternative-base == expected_gain
                    payoff_comparisons += 1
                    for gain in (F(0), F(2 if len(changed) >= 2 else 0),
                                 F(len(changed), 2)):
                        direct_gain = alternative+gain-base
                        assert (direct_gain <= 0) == (gain <= sum(slacks[i] for i in changed))
                        gain_comparisons += 1
    for r, d, eta, alpha, kappa, costs in product(
        (0, 2, 5), (0, 1, 4), (F(0), F(1, 2), F(1)),
        (F(0), F(1, 2), F(1)), (F(0), F(1, 2), F(1)),
        ((1, 0), (2, 1))):
        if kappa > alpha:
            continue
        ch, cf = costs
        honest, false, _ = event_payoffs(r, d, ch, cf, F(0), alpha,
                                         kappa, 0, 1, eta)
        assert honest < false
        captured_cases += 1
    return dict(audit_marginal_vectors=schedules,
                direct_joint_payoff_comparisons=payoff_comparisons,
                coalition_gain_comparisons=gain_comparisons,
                detector_capture_cases=captured_cases,
                flag_dependence_laws=['independent uniforms','one common uniform'])


def reserve_checks():
    sequence_cases = stock_cases = path_replays = period_steps = 0
    distribution = Counter()
    for horizon in range(5):
        for refill in product(range(3), repeat=horizon):
            for bounds in product(range(3), repeat=horizon):
                sequence_cases += 1
                running = 0
                threshold = 0
                for cap, incoming in zip(bounds, refill):
                    running += cap-incoming
                    threshold = max(threshold, running)
                distribution[threshold] += 1
                # Explicit integer loss paths and state replay provide the
                # oracle; no restriction to the maximal loss path is made.
                losses = list(product(*(range(cap+1) for cap in bounds)))
                for initial in range(sum(bounds)+2):
                    stock_cases += 1
                    all_paths_safe = True
                    for loss in losses:
                        stock = initial
                        safe = True
                        for incoming, expense in zip(refill, loss):
                            stock += incoming
                            stock -= expense
                            safe = safe and stock >= 0
                            period_steps += 1
                        path_replays += 1
                        all_paths_safe = all_paths_safe and safe
                    assert all_paths_safe == (initial >= threshold), (
                        refill, bounds, initial, threshold)
    return dict(refill_bound_sequence_cases=sequence_cases,
                initial_stock_cases=stock_cases, explicit_loss_path_replays=path_replays,
                replayed_period_steps=period_steps,
                minimum_stock_distribution=dict(sorted(distribution.items())))


def named_examples():
    args = (5, 5, 4, 0, F(0), F(1, 10), F(9, 10), 3, 1)
    half = event_payoffs(*args, F(1, 2))
    assert half == (F(1, 2), F(1, 2), F(47, 20))
    terms = interval(5, 5, 5, 4, 0, F(0), 0, F(1, 10), F(9, 10), 3, 1)
    assert terms == (F(1, 2), F(1))
    assert coupled_distribution((F(1, 2), F(1, 2))) == (
        ((0, 1), F(1, 2)), ((1, 0), F(1, 2)))
    improved = interval(5, 5, 5, 4, 0, F(0), 0, F(1, 10), F(1), 3, 1)
    assert improved[0] == F(4, 9)
    higher = event_payoffs(*args, F(3, 5))
    assert higher == (F(2, 5), F(-2, 5), F(111, 50))
    slack = higher[0]-higher[1]
    assert slack == F(4, 5) and 2-2*slack == F(2, 5)
    inventory = [3]
    for incoming, loss in zip((0, 0, 3), (2, 1, 0)):
        inventory.append(inventory[-1]+incoming-loss)
    assert inventory == [3, 1, 0, 3]
    return dict(two_project_interval=terms, half_rate_payoffs=half,
                coupled_lottery=coupled_distribution((F(1, 2), F(1, 2))),
                independent_double_audit_probability=F(1, 4),
                improved_detection_lower_bound=improved[0],
                three_fifths_payoffs=higher, individual_slack=slack,
                two_project_synergy=2, profitable_coalition_gain=F(2, 5),
                recovery_refill=(0, 0, 3), recovery_bounds=(2, 1, 0),
                minimum_initial_stock=3, maximum_loss_inventory=inventory,
                label_grant_counterexample=dict(resource_reserve=5,grant_per_label=1,
                                                labels=6,total_claim=6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    result = args.output/'adversarial_results.json'
    if result.exists():
        raise RuntimeError('Refusing to overwrite recorded results.')
    findings = dict(
        author='Komorebi P.', status='passed', arithmetic='exact integer/Fraction',
        audit_intervals=audit_interval_checks(),
        audit_capacity=audit_capacity_checks(),
        coalitions=coalition_checks(),
        recovery_reserves=reserve_checks(),
        examples=named_examples(),
        scope='Bounded assertions in adversarial_contract.json; universal results require the proofs.',
        retention='Counts, population summaries, and named witnesses retained; all intermediate cases are reproducible from the frozen code and contract.',
    )
    result.write_text(json.dumps(encoded(findings), indent=2)+'\n')
    print(json.dumps(encoded({k:v for k,v in findings.items()
                             if k not in ('audit_capacity','examples')}),indent=2))


if __name__ == '__main__':
    main()
