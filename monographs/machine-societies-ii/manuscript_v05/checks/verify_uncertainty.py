#!/usr/bin/env python3
"""Author: Komorebi P. Exact nonanticipating validation-policy checks.

This program implements the finite contract in uncertainty_contract.json.
It does not prove an all-horizon formula. No floating point or sampling is used
for mathematical values. Run into a new directory with --output.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parents[2]
FAIL = -1
CAPACITIES = (1, 2, 4)
STAGES = (0, 1, 2, 3, FAIL)
RATES = tuple(map(Fraction, ('0', '1/4', '1/3', '1/2', '2/3', '3/4', '1')))
HMAX = 10
BMAX = 8
SMALL_H = 4
SMALL_B = (0, 1, 4)
COUNTS = defaultdict(int)


@lru_cache(None)
def actions(state, B, scheme):
    """Residual-budget construction; action=(m,a,q,p,k), k=0 old, 1 new."""
    c, j, d = state
    out = []
    stage_cost = {0: 1, 1: 2, 2: 1, 3: 0, FAIL: 0}[j]
    for m in (0, 1):
        for a in ((0, 1) if j in (0, 1, 2) else (0,)):
            residual = c - m - stage_cost * a
            if residual < 0:
                continue
            install = j == 2 and a == 1
            for method in ((0, 1) if j == 3 else (0,)):
                unit = 2 - method
                qs = ([0] if method == 0 else []) + list(range(1, max(0, (residual-1)//unit)+1))
                for q in qs:
                    after_service = residual - (q > 0) - unit*q
                    if scheme == 'bounty':
                        amount = d + B*install
                        payments = range(min(amount, after_service)+1)
                    else:
                        payments = (min(q, d) if j == 3 and method else 0,)
                    for p in payments:
                        if p > after_service:
                            continue
                        cp = 4 if m else max(1, c-2)
                        if scheme == 'bounty':
                            dp = d+B*install-p
                        else:
                            dp = B if install else d-p
                        if j == 1 and a:
                            next_states = ((cp, 2, 0), (cp, FAIL, 0))
                        else:
                            next_states = ((cp, j+a if a else j, dp),)
                        out.append(((m, a, q, p, method), next_states))
    assert len(out) == len(set(out)), ('duplicate primary action', state, B, scheme)
    return tuple(out)


@lru_cache(None)
def oracle(state, B, scheme):
    """Independent rectangular enumeration with direct defining predicates."""
    c, j, d = state
    out = []
    for m, a, q, p, k in itertools.product(range(2), range(2), range(4), range(5), range(2)):
        if a and j not in (0, 1, 2):
            continue
        if k and (j != 3 or q == 0):
            continue
        installation = (j, a) == (2, 1)
        if scheme == 'bounty':
            if p > d + (B if installation else 0):
                continue
        else:
            required = min(q, d) if j == 3 and k == 1 else 0
            if p != required:
                continue
        fixed = {0: 1, 1: 2, 2: 1, 3: 0, FAIL: 0}[j]
        used = m + fixed*a + int(q != 0) + (q if k else 2*q) + p
        if used > c:
            continue
        cp = 4 if m == 1 else (2 if c == 4 else 1)
        debt = (d + (B if installation else 0) - p) if scheme == 'bounty' else (B if installation else d-p)
        if (j, a) == (1, 1):
            successors = ((cp, 2, 0), (cp, FAIL, 0))
        else:
            jp = {0: 1, 2: 3}[j] if a else j
            successors = ((cp, jp, debt),)
        out.append(((m, a, q, p, k), successors))
    return tuple(out)


def accepted(state):
    """Optional endpoint: capacity restored; any installed reward exhausted."""
    return state[0] == 4 and state[2] == 0


def outcome_shift(outcome, q, p=0):
    qs, qf, ps, pf, zs, zf = outcome
    return qs+q, qf+q, ps+p, pf+p, zs, zf


def primary_recursions(B, scheme):
    @lru_cache(None)
    def tail(h, state):
        """Post-observation deterministic histories, indexed by (Q,P,z)."""
        assert state[1] in (2, 3, FAIL)
        if h == 0:
            return Counter({(0, 0, int(state[1] == 3)): 1}) if accepted(state) else Counter()
        found = Counter()
        for action, successors in actions(state, B, scheme):
            assert len(successors) == 1
            q, p = action[2:4]
            for (Q, P, z), number in tail(h-1, successors[0]).items():
                found[(Q+q, P+p, z)] += number
        return found

    @lru_cache(None)
    def policy(h, state):
        """A shared decision prefix branches only after observed validation."""
        assert state[1] in (0, 1) and state[2] == 0
        if h == 0:
            return Counter({(0, 0, 0, 0, 0, 0): 1}) if accepted(state) else Counter()
        found = Counter()
        for action, successors in actions(state, B, scheme):
            q, p = action[2:4]
            assert p == 0
            if len(successors) == 1:
                for result, number in policy(h-1, successors[0]).items():
                    found[outcome_shift(result, q)] += number
            else:
                for (qs, ps, zs), ns in tail(h-1, successors[0]).items():
                    for (qf, pf, zf), nf in tail(h-1, successors[1]).items():
                        assert pf == zf == 0
                        assert ps == B*zs
                        found[(qs+q, qf+q, ps, pf, zs, zf)] += ns*nf
        return found
    return policy, tail


def independent_event_decomposition(H, B, scheme):
    """Forward prefix/event decomposition, using only the rectangular oracle."""
    @lru_cache(None)
    def forward_tail(h, start):
        frontier = Counter({(start, 0, 0): 1})
        for _ in range(h):
            nxt = Counter()
            for (state, Q, P), number in frontier.items():
                for action, successors in oracle(state, B, scheme):
                    assert len(successors) == 1
                    nxt[(successors[0], Q+action[2], P+action[3])] += number
            frontier = nxt
        out = Counter()
        for (state, Q, P), number in frontier.items():
            if accepted(state):
                out[(Q, P, int(state[1] == 3))] += number
        return out

    prefix = Counter({((4, 0, 0), 0): 1})
    result = Counter()
    for t in range(H):
        nxt = Counter()
        for (state, Q), prefixes in prefix.items():
            for action, successors in oracle(state, B, scheme):
                assert action[3] == 0
                q = Q+action[2]
                if len(successors) == 1:
                    nxt[(successors[0], q)] += prefixes
                else:
                    success = forward_tail(H-t-1, successors[0])
                    failure = forward_tail(H-t-1, successors[1])
                    for (qs, ps, zs), ns in success.items():
                        for (qf, pf, zf), nf in failure.items():
                            result[(q+qs, q+qf, ps, pf, zs, zf)] += prefixes*ns*nf
        prefix = nxt
    for (state, Q), number in prefix.items():
        if accepted(state):
            result[(Q, Q, 0, 0, 0, 0)] += number
    return result


def bellman(B, scheme, theta, committed):
    """Separate expected-value recursion; no outcome-set formula is used."""
    @lru_cache(None)
    def value(h, state):
        if h == 0:
            valid = accepted(state) and (not committed or state[1] in (3, FAIL))
            return Fraction(0) if valid else None
        best = None
        for action, successors in oracle(state, B, scheme):
            values = [value(h-1, s) for s in successors]
            # Both contingent branches are certified, including at theta=0 or 1.
            if any(v is None for v in values):
                continue
            candidate = action[2] + (values[0] if len(values) == 1 else theta*values[0]+(1-theta)*values[1])
            if best is None or candidate > best:
                best = candidate
        return best
    return value


def explicit_policy_counter(H, B, scheme):
    """Actually expand small policy trees without memoization or state merging."""
    visits = {'deterministic_tail_leaves': 0, 'policy_tree_leaves': 0}
    def tail_walk(h, state, Q, P, history):
        if h == 0:
            visits['deterministic_tail_leaves'] += 1
            if accepted(state):
                yield Q, P, int(state[1] == 3), history
            return
        for action, successors in oracle(state, B, scheme):
            assert len(successors) == 1
            yield from tail_walk(h-1, successors[0], Q+action[2], P+action[3], history+(action,))

    out = Counter()
    def walk(h, state, Q, prefix):
        if h == 0:
            if accepted(state):
                out[(Q, Q, 0, 0, 0, 0)] += 1
                visits['policy_tree_leaves'] += 1
            return
        for action, successors in oracle(state, B, scheme):
            assert action[3] == 0
            q = Q+action[2]
            new_prefix = prefix+(action,)
            if len(successors) == 1:
                walk(h-1, successors[0], q, new_prefix)
            else:
                s_histories = list(tail_walk(h-1, successors[0], 0, 0, ()))
                f_histories = list(tail_walk(h-1, successors[1], 0, 0, ()))
                for qs, ps, zs, hs in s_histories:
                    for qf, pf, zf, hf in f_histories:
                        # Both branches explicitly inherit this identical prefix.
                        success_word, failure_word = new_prefix+hs, new_prefix+hf
                        assert success_word[:len(new_prefix)] == failure_word[:len(new_prefix)]
                        assert len(success_word) == len(failure_word) == H
                        assert ps == B*zs and pf == zf == 0
                        out[(q+qs, q+qf, ps, pf, zs, zf)] += 1
                        visits['policy_tree_leaves'] += 1
    walk(H, (4, 0, 0), 0, ())
    return out, visits


def proposed_branch_pairs(H, B, scheme):
    if scheme == 'bounty':
        if H < 3 or B > 3*H-7:
            return set()
        qmax = min(2*H-6, (2*(3*H-7-B))//3)
        low = 0
    else:
        if H < B+3:
            return set()
        qmax = 2*H-6-B
        low = B
    return set(itertools.product(range(low, qmax+1), range(H-1)))


def local_failure_potential():
    R = {0: {1: 0, 2: 0, 4: 0}, 1: {1: 0, 2: 0, 4: 1}, FAIL: {1: 1, 2: 1, 4: 2}}
    rows = []
    for c, j in itertools.product(CAPACITIES, (0, 1, FAIL)):
        for action, successors in oracle((c, j, 0), 0, 'bounty'):
            next_state = successors[-1] # validation chooses its failure edge
            cp, jp, _ = next_state
            residual = 1+R[j][c]-R[jp][cp]-action[2]
            assert residual >= 0, ('failure potential', (c, j), action, next_state)
            rows.append({'state': [c, j], 'action': list(action), 'next': [cp, jp], 'residual': residual})
    return {'table': R, 'transitions': rows, 'count': len(rows), 'endpoint_difference': R[FAIL][4]-R[0][4]}


def run():
    for scheme in ('bounty', 'capped'):
        for B in range(BMAX+1):
            for c, j in itertools.product(CAPACITIES, STAGES):
                for d in (range(B+1) if j == 3 else (0,)):
                    state = c, j, d
                    a, b = actions(state, B, scheme), oracle(state, B, scheme)
                    assert set(a) == set(b), ('action disagreement', state, B, scheme)
                    assert len(b) == len(set(b))
                    COUNTS['action_catalogues'] += 1
                    COUNTS['action_shapes_across_catalogues'] += len(a)
    result = {'author': 'Komorebi P.', 'scope': 'Finite exact nonanticipating-policy checks', 'cases': [], 'full_policy_cases': [], 'local_failure_potential': local_failure_potential()}
    for scheme in ('bounty', 'capped'):
        for B in range(BMAX+1):
            policy, tail = primary_recursions(B, scheme)
            horizons = tuple(range(HMAX+1)) + ((12,) if B == 4 else ())
            optional_values = {theta: bellman(B, scheme, theta, False) for theta in RATES}
            committed_values = {theta: bellman(B, scheme, theta, True) for theta in RATES}
            for H in horizons:
                outcomes = policy(H, (4, 0, 0))
                independently = independent_event_decomposition(H, B, scheme)
                assert outcomes == independently, ('event decomposition disagreement', H, B, scheme)
                COUNTS['complete_policy_counter_comparisons'] += 1
                committed = {(x[0], x[1]) for x in outcomes if x[4] == 1}
                expected = proposed_branch_pairs(H, B, scheme)
                assert committed == expected, ('branch rectangle', H, B, scheme, sorted(committed-expected)[:5], sorted(expected-committed)[:5])
                COUNTS['complete_branch_set_formula_checks'] += 1
                for x in outcomes:
                    assert x[2] == B*x[4] and x[3] == x[5] == 0
                    if x[4]:
                        assert x[1] <= H-2
                theta_rows = []
                for theta in RATES:
                    computed = max(theta*x[0]+(1-theta)*x[1] for x in outcomes)
                    counted_committed = max((theta*qs+(1-theta)*qf for qs, qf in committed), default=None)
                    oracle_opt = optional_values[theta](H, (4, 0, 0))
                    oracle_comm = committed_values[theta](H, (4, 0, 0))
                    assert computed == oracle_opt and counted_committed == oracle_comm, ('Bellman disagreement', scheme, H, B, theta)
                    formula_comm = None if not expected else theta*max(qs for qs, qf in expected)+(1-theta)*(H-2)
                    formula_opt = Fraction(H) if formula_comm is None else max(Fraction(H), formula_comm)
                    assert oracle_comm == formula_comm and oracle_opt == formula_opt, ('expected maximum formula', scheme, H, B, theta)
                    COUNTS['expected_bellman_comparisons'] += 2
                    COUNTS['expected_optimum_formula_checks'] += 2
                    values = {theta*qs+(1-theta)*qf for qs, qf in committed}
                    theta_rows.append({'theta': theta, 'committed_max_Q': counted_committed, 'optional_max_Q': computed, 'committed_expected_P': theta*B if committed else None, 'committed_expected_Q_value_count': len(values)})
                result['cases'].append({'scheme': scheme, 'H': H, 'B': B, 'scope': 'main grid' if H <= HMAX else 'single declared threshold illustration', 'optional_outcome_count': len(outcomes), 'optional_policy_count': sum(outcomes.values()), 'committed_branch_pairs': sorted(committed), 'committed_policy_count': sum(n for x, n in outcomes.items() if x[4]), 'theta_results': theta_rows})
                if H <= SMALL_H and B in SMALL_B:
                    direct, visits = explicit_policy_counter(H, B, scheme)
                    assert direct == outcomes, ('explicit policy-tree disagreement', H, B, scheme)
                    COUNTS['full_policy_cases'] += 1
                    for k, v in visits.items():
                        COUNTS[k] += v
                    result['full_policy_cases'].append({'scheme': scheme, 'H': H, 'B': B, **visits})
            policy.cache_clear(); tail.cache_clear()
            for function in list(optional_values.values())+list(committed_values.values()):
                function.cache_clear()
    # A recorded counterexample to substituting expected bounty in pathwise funding.
    case = next(row for row in result['cases'] if row['scheme']=='bounty' and row['H']==3 and row['B']==3)
    assert case['committed_branch_pairs'] == []
    assert Fraction(1,2)*3 <= 3*3-7
    result['expected_budget_counterexample'] = {'H': 3, 'B': 3, 'theta': Fraction(1,2), 'mean_bounty': Fraction(3,2), 'success_branch_payment_capacity': 2, 'substituted_mean_bound_passes': True, 'committed_branch_set_empty': True, 'interpretation': 'Replacing B by theta*B in the conditional installed funding bound admits an infeasible promise; this is not a counterexample to the correctly stated branchwise model.'}
    COUNTS['expected_budget_counterexamples_verified'] = 1
    COUNTS['failure_potential_transitions'] = result['local_failure_potential']['count']
    assert COUNTS['action_catalogues'] == 486
    assert COUNTS['complete_branch_set_formula_checks'] == 200
    assert COUNTS['full_policy_cases'] == 30
    assert COUNTS['expected_bellman_comparisons'] == 2800
    result['counts'] = dict(COUNTS)
    return result


def serial(obj):
    if isinstance(obj, Fraction):
        return str(obj)
    if isinstance(obj, dict):
        return {str(k): serial(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [serial(x) for x in obj]
    return obj


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    for name in ('uncertainty_results.json', 'uncertainty_provenance.json'):
        if (output/name).exists():
            raise SystemExit(f'Refusing to overwrite scientific result: {output/name}')
    result = serial(run())
    encoded = json.dumps(result, indent=2)+'\n'
    assert json.loads(encoded) == result
    (output/'uncertainty_results.json').write_text(encoded)
    inputs = ['manuscript_v05/notes/TARGET.md', 'manuscript_v05/notes/BASE_CHECKPOINT.json', 'manuscript_v05/checks/verify_uncertainty.py']
    provenance = {'author': 'Komorebi P.', 'python': sys.version, 'platform': platform.platform(), 'arithmetic': 'Python integers and fractions.Fraction; no random sampling', 'input_sha256': {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in inputs}, 'independence': 'Residual-budget actions versus rectangular direct-predicate oracle; backward shared-prefix outcome counters versus forward validation-event decomposition; direct expected-value Bellman recursions; explicit short policy-tree expansion without memoization.', 'scope': 'H0..10 and B0..8 for both schemes, plus only H12/B4; seven declared rational theta values; explicit trees H0..4 at B0,1,4; all finite local failure-potential actions.'}
    (output/'uncertainty_provenance.json').write_text(json.dumps(provenance, indent=2)+'\n')
    print(json.dumps({'status': 'finite checks passed', 'counts': result['counts'], 'result_files': ['uncertainty_results.json', 'uncertainty_provenance.json']}))


if __name__ == '__main__':
    main()
