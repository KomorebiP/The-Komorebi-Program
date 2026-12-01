#!/usr/bin/env python3
"""Author: Komorebi P. Exact finite sequential-discovery verification.

Independent action constructions, backward branch-set recursion, forward
observation-event decomposition, full optional Bellman optimization, and short
explicit policy trees. This checks a declared finite contract, not every horizon.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from math import lcm
from pathlib import Path
import platform
import sys

ROOT = Path(__file__).resolve().parents[2]
FAIL = -1
CAPACITIES = (1, 2, 4)
COUNTS = defaultdict(int)
HMAX, BMAX, NMAX = 10, 5, 3
TARGET_SHA = 'aac341ccf763f5c535df18376309615e79cf114bd95ebb45e16fe367763a8af7'
BASE_SHA = 'df4a23685eb6eeb16d1d46c437dc7e396cd1b7443d41ff92e604f44a83aa2151'
SCHEMES = ('bounty', 'cap')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def initial(N):
    return (4, 0 if N else FAIL, 0, 0)


@lru_cache(None)
def actions(state, B, scheme, N):
    """Residual-budget construction. State=(c,j,d,i), action=(m,a,q,p,new)."""
    c, j, d, i = state
    permitted = j == 2 or (j in (0, 1) and i < N)
    g = {0: 1, 1: 2, 2: 1, 3: 0, FAIL: 0}[j]
    result = []
    for m in (0, 1):
        for a in ((0, 1) if permitted else (0,)):
            left = c - m - g*a
            if left < 0:
                continue
            installing = j == 2 and a == 1
            for new in ((0, 1) if j == 3 else (0,)):
                unit = 2-new
                quantities = ([0] if not new else []) + list(range(1, max(0, (left-1)//unit)+1))
                for q in quantities:
                    spare = left-int(q > 0)-unit*q
                    if scheme == 'bounty':
                        payments = range(min(spare, d+B*installing)+1)
                    else:
                        payments = (min(q, d) if new else 0,)
                    for p in payments:
                        if p > spare:
                            continue
                        cp = 4 if m else max(1, c-2)
                        dp = d+B*installing-p if scheme == 'bounty' else (B if installing else d-p)
                        if j == 1 and a:
                            fail_i = i+1
                            fail_j = FAIL if fail_i == N else 0
                            successors = ((cp, 2, 0, i), (cp, fail_j, 0, fail_i))
                        else:
                            successors = ((cp, j+a if a else j, dp, i),)
                        result.append(((m, a, q, p, new), successors))
    assert len(result) == len(set(result)), ('duplicate action', state, B, scheme, N)
    return tuple(result)


@lru_cache(None)
def oracle(state, B, scheme, N):
    """Direct rectangular enumeration, separately implementing eligibility and transitions."""
    c, j, d, failures = state
    found = []
    for m, advance, q, p, new in itertools.product(range(2), range(2), range(4), range(5), range(2)):
        if advance and not (j == 2 or (j in (0, 1) and failures < N)):
            continue
        if new and (j != 3 or q == 0):
            continue
        install = (j, advance) == (2, 1)
        if scheme == 'bounty':
            if p > d+(B if install else 0):
                continue
        elif p != (min(q, d) if new and j == 3 else 0):
            continue
        fixed = {0: 1, 1: 2, 2: 1, 3: 0, FAIL: 0}[j]
        cost = m + advance*fixed + int(q != 0) + (q if new else 2*q) + p
        if cost > c:
            continue
        after_c = 4 if m == 1 else (2 if c == 4 else 1)
        after_d = (d+(B if install else 0)-p) if scheme == 'bounty' else (B if install else d-p)
        if (j, advance) == (1, 1):
            successors = ((after_c, 2, 0, failures),
                          (after_c, -1 if failures+1 >= N else 0, 0, failures+1))
        else:
            after_j = ({0: 1, 2: 3}[j] if advance else j)
            successors = ((after_c, after_j, after_d, failures),)
        found.append(((m, advance, q, p, new), successors))
    return tuple(found)


def restored(state):
    return state[0] == 4 and state[2] == 0


def valid_states(B, N):
    for i in range(N):
        for j in (0, 1, 2, 3):
            for c in CAPACITIES:
                for d in (range(B+1) if j == 3 else (0,)):
                    yield c, j, d, i
    for c in CAPACITIES:
        yield c, FAIL, 0, N


def backward_sets(B, scheme, N):
    @lru_cache(None)
    def success_tail(h, state):
        assert state[1] in (2, 3)
        if not h:
            return frozenset({0}) if restored(state) and state[1] == 3 else frozenset()
        out = set()
        for act, nxt in actions(state, B, scheme, N):
            assert len(nxt) == 1
            out.update(act[2]+v for v in success_tail(h-1, nxt[0]))
        return frozenset(out)

    @lru_cache(None)
    def branch(h, state):
        c, j, d, i = state
        assert j in (0, 1, FAIL)
        if not h:
            return frozenset({(0,)}) if j == FAIL and restored(state) else frozenset()
        out = set()
        for act, nxt in actions(state, B, scheme, N):
            assert act[3] == 0
            if len(nxt) == 1:
                out.update(tuple(act[2]+v for v in row) for row in branch(h-1, nxt[0]))
            else:
                successes = success_tail(h-1, nxt[0])
                failures = branch(h-1, nxt[1])
                for s in successes:
                    for f in failures:
                        out.add((act[2]+s,)+tuple(act[2]+v for v in f))
        return frozenset(out)
    return branch


def forward_sets(B, scheme, N):
    """Shared spines are enumerated forward until each possible observation time."""
    @lru_cache(None)
    def tail(h, state, must_install):
        frontier = {(state, 0)}
        for _ in range(h):
            nxt_frontier = set()
            for s, total in frontier:
                for act, nxt in oracle(s, B, scheme, N):
                    assert len(nxt) == 1
                    nxt_frontier.add((nxt[0], total+act[2]))
            frontier = nxt_frontier
        return frozenset(total for s, total in frontier if restored(s) and (not must_install or s[1] == 3))

    @lru_cache(None)
    def event(h, state):
        if state[1] == FAIL:
            return frozenset((q,) for q in tail(h, state, False))
        frontier = {(state, 0)}
        result = set()
        for elapsed in range(h):
            next_spine = set()
            for s, total in frontier:
                for act, nxt in oracle(s, B, scheme, N):
                    assert act[3] == 0
                    before = total+act[2]
                    if len(nxt) == 1:
                        next_spine.add((nxt[0], before))
                    else:
                        successes = tail(h-elapsed-1, nxt[0], True)
                        failures = event(h-elapsed-1, nxt[1])
                        for qs in successes:
                            for qf in failures:
                                result.add((before+qs,)+tuple(before+x for x in qf))
            frontier = next_spine
        return frozenset(result)
    return event


def probabilities(N):
    if N == 0:
        return ((),)
    raw = [('0',)*N, ('1',)*N, ('1/2',)*N,
           ('1/4', '3/4', '1/3')[:N], ('3/4', '1/4', '2/3')[:N]]
    return tuple(dict.fromkeys(tuple(Fraction(x) for x in row) for row in raw))


def weights(theta):
    survival = Fraction(1)
    out = []
    for t in theta:
        out.append(survival*t)
        survival *= 1-t
    out.append(survival)
    assert sum(out) == 1
    return tuple(out)


def weighted_max(rows, w):
    if not rows:
        return None
    denominator = lcm(*(x.denominator for x in w))
    integers = tuple(int(x*denominator) for x in w)
    return Fraction(max(sum(a*b for a, b in zip(integers, row)) for row in rows), denominator)


def bellman(B, scheme, N, theta, committed):
    """Full action domain. Unfinished or uninstalled success may end only in optional mode."""
    @lru_cache(None)
    def value(h, state):
        if not h:
            ok = restored(state) and (not committed or state[1] in (3, FAIL))
            return Fraction(0) if ok else None
        best = None
        for act, nxt in oracle(state, B, scheme, N):
            continuation = tuple(value(h-1, s) for s in nxt)
            if any(v is None for v in continuation):
                continue
            if len(nxt) == 1:
                candidate = act[2]+continuation[0]
            else:
                t = theta[state[3]]
                candidate = act[2]+t*continuation[0]+(1-t)*continuation[1]
            best = candidate if best is None or candidate > best else best
        return best
    return value


def rectangle(H, B, K, scheme):
    if K == 0:
        return frozenset((q,) for q in range(H+1))
    last = H-2*(K-1)
    if scheme == 'bounty':
        if last < 3 or B > 3*last-7:
            return frozenset()
        overhead = max(6, (16+2*B)//3)
        starts = 0
    else:
        if last < B+3:
            return frozenset()
        overhead, starts = 6+B, B
    ranges = [range(starts, 2*(H-2*k)-overhead+1) for k in range(K)]
    ranges.append(range(H-2*K+1))
    return frozenset(itertools.product(*ranges))


def formula_committed(H, B, theta, scheme):
    K = len(theta)
    if K == 0:
        return Fraction(H)
    last = H-2*(K-1)
    if scheme == 'bounty':
        if last < 3 or B > 3*last-7:
            return None
        overhead = max(6, (16+2*B)//3)
    else:
        if last < B+3:
            return None
        overhead = 6+B
    corner = tuple(2*(H-2*k)-overhead for k in range(K))+(H-2*K,)
    return sum(p*q for p, q in zip(weights(theta), corner))


def formula_optional(H, B, theta, scheme):
    values = [formula_committed(H, B, theta[:K], scheme) for K in range(len(theta)+1)]
    return max(x for x in values if x is not None)


def explicit_check(H, B, N, scheme):
    """Expand short concrete trees without state aggregation or memoization."""
    theta = tuple(map(Fraction, ('1/4', '3/4')[:N]))
    visits = {'leaf_visits': 0, 'accepted_trees': 0, 'replayed_terminal_branches': 0}
    def walk(h, state):
        if h == 0:
            visits['leaf_visits'] += 1
            if restored(state):
                yield Fraction(0), ()
            return
        for act, nxt in oracle(state, B, scheme, N):
            if len(nxt) == 1:
                for val, child in walk(h-1, nxt[0]):
                    yield act[2]+val, (act, child)
            else:
                failure_trees = tuple(walk(h-1, nxt[1]))
                for vs, ts in walk(h-1, nxt[0]):
                    for vf, tf in failure_trees:
                        t = theta[state[3]]
                        yield act[2]+t*vs+(1-t)*vf, (act, ts, tf)
    def replay(h, state, tree):
        if h == 0:
            assert tree == () and restored(state)
            visits['replayed_terminal_branches'] += 1
            return Fraction(0)
        assert tree
        possible = dict(actions(state, B, scheme, N))
        act = tree[0]
        assert act in possible
        nxt = possible[act]
        assert len(tree) == len(nxt)+1
        vals = tuple(replay(h-1, s, child) for s, child in zip(nxt, tree[1:]))
        if len(nxt) == 1:
            return act[2]+vals[0]
        t = theta[state[3]]
        return act[2]+t*vals[0]+(1-t)*vals[1]
    maximum = None
    value_counts = Counter()
    for val, tree in walk(H, initial(N)):
        assert val == replay(H, initial(N), tree)
        visits['accepted_trees'] += 1
        value_counts[str(val)] += 1
        maximum = val if maximum is None or val > maximum else maximum
    expected = bellman(B, scheme, N, theta, False)(H, initial(N))
    assert maximum == expected, ('explicit optional mismatch', H, B, N, scheme, maximum, expected)
    return {'H': H, 'B': B, 'N': N, 'scheme': scheme,
            'theta': [str(t) for t in theta], 'maximum': str(maximum),
            'expected_value_counts': dict(sorted(value_counts.items())), **visits}


def local_certificates():
    """Finite local certificates on the altered reset edge and all prior edges."""
    U = {0: (-1, 0, 0), 1: (1, 1, 2), 2: (3, 4, 4), 3: (5, 5, 6), FAIL: (-1, 0, 0)}
    V = {0: (-2, 0, 0), 1: (1, 1, 3), 2: (4, 6, 6), 3: (5, 5, 7), FAIL: (-2, 0, 0)}
    R = {0: (-1, 0, 0), 1: (0, 0, 1), 2: (1, 2, 2), FAIL: (-1, 0, 0)}
    def potential(table, state, step):
        c, j, d, i = state
        return table[j][CAPACITIES.index(c)]+step*i
    records = []
    tallies = Counter()
    for N in range(1, 4):
        for state in valid_states(4, N):
            # d=4 at installed stage gives all affordable p in the debt envelope.
            if state[1] == 3 and state[2] != 4:
                continue
            for act, nxt in oracle(state, 4, 'bounty', N):
                for successor in nxt:
                    q, p = act[2:4]
                    u_rhs = 2+potential(U, state, 4)-potential(U, successor, 4)
                    v_rhs = 3+potential(V, state, 6)-potential(V, successor, 6)
                    assert q <= u_rhs, ('U', N, state, act, successor, u_rhs)
                    assert p+q+(q+1)//2 <= v_rhs, ('V', N, state, act, successor, v_rhs)
                    tallies['bounty_edges'] += 1
                    if state[1] != 3 and not (state[1] == 2 and act[1]):
                        r_rhs = 1+potential(R, state, 2)-potential(R, successor, 2)
                        assert q <= r_rhs, ('R', N, state, act, successor, r_rhs)
                        tallies['old_service_edges'] += 1
        for state in valid_states(3, N):
            for act, nxt in oracle(state, 3, 'cap', N):
                for successor in nxt:
                    rhs = 2+potential(U, state, 4)-potential(U, successor, 4)
                    assert act[2]+act[3] <= rhs, ('cap U', N, state, act, successor, rhs)
                    tallies['cap_edges'] += 1
        records.append({'N': N, 'cumulative_counts': dict(tallies)})
    return {'capacity_order': list(CAPACITIES), 'U_base': {str(k): list(v) for k, v in U.items()},
            'V_base': {str(k): list(v) for k, v in V.items()},
            'R_base': {str(k): list(v) for k, v in R.items()},
            'failure_increments': {'U': 4, 'V': 6, 'R': 2},
            'counts': dict(tallies), 'per_N_cumulative_counts': records,
            'scope': 'All physical local bounty-envelope edges, cap states d=0..3, and noninstalling old-service edges for N=1,2,3; this finite certificate check does not by itself prove arbitrary N.'}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    targets = [out/'sequential_results.json', out/'sequential_provenance.json']
    assert all(not p.exists() for p in targets), 'Do not overwrite recorded results.'
    target = ROOT/'manuscript_v06/notes/TARGET.md'
    base = ROOT/'manuscript_v06/notes/BASE_CHECKPOINT.json'
    assert sha(target) == TARGET_SHA and sha(base) == BASE_SHA
    contract_path = ROOT/'manuscript_v06/checks/sequential_contract.json'
    contract = json.loads(contract_path.read_text())
    assert contract['mathematics']['bounds']['H'] == [0, HMAX]
    assert contract['mathematics']['bounds']['B'] == [0, BMAX]
    assert contract['mathematics']['bounds']['N'] == [0, NMAX]

    # All valid bounded state/action catalogues, including otherwise unreachable states.
    for scheme, B, N in itertools.product(SCHEMES, range(BMAX+1), range(NMAX+1)):
        for state in valid_states(B, N):
            left, right = actions(state, B, scheme, N), oracle(state, B, scheme, N)
            assert len(left) == len(set(left)) and len(right) == len(set(right))
            assert set(left) == set(right), ('action catalogue', state, B, scheme, N)
            COUNTS['action_catalogues'] += 1
            COUNTS['parameterized_action_shapes'] += len(left)

    cases = []
    for scheme, B, N in itertools.product(SCHEMES, range(BMAX+1), range(NMAX+1)):
        horizons = list(range(HMAX+1))
        if (B, N) == (4, 2):
            horizons.append(12)
        backward = backward_sets(B, scheme, N) if N else None
        forward = forward_sets(B, scheme, N) if N else None
        optional = {theta: bellman(B, scheme, N, theta, False) for theta in probabilities(N)}
        committed = {theta: bellman(B, scheme, N, theta, True) for theta in probabilities(N)}
        for H in horizons:
            rows = None
            if N:
                rows = backward(H, initial(N))
                direct = forward(H, initial(N))
                assert rows == direct, ('branch-set algorithms', H, B, N, scheme)
                expected = rectangle(H, B, N, scheme)
                assert rows == expected, ('branch rectangle', H, B, N, scheme, len(rows), len(expected))
                COUNTS['complete_branch_set_comparisons'] += 1
                COUNTS['branch_vectors_across_cases'] += len(rows)
            rates = []
            for theta in probabilities(N):
                actual_optional = optional[theta](H, initial(N))
                expected_optional = formula_optional(H, B, theta, scheme)
                assert actual_optional == expected_optional, ('optional formula', H, B, N, scheme, theta, actual_optional, expected_optional)
                COUNTS['optional_expected_comparisons'] += 1
                actual_committed = committed[theta](H, initial(N))
                expected_committed = formula_committed(H, B, theta, scheme)
                assert actual_committed == expected_committed, ('committed formula', H, B, N, scheme, theta, actual_committed, expected_committed)
                COUNTS['committed_formula_comparisons'] += 1
                if N:
                    complete_max = weighted_max(rows, weights(theta))
                    assert actual_committed == complete_max, ('full-set maximum', H, B, N, scheme, theta, actual_committed, complete_max)
                    COUNTS['committed_full_set_comparisons'] += 1
                rates.append({'theta': [str(t) for t in theta],
                              'optional_maximum': str(actual_optional),
                              'committed_maximum': str(actual_committed) if actual_committed is not None else None,
                              'committed_installation_probability': str(1-weights(theta)[-1]) if actual_committed is not None else None,
                              'committed_expected_award': str(B*(1-weights(theta)[-1])) if actual_committed is not None else None})
            cases.append({'scheme': scheme, 'H': H, 'B': B, 'N': N,
                          'scope': 'main grid' if H <= HMAX else 'declared H12 B4 N2 illustration',
                          'committed_branch_vectors': [list(row) for row in sorted(rows)] if rows is not None else None,
                          'probability_results': rates})
            COUNTS['parameter_cases'] += 1

    explicit = []
    for H, B, N, scheme in itertools.product(range(5), (0, 4), range(3), SCHEMES):
        result = explicit_check(H, B, N, scheme)
        explicit.append(result)
    for scheme in SCHEMES:
        explicit.append(explicit_check(5, 0, 2, scheme))
    COUNTS['explicit_policy_cases'] = len(explicit)
    COUNTS['explicit_accepted_policy_trees'] = sum(x['accepted_trees'] for x in explicit)
    COUNTS['explicit_leaf_visits'] = sum(x['leaf_visits'] for x in explicit)
    COUNTS['explicit_replayed_terminal_branches'] = sum(x['replayed_terminal_branches'] for x in explicit)
    certificates = local_certificates()
    theta = (Fraction(1, 4), Fraction(3, 4))
    example = {scheme: {'one_attempt': str(formula_committed(12, 4, theta[:1], scheme)),
                        'two_attempts': str(formula_committed(12, 4, theta, scheme)),
                        'optional': str(formula_optional(12, 4, theta, scheme))} for scheme in SCHEMES}
    assert example['bounty'] == {'one_attempt': '23/2', 'two_attempts': '49/4', 'optional': '49/4'}
    assert example['cap'] == {'one_attempt': '11', 'two_attempts': '85/8', 'optional': '12'}
    assert COUNTS['parameter_cases'] == 2*6*4*11+2
    assert COUNTS['complete_branch_set_comparisons'] == 2*6*3*11+2
    assert COUNTS['explicit_policy_cases'] == 5*2*3*2+2
    results = {'author': 'Komorebi P.', 'scope': contract['mathematics'], 'cases': cases,
               'explicit_policy_cases': explicit, 'local_certificates': certificates,
               'retry_option_example': {'H': 12, 'B': 4, 'theta': ['1/4', '3/4'],
                                        'installation_probability': '13/16', 'expected_award': '13/4',
                                        'baseline_Q': 12, 'schemes': example},
               'counts': dict(COUNTS)}
    encoded = json.dumps(results, indent=2, sort_keys=True)+'\n'
    assert json.loads(encoded) == results
    targets[0].write_text(encoded)
    inputs = [target, base, contract_path, Path(__file__).resolve()]
    provenance = {'author': 'Komorebi P.', 'python': sys.version, 'platform': platform.platform(),
                  'arithmetic': 'Python arbitrary-precision integers and fractions.Fraction; no sampling or tolerance',
                  'inputs': {str(p.relative_to(ROOT)): sha(p) for p in inputs},
                  'results_sha256': sha(targets[0])}
    targets[1].write_text(json.dumps(provenance, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': 'all declared assertions passed', 'counts': dict(COUNTS),
                      'local_certificate_counts': certificates['counts'], 'retry_option_example': example}, indent=2))


if __name__ == '__main__':
    main()
