#!/usr/bin/env python3
"""Author: Komorebi P. Exact finite checks for Machine Societies II v0.2.

Run from the project root via the documented bounded computation-audit runner.
No network, random sampling, external packages, or changes to source_v01.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import importlib.util
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CHECKS = ROOT / 'manuscript_v02' / 'checks'
OUT = ROOT / 'manuscript_v02' / 'evidence'
OUT.mkdir(parents=True, exist_ok=True)
SOURCE = ROOT / 'source_v01' / 'machine_labor_four_slot_verifier.py'
COPY = CHECKS / SOURCE.name


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rational(q):
    q = F(q)
    return {'numerator': q.numerator, 'denominator': q.denominator, 'exact': str(q)}


# Reproduce the command documented in the recovered HANDOFF.md, using an exact
# byte copy of the original script. The original's six tolerance-based discount
# tests are retained verbatim and separately cross-checked in exact Q below.
assert SOURCE.read_bytes() == COPY.read_bytes(), 'Preserved source copy differs'
handoff = ROOT / 'source_v01' / 'HANDOFF.md'
assert 'python3 machine_labor_four_slot_verifier.py' in handoff.read_text()
expected_checksums = {}
for line in (ROOT / 'source_v01' / 'SHA256SUMS.txt').read_text().splitlines():
    digest, name = line.split(maxsplit=1)
    expected_checksums[name.strip()] = digest
assert sha256(SOURCE) == expected_checksums[SOURCE.name]
assert sha256(handoff) == expected_checksums[handoff.name]
reproduction = subprocess.run(
    ['python3', 'machine_labor_four_slot_verifier.py'],
    cwd=CHECKS, capture_output=True, text=True, timeout=10, check=False)
(OUT / 'v01_reproduction_stdout.txt').write_text(reproduction.stdout)
(OUT / 'v01_reproduction_stderr.txt').write_text(reproduction.stderr)
assert reproduction.returncode == 0, reproduction.stderr
assert 'All exact assertions passed.' in reproduction.stdout
spec = importlib.util.spec_from_file_location('archived_v01', COPY)
archived = importlib.util.module_from_spec(spec)
spec.loader.exec_module(archived)


# Independent finite implementation: derive a positive-service capacity bound,
# recursively count histories instead of constructing the source's frontier.
def independent_actions(c, k, mandatory):
    for maintenance, research in product((0, 1), repeat=2):
        if research and k:
            continue
        base = maintenance + 2 * research
        if not mandatory and base <= c:
            yield maintenance, research, 0
        positive_bound = (c - base - 1) // (2 - k)
        for q in range(1, positive_bound + 1):
            yield maintenance, research, q


@lru_cache(None)
def recursive_count_and_best(h, c, k, mandatory):
    if h == 0:
        return 1, 0
    count = 0
    best = None
    for maintenance, research, q in independent_actions(c, k, mandatory):
        next_c = 4 if maintenance else max(1, c - 2)
        next_k = max(k, research)
        number, value = recursive_count_and_best(h - 1, next_c, next_k, mandatory)
        count += number
        if number:
            candidate = q + value
            best = candidate if best is None else max(best, candidate)
    return count, best


four_slot = []
expected_free = [(6, 1), (28, 3), (120, 5), (524, 7), (2304, 9), (10148, 11)]
for h in range(1, 7):
    row = {'horizon': h}
    for mandatory in (False, True):
        got = recursive_count_and_best(h, 4, 0, mandatory)
        source_got = archived.enumerate_histories(h, mandatory)
        expected = (2, h) if mandatory else expected_free[h - 1]
        assert got == source_got == expected, (h, mandatory, got, source_got)
        row['mandatory_service' if mandatory else 'free'] = {
            'histories': got[0], 'max_output': got[1]}
    four_slot.append(row)
assert recursive_count_and_best(0, 4, 0, False) == (1, 0)
assert recursive_count_and_best(0, 4, 0, True) == (1, 0)

# Compare independent feasible action sets at every state in the finite state
# domain, not just visited states. This tests indexing and conditional research.
for c, k, mandatory in product(range(1, 5), (0, 1), (False, True)):
    assert set(independent_actions(c, k, mandatory)) == set(archived.admissible(c, k, mandatory))

exact_discounts = []
for delta in (F(0), F(1, 4), F(1, 2), F(51, 100), F(3, 4), F(1)):
    values = []
    for m0, d0, q0 in independent_actions(4, 0, False):
        c1, k1 = (4 if m0 else 2), d0
        for _, _, q1 in independent_actions(c1, k1, False):
            values.append(F(q0) + delta * q1)
    assert len(values) == 28
    expected = max(1 + delta, 3 * delta)
    assert max(values) == expected
    exact_discounts.append({'delta': rational(delta), 'histories': len(values),
                            'maximum': rational(expected)})

population = []
expected_population = [F(2), F(7, 2), F(9, 2), F(2), F(-1), F(-9, 2)]
for n in range(1, 7):
    benefit, cost, congestion = F(3 * min(n, 3)), F(n), F(n * (n - 1), 4)
    value = benefit - cost - congestion
    assert value == expected_population[n - 1]
    population.append({'n': n, 'benefit': rational(benefit), 'worker_cost': rational(cost),
                       'congestion': rational(congestion), 'net': rational(value)})
assert max(population, key=lambda r: F(r['net']['numerator'], r['net']['denominator']))['n'] == 3

# A owns a and wants c, B owns b and wants a, C owns c and wants b.
players, initial, desired = ('A', 'B', 'C'), ('a', 'b', 'c'), ('c', 'a', 'b')
def utility(i, good):
    return 1 if good == initial[i] else (2 if good == desired[i] else 0)
barter_pairs = []
for i, j in combinations(range(3), 2):
    after = list(initial)
    after[i], after[j] = after[j], after[i]
    values = [utility(a, good) for a, good in enumerate(after)]
    acceptable = values[i] >= 1 and values[j] >= 1
    assert not acceptable
    barter_pairs.append({'pair': [players[i], players[j]], 'allocation': after,
                         'utilities': values, 'individually_rational_for_both': acceptable})
all_allocations = []
for allocation in permutations(initial):
    values = [utility(i, good) for i, good in enumerate(allocation)]
    all_allocations.append({'allocation': list(allocation), 'utilities': values,
                            'all_strictly_improve': all(x > 1 for x in values)})
assert len(all_allocations) == 6
improving = [a for a in all_allocations if a['all_strictly_improve']]
assert improving == [{'allocation': ['c', 'a', 'b'], 'utilities': [2, 2, 2],
                      'all_strictly_improve': True}]

# Exact Shapley averages over all orders, for substitute goods. A coalition
# can deliver one accepted service iff it has at least one listed identity.
def substitute_shapley(identities):
    total = {i: F(0) for i in identities}
    orderings = list(permutations(identities))
    for order in orderings:
        coalition = set()
        for i in order:
            old = int(bool(coalition))
            coalition.add(i)
            total[i] += int(bool(coalition)) - old
    shares = {i: s / len(orderings) for i, s in total.items()}
    assert sum(shares.values(), F(0)) == 1
    assert all(s == F(1, len(identities)) for s in shares.values())
    return shares, len(orderings)
original, original_orders = substitute_shapley(('A', 'B'))
cloned, clone_orders = substitute_shapley(('A1', 'A2', 'B'))
assert original['A'] == F(1, 2)
assert cloned['A1'] + cloned['A2'] == F(2, 3)
assert sum(original.values(), F(0)) == sum(cloned.values(), F(0)) == 1

week_net = F(40) * 100 - 300
fallback_net = F(1, 20) * 10000 - 40
assert week_net == 3700
assert fallback_net == 460

# Survival timing: an active discovery survives each period independently with
# probability q; after its first failure it remains obsolete. End-period saving
# s is paid only if still active, discounted by delta**t for t=1,...,H.
delta, survival, saving, start_cost, horizon = F(9, 10), F(4, 5), F(100), F(30), 4
ratio = delta * survival
term_sum = sum((saving * ratio**t for t in range(1, horizon + 1)), F(0)) - start_cost
geometric = saving * ratio * (1 - ratio**horizon) / (1 - ratio) - start_cost
expected_value, probability_total = F(0), F(0)
trial_sequences = []
for flags in product((0, 1), repeat=horizon):
    probability = F(1)
    alive = True
    reward = -start_cost
    for t, flag in enumerate(flags, 1):
        probability *= survival if flag else 1 - survival
        alive = alive and bool(flag)
        if alive:
            reward += saving * delta**t
    probability_total += probability
    expected_value += probability * reward
    trial_sequences.append({'survival_trials': list(flags), 'probability': rational(probability),
                            'discounted_net': rational(reward)})
assert len(trial_sequences) == 16
assert probability_total == 1
assert expected_value == term_sum == geometric == F(2469354, 15625)

results = {
    'author': 'Komorebi P.',
    'outcome': 'implementation and finite assertions verified in the stated range',
    'archived_reproduction': {'command': ['python3', 'machine_labor_four_slot_verifier.py'],
        'cwd': 'manuscript_v02/checks', 'exit_code': reproduction.returncode,
        'archived_float_discount_tolerance': '1e-12',
        'new_discount_crosscheck': 'exact fractions.Fraction'},
    'four_slot': four_slot,
    'four_slot_exact_discounts': exact_discounts,
    'population': population,
    'population_correction': {'earlier_incorrect_values_n5_n6': ['1/2', '-3/2'],
        'correct_values_n5_n6': ['-1', '-9/2']},
    'barter': {'initial_allocation': list(initial), 'initial_utilities': [1, 1, 1],
        'bilateral_swaps': barter_pairs, 'all_six_allocations': all_allocations},
    'shapley_clone': {'game': 'v(S)=1 iff S is nonempty; no replication cost in this toy game',
        'original_orders': original_orders, 'clone_orders': clone_orders,
        'original_shares': {i: rational(v) for i, v in original.items()},
        'clone_shares': {i: rational(v) for i, v in cloned.items()},
        'controller_original': rational(original['A']),
        'controller_after_clone': rational(cloned['A1'] + cloned['A2'])},
    'one_week_savings': {'executions': 40, 'saving_per_execution': 100,
        'implementation_and_validation_cost': 300, 'net': rational(week_net)},
    'fallback': {'event_probability': rational(F(1, 20)), 'avoided_loss': 10000,
        'retention_cost': 40, 'net': rational(fallback_net)},
    'obsolescence': {'formula': '-K+s*sum((delta*q)**t, t=1..H)',
        'timing': 'End-period receipt only after survival of that period; first failure absorbs.',
        'H': horizon, 'delta': rational(delta), 'q': rational(survival),
        's': rational(saving), 'K': rational(start_cost), 'expectation': rational(expected_value),
        'enumerated_sequences': trial_sequences, 'probability_sum': rational(probability_total)},
    'limits': ['Finite specified inputs only; no empirical claims.',
        'Original floating-point checks are reproduced, not rewritten; their specified inputs are independently checked exactly.',
        'No all-horizons generalization of the unrestricted four-slot optimum.',
        'No terminal viability or reserve condition is imposed in the archived finite-horizon model; its optimum is not a sustainable long-run certificate.',
        'No implication that every cooperative allocation rule is susceptible to this exact clone example.']
}
(OUT / 'results.json').write_text(json.dumps(results, indent=2) + '\n')
provenance = {
    'author': 'Komorebi P.',
    'source_command_document': 'source_v01/HANDOFF.md',
    'documented_reproduction_command': 'python3 machine_labor_four_slot_verifier.py',
    'source_copy_byte_identical': True,
    'sources': [{'path': str(p.relative_to(ROOT)), 'sha256': sha256(p)} for p in
                (handoff, ROOT / 'source_v01' / 'SHA256SUMS.txt', SOURCE, COPY, Path(__file__))],
    'archived_checksum_matches': {SOURCE.name: True, handoff.name: True},
    'new_code_method': 'Independent recursive dynamic counting with exact capacity-derived action bounds; exact rational finite examples and complete small permutation/outcome enumerations.',
    'software': {'python': sys.version.split()[0], 'third_party_dependencies': []},
    'randomness_used': False,
    'results_sha256': sha256(OUT / 'results.json')
}
(OUT / 'source_provenance.json').write_text(json.dumps(provenance, indent=2) + '\n')
print('PASS: archived documented command; byte/hash source fidelity; finite four-slot independent cross-checks H=1..6; exact discounts; population; barter; Shapley cloning; savings; four-period obsolescence.')
print('Correct population nets:', ', '.join(str(x) for x in expected_population))
print('Shapley controller share:', original['A'], '->', cloned['A1'] + cloned['A2'])
print('Week/fallback net:', week_net, fallback_net)
print('Obsolescence expectation:', expected_value)
