"""Independent integer and rational checks of the capacity and observation models."""

import json
from fractions import Fraction as F
from functools import cache
from itertools import product


CAPACITIES = (1, 2, 4)
STAGE_COST = (1, 2, 1, 0, 0)
FAILED = 4
U = ((0, 0, 0), (1, 1, 2), (3, 4, 4), (5, 5, 6))
V = ((0, 0, 0), (1, 1, 3), (4, 6, 6), (5, 5, 7))
W = ((0, 0, 0), (0, 0, 1), (1, 2, 2), (2, 2, 3))
R = ((-1, 0, 0), (0, 0, 1), (1, 2, 2))


def potentials(table, capacity, stage):
    return table[stage][CAPACITIES.index(capacity)]


def physical_choices(capacity, stage, methods):
    """List physical choices before applying any payments or claim balances."""
    for maintain, advance, quantity, unit_cost in product(range(2), range(2), range(4), methods):
        if advance and stage >= 3:
            continue
        cost = maintain + advance * STAGE_COST[stage] + (quantity > 0) + quantity * unit_cost
        if cost <= capacity:
            restored_capacity = 4 if maintain else max(1, capacity - 2)
            yield maintain, advance, quantity, unit_cost, cost, restored_capacity


def certificate_counts():
    counts = dict.fromkeys(("bounty", "unit_royalty", "old_only", "failure",
                            "sequential_bounty", "retained_capped"), 0)
    for stage, capacity in product(range(5), CAPACITIES):
        if stage < 4:
            compulsory_method = (1,) if stage == 3 else (2,)
            for _, advance, q, _, cost, new_capacity in physical_choices(
                    capacity, stage, compulsory_method):
                next_stage = stage + advance
                for payment in range(capacity - cost + 1):
                    if payment and next_stage != 3:
                        continue
                    assert q <= 2 + potentials(U, capacity, stage) - potentials(U, new_capacity, next_stage)
                    assert payment + q + (q + 1) // 2 <= (
                        3 + potentials(V, capacity, stage) - potentials(V, new_capacity, next_stage)
                    )
                    counts["bounty"] += 1
                if cost + (q if stage == 3 else 0) <= capacity:
                    assert q <= 1 + potentials(W, capacity, stage) - potentials(W, new_capacity, next_stage)
                    counts["unit_royalty"] += 1

        methods = (1, 2) if stage == 3 else (2,)
        for _, advance, q, unit_cost, cost, new_capacity in physical_choices(capacity, stage, methods):
            # Pick the rules' two successor observation classes after validation.
            destinations = [(stage + advance, 0)]
            if stage == 1 and advance:
                destinations.extend(((0, 1), (FAILED, 1)))
            for new_stage, failed in destinations:
                old_base = 0 if stage == FAILED else stage
                new_base = 0 if new_stage == FAILED else new_stage
                if stage != 3 and new_stage != 3:
                    assert q <= (1 + potentials(R, capacity, old_base) -
                                 potentials(R, new_capacity, new_base) - 2 * failed)
                    counts["old_only"] += 1
                counts["failure"] += failed
                u = (potentials(U, capacity, old_base) - (capacity == 1 and old_base == 0))
                u_next = (potentials(U, new_capacity, new_base) -
                          (new_capacity == 1 and new_base == 0))
                v = (potentials(V, capacity, old_base) - 2 * (capacity == 1 and old_base == 0))
                v_next = (potentials(V, new_capacity, new_base) -
                          2 * (new_capacity == 1 and new_base == 0))
                for payment in range(capacity - cost + 1 if new_stage == 3 else 1):
                    assert q <= 2 + u - u_next - 4 * failed
                    assert payment + q + (q + 1) // 2 <= 3 + v - v_next - 6 * failed
                    counts["sequential_bounty"] += 1
                for payment in range(1 + min(q, capacity - cost) if unit_cost == 1 else 1):
                    assert q + payment <= 2 + u - u_next - 4 * failed
                    counts["retained_capped"] += 1
    assert counts["bounty"] == 72
    return counts


def outcomes(award, rule, attempts, *, deterministic=False, gamma=0, mandate=False, require_copy=False):
    """Return a tree outcome solver from raw physics, with no potentials or frontier formula."""

    @cache
    def walk(remaining, capacity, stage, failures, debt, copied):
        if not remaining:
            if capacity != 4 or debt or (require_copy and not copied):
                return frozenset()
            return frozenset({((stage, failures, 0),)})

        collected = set()
        methods = (1,) if deterministic and stage == 3 else (1, 2) if stage == 3 else (2,)
        for _, advance, q, unit_cost, cost, next_capacity in physical_choices(capacity, stage, methods):
            if advance and stage == 0 and failures == attempts:
                continue
            if mandate and not q:
                continue
            installing = stage == 2 and advance == 1
            balance = debt + award * installing
            if rule == "bounty":
                payments = range(min(balance, capacity - cost) + 1)
            elif rule == "cap":
                payments = (min(q, debt) if stage == 3 and unit_cost == 1 else 0,)
            else:
                payments = (q if stage == 3 and unit_cost == 1 else 0,)

            for copy_now, payment in product((False, True) if gamma and not copied else (False,),
                                             payments):
                if cost + payment + gamma * copy_now > capacity:
                    continue
                next_debt = balance - payment
                if stage == 1 and advance and not deterministic:
                    success = walk(remaining - 1, next_capacity, 2, failures, 0, copied or copy_now)
                    failure_stage = FAILED if failures + 1 == attempts else 0
                    failure = walk(remaining - 1, next_capacity, failure_stage, failures + 1, 0,
                                   copied or copy_now)
                    tails = (left + right for left, right in product(success, failure))
                else:
                    tails = walk(remaining - 1, next_capacity, stage + advance, failures, next_debt,
                                 copied or copy_now)
                for leaves in tails:
                    collected.add(tuple((j, i, q + total) for j, i, total in leaves))
        return frozenset(collected)

    return lambda horizon: walk(horizon, 4, 0, 0, 0, False)


def installed(remaining, award, rule):
    if rule == "bounty":
        last = min(2 * remaining - 6, 2 * (3 * remaining - 7 - award) // 3)
        return range(last + 1) if remaining >= 3 else range(0)
    return range(award, 2 * remaining - 6 - award + 1) if remaining >= 3 else range(0)


def weighted_value(leaves, conditional_probabilities):
    survival = F(1)
    answer = F(0)
    for index, (_, _, output) in enumerate(leaves):
        if index == len(leaves) - 1:
            return answer + survival * output
        theta = conditional_probabilities[index]
        answer += survival * theta * output
        survival *= 1 - theta
    raise AssertionError("A complete tree has at least one leaf.")


def finite_frontier_counts():
    counts = dict.fromkeys(("fixed_bounty_or_cap", "unit_royalty", "mandate", "required_copy",
                            "committed_vectors", "failure_only", "optional_values"), 0)
    for rule, award in product(("bounty", "cap"), range(6)):
        solve = outcomes(award, rule, 1, deterministic=True)
        mandate = outcomes(award, rule, 1, deterministic=True, mandate=True)
        for horizon in range(10):
            assert {q for (j, _, q), in solve(horizon) if j == 3} == set(installed(horizon, award, rule))
            assert mandate(horizon) == frozenset({((0, 0, horizon),)})
            counts["fixed_bounty_or_cap"] += 1
            counts["mandate"] += 1
    unit = outcomes(0, "royalty", 1, deterministic=True)
    unit_mandate = outcomes(0, "royalty", 1, deterministic=True, mandate=True)
    for horizon in range(10):
        outputs = [q for (j, _, q), in unit(horizon) if j == 3]
        assert max(outputs, default=None) == (horizon - 3 if horizon >= 3 else None)
        assert unit_mandate(horizon) == frozenset({((0, 0, horizon),)})
        counts["unit_royalty"] += 1
        counts["mandate"] += 1
    for gamma, award in product((1, 2, 3), range(5)):
        copy = outcomes(award, "bounty", 1, deterministic=True, gamma=gamma, require_copy=True)
        for horizon in (range(9) if gamma < 3 else (3,)):
            actual = {q for (j, _, q), in copy(horizon) if j == 3}
            assert actual == (set(installed(horizon, award, "bounty")) if gamma < 3 else set())
            counts["required_copy"] += 1

    for rule, award, attempts in product(("bounty", "cap"), range(4), range(3)):
        solve = outcomes(award, rule, attempts)
        for horizon in range(8):
            trees = solve(horizon)
            products = []
            for limit in range(1, attempts + 1):
                intervals = [installed(horizon - 2 * i, award, rule) for i in range(limit)]
                expect = set(product(*intervals, range(horizon - 2 * limit + 1)))
                actual = {tuple(q for _, _, q in leaves) for leaves in trees
                          if len(leaves) == limit + 1 and all(j == 3 for j, _, _ in leaves[:-1])}
                assert actual == expect, (rule, award, attempts, horizon, limit)
                products.append(expect)
                counts["committed_vectors"] += 1
                failures = {leaves[-1][2] for leaves in trees if len(leaves) == limit + 1}
                assert failures == set(range(horizon - 2 * limit + 1))
                counts["failure_only"] += 1
            for chances in product((F(0), F(1, 4), F(3, 4), F(1)), repeat=attempts):
                explicit = max(weighted_value(leaves, chances) for leaves in trees)
                best = F(horizon)
                for vectors in products:
                    for vector in vectors:
                        best = max(best, weighted_value(tuple((0, 0, q) for q in vector), chances))
                assert explicit == best
                counts["optional_values"] += 1
    return counts


def continuation_counts():
    kernel_cases = copy_cases = 0
    rates = (F(0), F(1, 4), F(1), F(5, 4), F(2), F(3))
    for rate, retain_old in product(rates, (False, True)):
        methods = (1, 2) if retain_old else (1,)
        edges = {c: [] for c in CAPACITIES}
        for capacity in CAPACITIES:
            for _, _, q, unit_cost, cost, next_capacity in physical_choices(capacity, 3, methods):
                remaining = capacity - cost - (rate * q if unit_cost == 1 else 0)
                if q and remaining >= 0:
                    edges[capacity].append((next_capacity, remaining))
        viable = set(CAPACITIES)
        while True:
            keep = {c for c in viable if any(nxt in viable for nxt, _ in edges[c])}
            if keep == viable:
                break
            viable = keep
        assert viable == ({4} if rate <= 1 or retain_old else set())
        kernel_cases += 1
        if not retain_old:
            # The full-capacity vertex is the only viable vertex when nonempty.
            for gamma in (F(1, 4), F(3, 4), F(1), F(3, 2)):
                feasible = any(nxt in viable and remaining >= gamma for nxt, remaining in edges[4])
                assert feasible == (gamma + rate <= 1)
                copy_cases += 1
    return {"royalty_kernels": kernel_cases, "copy_and_royalty": copy_cases}


def information_controls():
    @cache
    def tree_count(horizon, state, labelled):
        if not horizon:
            return 1
        next_states = ((state + 1) % 3, 0)
        observations = next_states if labelled else tuple(set(next_states))
        search = 1
        for next_state in observations:
            search *= tree_count(horizon - 1, next_state, labelled)
        return tree_count(horizon - 1, state, labelled) + search

    # A search from state 2 has two hidden event labels but only one observation.
    assert tree_count(2, 2, False) == 4
    assert tree_count(2, 2, True) == 6
    totals = {mode: sum(tree_count(h, x, labelled) for h, x in product(range(4), range(3)))
              for mode, labelled in (("observed", False), ("event_labelled", True))}
    # Each horizon/initial state pair repeats over 432 parameter specifications.
    assert tuple(432 * totals[mode] for mode in ("observed", "event_labelled")) == (46224, 66096)

    # With every branch certified, the success event still needs a funded tail
    # at theta=0. Failure after a maintained validation is possible; a bounty
    # of 3 with only H=3 is not fundable on success.
    h3 = outcomes(3, "bounty", 1)(3)
    assert any(len(leaves) == 2 for leaves in h3)  # optional abandonment is feasible
    assert not any(len(leaves) == 2 and leaves[0][0] == 3 for leaves in h3)
    # Nonincreasing chances are material in J.4.
    increasing = (F(1, 4), F(3, 4))
    assert weighted_value(((3, 0, 16), (4, 1, 10)), increasing) == F(23, 2)
    assert weighted_value(((3, 0, 16), (3, 1, 12), (4, 2, 8)), increasing) == F(49, 4)
    # Two binary policies with complementary output vectors cannot attain the
    # two-coordinate bound simultaneously. With one zero weight, either
    # appropriate maximizer attains the bound without changing feasibility.
    for theta, gap in ((F(0), F(0)), (F(1, 3), F(1, 3)), (F(1), F(0))):
        assert 1 - max(theta, 1 - theta) == gap
    return {
        "coincident_successor_horizon_2_observed_tree_count": 4,
        "coincident_successor_horizon_2_event_tree_count": 6,
        "terminal_grid_tree_occurrences": {mode: 432 * count for mode, count in totals.items()},
        "zero_probability_unfundable_branch": {"horizon": 3, "bounty": 3, "theta": "0"},
        "increasing_chances_one_attempt_two_attempt_values": ["23/2", "49/4"],
    }


if __name__ == "__main__":
    print(json.dumps({"local_certificates": certificate_counts(),
                      "finite_exact_comparisons": finite_frontier_counts(),
                      "continuation_graphs": continuation_counts(),
                      "information_controls": information_controls()}, indent=2))
