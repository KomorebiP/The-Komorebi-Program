"""Exact finite spot checks for the independent foundation/Appendix G audit."""
from collections import Counter
from fractions import Fraction
from itertools import product


def actions(state):
    capacity, installed = state
    # With capacity at most 4 and unit marginal cost at least 1, q>4 is infeasible.
    for maintenance, research, quantity in product(range(2), range(2), range(5)):
        if research and installed:
            continue
        cost = maintenance + 2 * research + (quantity > 0) + (2 - installed) * quantity
        if cost <= capacity:
            next_capacity = 4 if maintenance else max(1, capacity - 2)
            yield (quantity, (next_capacity, installed or research))


def step(history_counts, mandatory=False):
    next_counts = Counter()
    for (state, total), count in history_counts.items():
        for quantity, next_state in actions(state):
            if quantity or not mandatory:
                next_counts[next_state, total + quantity] += count
    return next_counts


def verify_continuation():
    states = set(product(range(1, 5), range(2)))
    # An 8-edge service path on 8 states repeats a vertex, hence yields a cycle.
    kernel = set()
    for start in states:
        endpoints = {start}
        for _ in states:
            endpoints = {target for state in endpoints for q, target in actions(state) if q}
        if endpoints:
            kernel.add(start)
    assert kernel == {(4, 0), (3, 1), (4, 1)}

    initial = (4, 0)
    histories = Counter({(initial, 0): 1})
    mandatory = histories
    observed_states = {initial}
    table_counts = [3, 12, 52, 224, 972, 4248]
    for horizon in range(1, 17):
        histories = step(histories)
        mandatory = step(mandatory, mandatory=True)
        observed_states.update(state for state, _ in histories)

        unrestricted = max(total for _, total in histories)
        terminal = max(total for state, total in histories if state in kernel)
        assert unrestricted == 2 * horizon - 1
        assert terminal == max(horizon, 2 * horizon - 2)
        assert sum(mandatory.values()) == 2
        assert sum(count for (state, _), count in mandatory.items() if state in kernel) == 1
        assert {total for _, total in mandatory} == {horizon}
        if horizon <= len(table_counts):
            count = sum(count for (state, _), count in histories.items() if state in kernel)
            assert count == table_counts[horizon - 1]
    assert observed_states == set(product((1, 2, 4), range(2)))

    unrestricted_pairs = {
        (q0, q1)
        for q0, state in actions(initial)
        for q1, _ in actions(state)
    }
    pairs = {
        (q0, q1)
        for q0, state in actions(initial)
        for q1, terminal_state in actions(state)
        if terminal_state in kernel
    }
    assert pairs == {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)}
    for numerator in range(13):
        discount = Fraction(numerator, 12)
        assert max(x + discount * y for x, y in pairs) == 1 + discount
        assert max(x + discount * y for x, y in unrestricted_pairs) == max(
            1 + discount, 3 * discount
        )
    print("G.1–G.4: 8 states, H=1..16, 6 table counts, 13 rational discounts")


def verify_foundation_fixtures():
    # A common predetermined count is essential if records include their length.
    short, long = ((0, 0),), ((0, 0), (0, 0))
    assert short != long and all(u == 0 for u, _ in short + long)
    classifier = {short: "M0", long: "M1"}
    assert Fraction(sum(classifier[r] == m for m, r in [("M0", short), ("M1", long)]), 2) == 1

    for budget in range(13):
        feasible = [
            (x, y, z)
            for x, y, z in product(range(budget + 1), repeat=3)
            if z <= y <= x and x + 2 * y + z <= budget
        ]
        assert max(z for _, _, z in feasible) == budget // 4
        assert sorted(triple for triple in feasible if triple[0] == budget) == [(budget, 0, 0)]

    alpha, beta, cost, pay, kappa = Fraction(1, 10), Fraction(2, 5), 4, 5, Fraction(1, 50)
    delta = 1 - alpha - beta
    assert (cost / delta - pay, ((1 - alpha) * pay - cost) / (alpha + kappa)) == (3, Fraction(25, 6))
    for bond, pair in [
        (3, (Fraction(7, 50), Fraction(7, 50))),
        (Fraction(7, 2), (Fraction(2, 25), -Fraction(17, 100))),
    ]:
        assert (
            (1 - alpha) * pay - cost - (alpha + kappa) * bond,
            beta * pay - (1 - beta + kappa) * bond,
        ) == pair
    assert (1 - alpha) * (7 - pay) - Fraction(1, 2) == Fraction(13, 10)

    rate = Fraction(9, 10) * Fraction(4, 5)
    assert -30 + 100 * sum(rate**t for t in range(1, 5)) == Fraction(2469354, 15625)
    print("7.1, 20.1 and A.6: exact budgets and printed fractions agree")
    print("A.1: positive control for information leaked by mechanism-dependent record lengths")


if __name__ == "__main__":
    verify_continuation()
    verify_foundation_fixtures()
