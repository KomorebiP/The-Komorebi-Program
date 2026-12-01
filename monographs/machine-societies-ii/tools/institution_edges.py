"""Exact negative controls for the institutional proposition audit."""

from fractions import Fraction
from itertools import permutations, product
import json
from math import prod


def terminal_observation():
    # A fair hidden bit is drawn at date zero. At date one the only
    # available action is choosing a guessed bit. Service is zero and
    # terminal value is one exactly when the guess matches the draw.
    bits = (0, 1)
    policies_observing_bit = list(product(bits, repeat=2))
    policies_observing_no_bit = [(a, a) for a in bits]

    def evaluate(policy):
        return sum(Fraction(policy[bit] == bit, 2) for bit in bits)

    observed = max(map(evaluate, policies_observing_bit))
    hidden = max(map(evaluate, policies_observing_no_bit))
    assert (observed, hidden) == (1, Fraction(1, 2))
    return {"observed_optimum": str(observed), "hidden_optimum": str(hidden)}


def policy_tree_counts(distinguish_unobserved_events):
    # Stay preserves x; search emits success to x+1 modulo 3 and failure
    # to zero. Only the resulting state is observed. Count syntactic
    # continuations for all listed branches, including zero-weight ones.
    counts = [(1, 1, 1)]
    for _ in range(3):
        previous = counts[-1]
        levels = []
        for state in range(3):
            successors = ((state + 1) % 3, 0)
            if not distinguish_unobserved_events:
                successors = set(successors)
            levels.append(previous[state] + prod(previous[y] for y in successors))
        counts.append(tuple(levels))
    return counts


def joint_audits():
    # A rational specialization of the interval construction. Integrate
    # exactly over the breakpoints where any selected project changes.
    cases = 0
    for n in range(1, 5):
        for m in range(n + 1):
            for eta in product((Fraction(k, 4) for k in range(5)), repeat=n):
                if sum(eta) > m:
                    continue
                ends = [Fraction(0)]
                for marginal in eta:
                    ends.append(ends[-1] + marginal)
                knots = sorted({Fraction(0), Fraction(1)} | {b % 1 for b in ends})
                recovered = [Fraction(0) for _ in eta]
                for left, right in zip(knots, knots[1:]):
                    midpoint = (left + right) / 2
                    audited = {
                        i
                        for i, (a, b) in enumerate(zip(ends, ends[1:]))
                        if any(a <= midpoint + j < b for j in range(m))
                    }
                    assert len(audited) <= m
                    for i in audited:
                        recovered[i] += right - left
                assert tuple(recovered) == eta
                cases += 1
    return cases


def marginal_shares(players, value):
    orders = tuple(permutations(players))
    totals = dict.fromkeys(players, Fraction(0))
    for order in orders:
        coalition = set()
        for player in order:
            with_player = coalition | {player}
            totals[player] += value(with_player) - value(coalition)
            coalition = with_player
    return {player: total / len(orders) for player, total in totals.items()}


def scope_checks():
    initial = (0, 0, 1)
    transfer = (1, 0, -1)
    assert sum(transfer) == 0
    assert all(e + t >= 0 for e, t in zip(initial, transfer))
    assert transfer[:2] == (1, 0)  # Signatory participation floors.
    assert max(1, -initial[0]) > min(0, initial[1])  # Two-coordinate model.

    def clip(a):
        lower, upper = max(a, 0), min(5, 1)
        return min(upper, max(lower, Fraction(a + 5, 2)))

    assert clip(0) == clip(1) == 1

    def null_name_game(coalition):
        return int("B" in coalition)

    old = marginal_shares(("A", "B"), null_name_game)
    new = marginal_shares(("A1", "A2", "B"), null_name_game)
    assert old["A"] == new["A1"] + new["A2"] == 0
    assert sum(old.values()) == sum(new.values()) == 1
    return {
        "bilateral_settlement_lower": 1,
        "bilateral_settlement_upper": 0,
        "feasible_multilateral_transfer": transfer,
        "outside_option_increase_with_no_transfer_change": [1, 1],
        "null_class_before_and_after_duplication": ["0", "0"],
    }


def main():
    observed_counts = policy_tree_counts(distinguish_unobserved_events=False)
    event_counts = policy_tree_counts(distinguish_unobserved_events=True)
    # Three transition parameters, three discounts, three terminal vectors,
    # two perturbation sizes, and eight perturbation sign patterns.
    repetitions = 3 * 3 * 3 * 2 * 8
    observed_total = repetitions * sum(map(sum, observed_counts))
    event_total = repetitions * sum(map(sum, event_counts))
    assert (observed_total, event_total) == (46224, 66096)
    result = {
        "terminal_observation": terminal_observation(),
        "terminal_tree_counts_by_horizon_and_start": {
            "state_history": observed_counts,
            "unobservable_event_history": event_counts,
            "state_history_total": observed_total,
            "unobservable_event_history_total": event_total,
        },
        "quarter_grid_joint_audit_cases": joint_audits(),
        "scope_checks": scope_checks(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
