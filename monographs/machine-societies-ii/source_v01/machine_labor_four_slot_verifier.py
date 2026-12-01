#!/usr/bin/env python3
"""Exact finite enumeration for Komorebi Machine Societies II v0.1.

Assumptions are explicitly idealized and not descriptions of actual deployments.
State (capacity c, knowledge flag k, accumulated accepted output total).
Actions m maintenance, d research, q accepted services. Research affects next epoch.
"""
from functools import lru_cache


def admissible(c: int, k: int, require_service: bool = False):
    assert 1 <= c <= 4 and k in (0, 1)
    for m in (0, 1):
        for d in ((0,) if k else (0, 1)):
            for q in range(c + 1):
                cost = m + 2 * d + int(q > 0) + (2 - k) * q
                if cost <= c and (not require_service or q >= 1):
                    yield m, d, q


def update(c, k, total, m, d, q):
    next_c = 4 if m else max(1, c - 2)
    next_k = max(k, d)
    return next_c, next_k, total + q


def enumerate_histories(H: int, require_service: bool = False):
    assert isinstance(H, int) and H >= 0
    states = [(4, 0, 0)]
    for _ in range(H):
        states = [update(c, k, total, *a)
                  for c, k, total in states
                  for a in admissible(c, k, require_service)]
    return len(states), max((s[2] for s in states), default=None)


def max_discounted_two_epochs(delta: float):
    best, best_path = -float('inf'), None
    for a0 in admissible(4, 0):
        c1, k1, y0 = update(4, 0, 0, *a0)
        for a1 in admissible(c1, k1):
            value = y0 + delta * a1[2]
            if value > best:
                best, best_path = value, (a0, a1)
    return best, best_path


def self_test():
    expected_free = [(6, 1), (28, 3), (120, 5), (524, 7),
                     (2304, 9), (10148, 11)]
    expected_contract = [(2, 1), (2, 2), (2, 3),
                         (2, 4), (2, 5), (2, 6)]
    for H in range(1, 7):
        got_free = enumerate_histories(H)
        got_contract = enumerate_histories(H, require_service=True)
        assert got_free == expected_free[H - 1], (H, got_free)
        assert got_contract == expected_contract[H - 1], (H, got_contract)
        print(f'H={H}: free histories={got_free[0]}, best={got_free[1]}; '
              f'contract histories={got_contract[0]}, best={got_contract[1]}')
    for delta in (0, 0.25, 0.5, 0.51, 0.75, 1.0):
        best, hist = max_discounted_two_epochs(delta)
        expect = max(1 + delta, 3 * delta)
        assert abs(best - expect) < 1e-12, (delta, best, expect, hist)
    print('All exact assertions passed.')

if __name__ == '__main__':
    self_test()
