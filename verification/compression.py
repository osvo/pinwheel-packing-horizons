#!/usr/bin/env python3
"""Exact boundary compression, with an independent small-instance cross-check.

Run python3 compression.py. Time can grow exponentially with the horizon.
Only standard-library routines are used. Labels are zero-based internally.
"""
from itertools import product, combinations_with_replacement
from functools import cache
from math import inf


def require(condition, *detail):
    if not condition:
        raise ValueError(detail or "failed check")


def placement(a, tail, w):
    """Return the greatest horizon and the advancing offsets, or None if inadmissible."""
    k = len(w)
    end = 1 if k == 0 else 2 + a * (k - 1)
    baseline = [0] + [1 + a * j for j in range(k)] + [end]
    intervals = []
    for i, p in enumerate(tail):
        hits = [0] + [j + 1 for j, label in enumerate(w) if label == i] + [k + 1]
        for l, r in zip(hits, hits[1:]):
            slack = p - (baseline[r] - baseline[l])
            if slack < 0:
                return None
            intervals.append((l, r, slack))
    if not intervals:
        return inf, []
    delta = [0]
    for j in range(1, k + 2):
        delta.append(min(delta[l] + s for l, r, s in intervals if l < j <= r))
    times = [x + y for x, y in zip(baseline, delta)]
    return times[-1] - 1, times[1:-1]


def direct(periods, n):
    """Independent dynamic program with no use of compression or density."""
    @cache
    def step(t, ages):
        if t == n:
            return True
        # For a nonempty list, an idle slot can always be filled.
        for i in range(len(periods)):
            after = tuple(0 if j == i else x + 1 for j, x in enumerate(ages))
            if all(x < p for p, x in zip(periods, after)) and step(t+1, after):
                return True
        return False

    if any(p == 0 for p in periods):
        return False
    return not periods or step(0, (0,) * len(periods))


def compressed(a, tail, n):
    """Can a-1 tasks of period a together with the given tail pack n days?"""
    require(a >= 2 and n >= 0 and all(p >= 1 for p in tail))
    if n < a:
        return direct(tail, n)
    q = tuple(p // a for p in tail)
    if direct(q, n // a):
        return True
    h = next(j for j in range(n // a + 1) if not direct(q, j))
    for k in range(min(h + 1, 1 + (n - 1) // a) + 1):
        for w in product(range(len(tail)), repeat=k):
            answer = placement(a, tail, w)
            if answer is not None and answer[0] >= n:
                return True
    return False


def cross_check():
    count = 0
    for a in range(2, 5):
        for size in range(4):
            for tail in combinations_with_replacement(range(1, 9), size):
                for n in range(11):
                    answer = compressed(a, tail, n)
                    require(answer == direct((a,) * (a - 1) + tail, n), a, tail, n)
                    count += 1
    print('Compression comparisons', count)
    for tail in [(4, 4), (5, 5)]:
        last = max(n for n in range(10) if compressed(3, tail, n))
        print('a = 3, tail', tail, 'lifetime', last)


if __name__ == '__main__':
    cross_check()

