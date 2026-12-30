#!/usr/bin/env python3
"""Validate the short-window part of the fixed-horizon packing proof.

Run python3 check.py with Python 3.10 or later. All comparisons are exact.
This verifier does not use the programs that found the schedules or partitions.
"""
from collections import Counter
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def require(statement, *detail):
    if not statement:
        raise ValueError(detail or "invalid certificate")


def row(n):
    """Exact finite exceptions, sorted by period. Each tuple must fail."""
    cases = {
        1: (Q(2), [(1, 1)]),
        2: (Q(3, 2), [(1, 2), (2, 2, 2)]),
        3: (Q(4, 3), [(1, 3), (2, 2, 3), (3, 3, 3, 3)]),
        4: (Q(7, 6), [(2, 3, 3)]),
        5: (Q(7, 6), [(2, 3, 3), (3, 3, 4, 4)]),
        6: (Q(31, 30), [(2, 3, 5)]),
        9: (Q(41, 42), [(2, 3, 7), (3, 4, 4, 7)])
    }
    if n in cases:
        return cases[n]
    require(n >= 7)
    return Q(5, 6) + Q(1, n - 2), [(2, 3, n - 2)]


def infeasible(p, n):
    """All legal age vectors after each possible prefix, including idle moves."""
    states = {(0,) * len(p)}
    for _ in range(n):
        new = set()
        for a in states:
            for task in range(-1, len(p)):
                b = tuple(0 if task == i else x + 1 for i, x in enumerate(a))
                if all(x < d for x, d in zip(b, p)):
                    new.add(b)
        states = new
    return not states


def check_windows():
    data = json.loads((HERE / 'windows.json').read_text(encoding='ascii'))
    require(set(data) == {str(i) for i in range(1, 25)})
    counts = Counter()
    for n in range(1, 25):
        target, exceptions = row(n)
        kmax = int(n * target)
        trees = data[str(n)]
        require(len(trees) == kmax)
        found = []
        for p in exceptions:
            require(sum(Q(1, x) for x in p) == target and infeasible(p, n), n, p)
        counts['tuples'] += comb(n + kmax, n)  # includes the empty tuple
        for k, tree in enumerate(trees, 1):
            counts['trees'] += 1

            def inspect(t, lo, hi):
                if t is None:
                    require(sum(Q(1, x) for x in hi) > target, 'mass', n, hi)
                    counts['mass'] += 1
                elif t == '-':
                    require(lo == hi and lo in exceptions, 'exception', n, lo, hi)
                    found.append(lo)
                    counts['exceptions'] += 1
                elif type(t) is str:
                    require(len(t) == n and all(c == '.' or 0 <= ord(c)-65 < k for c in t))
                    for i, d in enumerate(lo):
                        # Every block of length d must contain the prescribed letter.
                        require(all(chr(i + 65) in t[j:j+d] for j in range(n + 1 - d)),
                                'word', n, lo, t)
                    counts['words'] += 1
                else:
                    require(type(t) is list and len(t) == 4)
                    i, m, left, right = t
                    require(type(i) is int and type(m) is int and 0 <= i < k and lo[i] <= m < hi[i])
                    # Sortedness propagates an upper bound to the left and a lower bound to the right.
                    top = tuple(min(m, x) if j <= i else x for j, x in enumerate(hi))
                    bottom = tuple(max(m+1, x) if j >= i else x for j, x in enumerate(lo))
                    counts['cuts'] += 1
                    inspect(left, lo, top)
                    inspect(right, bottom, hi)

            inspect(tree, (1,) * k, (n,) * k)
        require(sorted(found) == sorted(exceptions), n, found)
    require(counts['cuts'] + counts['trees'] ==
            counts['words'] + counts['mass'] + counts['exceptions'])
    print('Finite windows 1 through 24', dict(counts))


if __name__ == '__main__':
    check_windows()
    print('All window checks passed.')
