#!/usr/bin/env python3
"""Finite regression tests for the remainder law, using actual interval covers.

The universal result is proved separately in Lean. This test enumerates
subsets of intervals, independently of the minimum-cost recurrence.
Python 3.10 or later. No network access or third-party modules.
"""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from compression import placement, direct, require


def interval_system(q, w):
    """Return the reduced capacities, the edge counts and every irredundant cover."""
    k = len(w)
    full = (1 << (k+1)) - 1
    span = [0] + list(range(k)) + [max(k-1, 0)]
    intervals = []
    for i, period in enumerate(q):
        times = [0] + [j+1 for j,x in enumerate(w) if x == i] + [k+1]
        for l,r in zip(times, times[1:]):
            internal = span[r] - span[l]
            edges = r - l - internal
            if period < internal:
                return None
            mask = (1 << r) - (1 << l)
            intervals.append((mask, period-internal, i, edges))
    covers = []
    for size in range(1, k+2):
        for items in combinations(intervals, size):
            covered = repeated = 0
            for bits,_,_,_ in items:
                repeated |= covered & bits
                covered |= bits
            if covered != full or not all(bits & ~repeated for bits,_,_,_ in items):
                continue
            require(sum(edges for *_,edges in items) == k+1-span[-1])
            slope = span[-1] + sum(c for _,c,_,_ in items)
            covers.append((slope, tuple(i for _,_,i,_ in items)))
    require(bool(covers))
    needed = tuple((i,edges) for _,cost,i,edges in intervals if cost == 0 and edges)
    return needed, covers


def orders(q,h):
    for k in range(h+2):
        for w in product(range(len(q)), repeat=k):
            system = interval_system(q, w)
            if system is not None:
                yield w, *system


def compare(q,h,checks):
    systems = list(orders(q,h))
    checks['failing quotient lists'] += 1
    for digits in product(range(3), repeat=len(q)):
        rho = max(digits)
        cut = (h+2)*rho
        first = max(2,rho+1)
        line_sets = []
        intercepts = []
        for w,needed,covers in systems:
            if any(digits[i] < d for i,d in needed):
                continue
            lines = {(s, sum(digits[i] for i in labels)) for s,labels in covers}
            slope, constant = min(lines)
            require(slope <= h and all(0 <= t <= cut for _,t in lines))
            if slope == h:
                intercepts.append(constant)
            line_sets.append((w,lines))
        require(bool(intercepts))
        e = max(intercepts)
        checks['remainder vectors'] += 1
        older = None
        for a in range(first,max(first,cut)+3):
            p = tuple(a*x+r for x,r in zip(q,digits))
            best = 0
            for w,lines in line_sets:
                val = min(a*s+t for s,t in lines)
                result = placement(a,p,w)
                require(result is not None and result[0]+1 == val, q,digits,w,a)
                best = max(best,val)
                checks['word comparisons'] += 1
            require(a*h <= best <= a*h+cut)
            require(older is None or (a-1)*best <= a*older)
            require(a < cut or best == a*h+e)
            older = best
            checks['scales'] += 1
            if a <= 3 and best <= 13:
                periods = (a,)*(a-1) + p
                require(direct(periods,best-1) and not direct(periods,best))
                checks['full age tests'] += 1


if __name__ == '__main__':
    stats = Counter()
    for length in [2,3]:
        for q in combinations_with_replacement(range(1,6), length):
            h = next((d for d in range(1,6) if not direct(q,d)), None)
            if h is not None:
                compare(q,h,stats)
    print('Remainder law',dict(stats))

