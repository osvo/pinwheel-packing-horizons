#!/usr/bin/env python3
"""Independent integer, rational, obstruction and lifetime checks.

No search program, packed Lean data, certificate compiler or optional
library is imported. Use with Python 3.10+. All numerical tests are exact.
"""
from collections import Counter
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
H = Q(211, 252)
ROOTS = [(2, 3), (3, 4, 4), (3, 4, 7, 9)]
ENDS = [(3, 4, 5, 7), (3, 4, 7, 10, 15), (3, 5, 6, 8, 11), (3, 5, 7, 7, 8),
        (3, 7, 8, 8, 9, 10), (4, 5, 5, 6, 9), (4, 5, 7, 8, 9, 11),
        (5, 5, 6, 7, 8, 9), (5, 6, 6, 7, 7, 7)]
REGIONS = {
    8: [((2,), Q(1,4)), ((3,3), Q(1,3)), ((3,4), Q(21,100)), ((3,), Q(21,100))],
    9: [((), Q(1,4))],
}


def require(condition, *info):
    if not condition:
        raise ValueError(info or 'failed check')


def read(name):
    return json.loads((BASE/name).read_text(encoding='ascii'))


def den(a):
    return sum(Q(1, p) for p in a)


def positions(word, i):
    occurrences = [j for j,c in enumerate(word) if ord(c) == 65+i]
    require(occurrences)
    return occurrences


def check_integer():
    data = read('integers.json')
    require([tuple(x) for x in data['ends']] == ENDS)
    require([row['k'] for row in data['rows']] == list(range(2,9)))
    totals = Counter()
    for row in data['rows']:
        k = row['k']
        profile = []
        for gaps, word in row['words']:
            require(len(gaps) == k and word and all(c == '.' or 0 <= ord(c)-65 < k for c in word))
            actual = []
            for i in range(k):
                q = positions(word, i)
                actual.append(max(y-x for x,y in zip(q, q[1:]+[q[0]+len(word)])))
            require(actual == gaps, k, actual, gaps)
            profile.append(actual)
            totals['periodic_words'] += 1
            totals['slots'] += len(word)
        used = set()

        def visit(t, lo, hi):
            if type(t) is list:
                i, m, left, right = t
                require(type(i) is int and type(m) is int and 0 <= i < k and lo[i] <= m)
                require(hi[i] is None or m < hi[i])
                upper = [min(x,m) if x is not None else m for x in hi[:i+1]] + hi[i+1:]
                lower = lo[:i] + [max(x,m+1) for x in lo[i:]]
                totals['cuts'] += 1
                visit(left, lo, upper)
                visit(right, lower, hi)
                return
            require(type(t) is int)
            if t >= 0:
                require(t < len(profile) and all(x <= y for x,y in zip(profile[t], lo)))
                used.add(t)
                totals['word_leaves'] += 1
            elif t == -1:
                # A missing upper bound contributes zero to the infimum.
                require(den(v for v in hi[:-1] if v is not None) > H)
                totals['mass'] += 1
            elif t >= -4:
                root = ROOTS[-2-t]
                j = len(root)
                require(k > j and tuple(lo[:j]) == tuple(hi[:j]) == root)
                totals['rigid'] += 1
            else:
                end = ENDS[-5-t]
                require(k == len(end) and tuple(lo[:-1]) == tuple(hi[:-1]) == end[:-1])
                require(hi[-1] is not None and hi[-1] <= end[-1])
                totals['extra'] += 1

        visit(row['tree'], [2]*k, [None]*k)
        require(used == set(range(len(profile))))
    print('Integer reduction', dict(totals), flush=True)


def verify_cycle(word, data, k, stats):
    """Check all pairs of cyclic visits, independently of clipped balances.

    If an interval contains h visits, its length cannot exceed the distance
    between the flanking visits minus one. Each additional full turn adds
    nonpositive deficit, so at most one turn between flanking visits suffices.
    """
    require(len(data) == k and word and all(0 <= ord(c)-65 < k for c in word))
    cof = []
    for i,(u,v,opened,initial) in enumerate(data):
        require(all(type(x) is int for x in [u,v,opened,initial]))
        require(0 < u <= v < 4096 and opened in (0,1) and 0 <= initial < 4096)
        loc = positions(word, i)
        count = len(loc)
        require(u*len(word) <= v*count, 'mean', i)
        twice = loc+[t+len(word) for t in loc]
        for j,x in enumerate(loc):
            for d in range(1,count+1):
                distance = twice[j+d]-x
                # At an open endpoint equality in this test is allowed.
                if u*(distance-1) >= v*d + opened:
                    raise ValueError(('interval', i, x, distance, d))
        stats['pairs'] += count*count
        # A pair represents a lower bound on a violating demand, where
        # True means the actual demand must be strictly greater.
        cof.append((Q(u,v), not opened))
    return tuple(cof[:-2]+[min(cof[-2:])])


def check_region(data):
    k, unit = data['k'], data['U']
    require(k in REGIONS and type(unit) is int and unit > 0)
    m = k-1
    stats = Counter()
    caps = []
    for word, data_i in data['calendars']:
        caps.append(verify_cycle(word, data_i, k, stats))
        stats['words'] += 1
        stats['slots'] += len(word)
    seen = set()
    require(len(data['regions']) == len(REGIONS[k]))
    for region, expected in zip(data['regions'], REGIONS[k]):
        prefix, cap, bands = region
        fixed = [Q(u,unit) for u in prefix]
        require(fixed == [Q(1,p) for p in expected[0]] and Q(cap,unit) == expected[1])
        last = Q(0)
        for start, stop, tree in bands:
            L, R = Q(start,unit), Q(stop,unit)
            require(last == L < R)
            last = R
            stats['bands'] += 1
            upper = fixed + [expected[1]]*(m-len(fixed))
            upper[-1] = min(upper[-1], R)
            lower = [(x,False) for x in fixed]+[(L,True)]*(m-len(fixed))

            def visit(node, lo):
                w, children = node
                require(type(w) is int and 0 <= w < len(caps))
                links = dict(children)
                require(len(links) == len(children) and all(type(j) is int and 0 <= j < m for j in links))
                seen.add(w)
                stats['nodes'] += 1
                edges = caps[w]
                for i,edge in enumerate(edges):
                    if i and edges[i-1] == edge:
                        continue
                    q, strict = edge
                    if (q,strict) > (2*R,False):
                        # Largest reciprocal denominator satisfying rejection.
                        p = (q.denominator - int(strict)) // q.numerator
                        if not p:
                            continue
                        q, strict = Q(1,p), False
                        stats['rounded'] += 1
                    if (q,strict) > (upper[i],False):
                        continue
                    child = [max(x,(q,strict)) for x in lo[:i+1]]+lo[i+1:]
                    value = sum(x for x,_ in child)
                    if value > H or (value == H and any(op for _,op in child)):
                        continue
                    require(i in links, 'missing branch', k, expected, L, R, child)
                    visit(links[i], child)
                    del links[i]
                require(not links, 'redundant links', k, list(links))

            visit(tree, lower)
        require(last*m >= H, 'last band', k, last)
    require(seen == set(range(len(caps))))
    print(f'Rational dimension {k}', dict(stats), flush=True)


def check_rational():
    content = read('cover.json')
    require([d['k'] for d in content] == [8,9])
    for data in content:
        check_region(data)


def masks(periods):
    """Encode a state as a position in a mixed-radix bit vector.

    Dimension i has stride s_i = product of the preceding periods.
    A surviving transition increments all coordinates except the chosen
    coordinate, which is reset to zero. -1 designates an idle day.
    """
    size = prod(periods)
    full = (1 << size)-1
    strides, zeros, last = [], [], []
    s = 1
    for p in periods:
        mask = (full // ((1 << (s*p))-1))*((1 << s)-1)
        strides.append(s)
        zeros.append(mask)
        last.append(mask << (s*(p-1)))
        s *= p
    delta = sum(strides)
    allowed = {}
    for i in range(-1, len(periods)):
        mask = full
        for j, block in enumerate(last):
            if i != j:
                mask &= ~block
        allowed[i] = mask

    def step(states, idle=False):
        out = (states & allowed[-1]) << delta
        if not idle:
            for i,s in enumerate(strides):
                sub = states & allowed[i]
                base = 0
                for j in range(periods[i]):
                    base |= sub >> (j*s)
                out |= (base & zeros[i]) << (delta-s)
        return out

    return step


def valid_word(periods, word):
    for i,p in enumerate(periods):
        require(all(chr(65+i) in word[j:j+p] for j in range(len(word)+1-p)),
                'witness', periods, i, word)


def check_finite():
    """Recompute the full reachable set with idle transitions, without dominance."""
    rows = [(tuple(a),w) for a,w in read('finite_words.json')]
    actual = {a:len(w) for a,w in rows}
    require(len(actual) == len(rows))
    listed = {a[:-1]+(p,) for a in ENDS for p in range(a[-2],a[-1]+1)}
    require(len(listed) == 27)
    short = {r+(p,) for r,m in zip(ROOTS,[6,8,16]) for p in range(r[-1],m)}
    require(set(actual) == listed | short and len(short) == 14)
    require(all(den(a[:-1]) <= H for a in listed))
    require(min((den(a),a) for a in listed) == (Q(25,28), (3,4,7,10,15)))
    require(sum(den(a) == Q(25,28) for a in listed) == 1)
    stats = Counter()
    for a,w in rows:
        valid_word(a,w)
        step = masks(a)
        states = 1
        for j in range(len(w)+1):
            require(states, 'early extinction', a, j)
            stats['state_day_pairs'] += states.bit_count()
            states = step(states)
        require(states == 0, 'late extinction', a)
        stats['teams'] += 1
        stats['lower_slots'] += len(w)
    print('Unpruned finite-state tests',dict(stats),flush=True)
    for a in ENDS:
        print('Row', a[:-1], a[-2], 'through', a[-1],
              [actual[a[:-1]+(p,)] for p in range(a[-2],a[-1]+1)])


PUMPS = [
    ((2, 3), 1, 7, [
        'XABABA(BA)X',
        'XABAABA(BA)X']),
    ((3, 4, 4), 2, 11, [
        'BXACBABCA(BCA)XB',
        'BXACBAACBA(CBA)XC',
        'BXACBACABCA(BCA)XB']),
    ((3, 4, 7, 9), 5, 25, [
        'ADABXACBABDACBADABCA(BDABCA)XBAAD',
        'ADABXACBAADBACABDABCA(BDABCA)XBAAD',
        'ADABXACBAADBACABADABCA(BDABCA)XBAAD',
        'ADABXACBAADBACABABDACBA(BDACBA)XBACD',
        'ADABXACBAADBACABCADBABCA(DBABCA)XBADA',
        'ADABXACBADABCABDACBADABCA(BDABCA)XBAAD']),
]


def check_rims():
    tested = 0
    for a,b,n0,patterns in PUMPS:
        step = masks(a)
        states = 1
        for t in range(2*b+1):
            states = step(states, idle=(t == b))
        require(not states, 'central idle', a)
        for j,pattern in enumerate(patterns):
            u, rest = pattern.split('(')
            w, v = rest.split(')')
            require(len(w) == len(patterns) and len(u)+len(v) == n0+j)
            require(len(v) == b and u[b-1] == 'X' and v[0] == 'X')
            # Compute the actual ages after the prefix and after one turn.
            def ages(word):
                return [word[::-1].index(chr(i+65)) for i in range(len(a))]
            require(all(x <= y for x,y in zip(ages(u+w),ages(u))))
            valid_word(a,u+w)
            valid_word(a,u+v)
            for t in (0,1,2,3,4,12,60):
                word = u+w*t+v
                valid_word(a,word)
                require(word[b-1] == word[-b] == 'X')
                tested += 1
    print('Central obstructions',len(PUMPS),'loop patterns',sum(len(x[-1]) for x in PUMPS),
          'sampled words', tested)


if __name__ == '__main__':
    check_integer()
    check_rational()
    check_finite()
    check_rims()
    print('All classification checks passed.')

