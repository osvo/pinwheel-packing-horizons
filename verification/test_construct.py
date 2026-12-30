#!/usr/bin/env python3
"""Check the construction, including all arity choices and the final lookup."""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random
from construct import H, E, ROOTS, den, solve, tables, require


def main():
    small,rational,finite = tables()
    require(max(len(w) for words in small.values() for _,w in words) == 428)
    require(all(48*E*v < u for words in rational.values() for _,data in words
                for u,v,opened,initial in data))
    require([max(len(w) for w,d in rational[k]) for k in (8,9)] == [468,1008])
    rng = Random(9126)
    paths,stats = set(),Counter()

    def exercise(a, expected=None):
        a = list(a)
        rng.shuffle(a)
        out = solve(a,True,paths)
        bare = solve(a)
        require(bare['status'] == out['status'])
        stats[out['status']] += 1
        if out['status']=='finite':
            require(bare['lifetime']==out['lifetime']==len(out['word']))
            require(out['first_failure']==out['lifetime']+1)
            require(expected is None or expected==out['lifetime'])
        else:
            require(expected is None and out['period']<=4445280*max(1,len(a)))

    for a,w in finite.items():
        exercise(a,len(w))
    for r in ROOTS:
        exercise(r)
        for p in range(r[-1],140):
            exercise(r+(p,))
    for b,r in enumerate(ROOTS[:2],1):
        for p in [252,319,813,1002]:
            for q in range(p,p+6):
                exercise(r+(p,q),max(p+b-1,min(p+2*b-1,q-1)))
            for q in range(p,p+5):
                if den(r+(p,q)) <= H:
                    for z in range(q,q+6):
                        exercise(r+(p,q,z))
    for k in range(6):
        for a in combinations_with_replacement(range(2,13), k):
            if den(a[:-1])<=H:
                exercise(a)
    for a in [(3,4,10,12,15)+(504,)*3, (3,4,10,12,15)+(1008,)*5,
              (3,4,10,12,15)+(2016,)*9, tuple(6*3**j for j in range(33)),
              (4,)*3+(10**10,)*27]:
        exercise(a)
    for prefix in [(2,),(3,3),(3,4),(3,), (4,), (5,)]:
        for k in [9,10,14,25,60]:
            for j in range(4):
                a = prefix+tuple(rng.randrange(12*k,90*k) for _ in range(k-len(prefix)))
                exercise(a)

    # Geometric tails, motivated by Section 7 of dIHlHIb, with integer
    # periods fitted to the present potential. They exercise every fold rule.
    end = (10**9,)*3
    tail = tuple(1740*2**j for j in range(7))+end
    for a in [(6,)*5+(443,1726)+tail[:-4]+end,
              (23,)*19+(129,853,870)+tail, (23,)*19+(130,821,860)+tail,
              (22,)*18+(69,842,870,870)+tail, (21,)*17+(46,691,869,869,870)+tail]:
        exercise(a)
    require(paths == {'ordinary','last','low','clear2','clear3',
                      'continue2','continue3','fallback'},paths)
    for a in [[1,1],[2,2,2],[0],[3,-2]]:
        try:
            solve(a)
        except ValueError:
            pass
        else:
            raise ValueError('Expected an input error')
    print('Construction checks',dict(stats),'branches',sorted(paths))


if __name__=='__main__':
    main()

