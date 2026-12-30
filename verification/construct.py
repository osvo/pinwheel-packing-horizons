#!/usr/bin/env python3
"""Construct schedules and compute exact lifetimes on the classified domain.

This is a reference implementation, with exact fractions and a sorted list
at each fold. Input order determines labels 1,...,k. Zero denotes idle.
The small-rate fold choices follow dIHlHIb, Sections 3–5 (see PROVENANCE).
The lookup uses the new integer-origin restriction and the minimum cutoff.
"""
import argparse
import json
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
from check_classification import H, PUMPS, ROOTS, den, read, require

E = Q(1,6960)
SMALL = 48*E


@lru_cache(None)
def tables():
    small = {d['k']:d['words'] for d in read('integers.json')['rows']}
    rational = {d['k']:d['calendars'] for d in read('cover.json')}
    finite = {tuple(a):w for a,w in read('finite_words.json')}
    return small, rational, finite


def initialize(periods):
    a = tuple(periods)
    if not all(type(p) is int and p > 0 for p in a):
        raise ValueError('All periods must be positive integers')
    order = sorted(range(len(a)), key=a.__getitem__)
    a = tuple(a[i] for i in order)
    if den(a[:-1]) > H:
        raise ValueError('Outside the theorem domain. Potential must be at most 211/252.')
    return a, [i+1 for i in order]


def finite_result(a, need_word):
    """Return None for a perpetual list or (lifetime, optional word) for a failure."""
    finite = tables()[2]
    if a in finite:
        word = finite[a]
        return len(word), word if need_word else None
    for core,b,start,patterns in PUMPS:
        if len(a) <= len(core) or a[:len(core)] != core:
            continue
        tail = a[len(core):]
        p = tail[0]
        n = p+2*b-1
        if len(tail) > 1:
            require(b <= 2 and p >= 252)
            single = min(n, tail[1]-1)
            pair = p+b-1
            if len(tail) > 2:
                pair = min(pair,tail[2]-1)
            n = max(single,pair)
        if not need_word:
            return n,None
        require(n >= start)
        count, index = divmod(n-start, len(patterns))
        u, other = patterns[index].split('(')
        w, v = other.split(')')
        raw = u+w*count+v
        first = chr(65+len(core))
        last = chr(66+len(core)) if len(tail) > 1 and n <= p+b-1 else first
        word = raw.replace('X',first,1).replace('X',last,1)
        require(len(word)==n and 'X' not in word)
        return n,word
    return None


def arity(rates, K, record):
    """Choose the arity, with rates in nondecreasing order."""
    r = len(rates)
    excess = sum(rates[1:])-H
    def step(label,value):
        if record is not None:
            record.add(label)
        return value
    if excess <= 0:
        return step('ordinary',2)
    require(excess <= E)
    z,y,x,w,v = rates[:5]
    if r == K+1:
        require(y <= 16*E)
        return step('last',2)
    if y < 6*E:
        return step('low',2)
    require(y <= 16*E and 2*y-x+4*excess <= 16*E)
    a,b = x-y,w-x
    if a >= excess:
        return step('clear2',2)
    if b >= a+excess:
        return step('clear3',3)
    c = min(v,2*y)-w
    return step('continue2',2) if c >= b-2*a else step('continue3',3)


def lookup(k, rates):
    """Choose a calendar that admits the actual rates, without changing the input."""
    for word, data in tables()[1][k]:
        if all(x*v < u or (not opened and x*v == u)
               for x,(u,v,opened,_) in zip(rates,data)):
            return word
    raise ValueError('No admitting calendar')


def periodic(a, labels, record=None):
    """Given a sorted feasible input, return a periodic word in original labels."""
    n = len(a)
    if n == 0:
        return [0]
    if n == 1:
        return [labels[0]]
    if n <= 8:
        for gaps,w in tables()[0][n]:
            if all(x <= y for x,y in zip(gaps,a)):
                return [labels[ord(c)-65] if c != '.' else labels[0] for c in w]
        raise ValueError('No integer calendar')
    K = 8 if a[0] <= 3 else 9
    roots = [(max(Q(1,p),E/n),i) for i,p in enumerate(a)]
    children = {}
    while len(roots) > K:
        roots.sort()
        values = [x for x,i in roots]
        k = arity(values, K, record)
        parent = k*values[k-1]
        require(parent <= (SMALL if sum(values[1:])>H else Q(21,100)))
        idx = n+len(children)
        children[idx] = [i for x,i in roots[:k]]
        roots = roots[k:]+[(parent,idx)]
    roots.sort(reverse=True)
    rates = [x for x,j in roots]
    if record is not None and sum(rates[:-1])>H:
        record.add('fallback')
    seed = lookup(K,rates)
    required = {}
    for index,(x,i) in enumerate(roots):
        stack = [(i,1)]
        while stack:
            j,d = stack.pop()
            if j in children:
                group = children[j]
                for v in group:
                    stack.append((v,d*len(group)))
            else:
                required[index] = lcm(required.get(index,1),d)
    # A root receives as many visits per copy as its letter occurs. Use the
    # smallest common multiplier returning all round-robin phases to zero.
    from math import gcd
    copies = 1
    for i,d in required.items():
        copies = lcm(copies,d//gcd(d,seed.count(chr(65+i))))
    require(len(seed)*copies <= 4445280*n)
    phase = {i:0 for i in children}
    result = []
    for t in range(copies):
        for c in seed:
            v = roots[ord(c)-65][1]
            while v in children:
                group = children[v]
                u = group[phase[v]]
                phase[v] = (phase[v]+1)%len(group)
                v = u
            result.append(labels[v])
    require(not any(phase.values()))
    return result


def validate(periods, word, cyclic):
    """Check actual visits by nearest gaps, including endpoints or wraparound."""
    n = len(periods)
    where = [[] for _ in periods]
    for j,i in enumerate(word,1):
        require(0 <= i <= n)
        if i:
            where[i-1].append(j)
    if cyclic:
        require(len(word)>0 and (not n or 0 not in word))
    for p,times in zip(periods,where):
        if cyclic:
            require(times)
            visits = times+[times[0]+len(word)]
            bound = min(p,7000*n)
        else:
            visits = [0]+times+[len(word)+1]
            bound = p
        require(all(y-x <= bound for x,y in zip(visits,visits[1:])),p,visits[:8])


def solve(periods, word=False, record=None):
    """Report exact lifetime or construct a cycle. Optional 'word' includes labels."""
    raw = tuple(periods)
    a,labels = initialize(raw)
    finite = finite_result(a,word)
    if finite is not None:
        n,text = finite
        result = {'status':'finite','lifetime':n,'first_failure':n+1}
        if word:
            result['word'] = [labels[ord(x)-65] for x in text]
            validate(raw,result['word'],False)
        return result
    result = {'status':'perpetual'}
    if word:
        w = periodic(a, labels, record)
        validate(raw,w,True)
        result.update({'period':len(w),'word':w})
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('periods',type=int,nargs='*')
    parser.add_argument('--word',action='store_true',help='emit a longest word or a cycle')
    args = parser.parse_args()
    try:
        print(json.dumps(solve(args.periods,args.word)))
    except ValueError as e:
        parser.error(str(e))

