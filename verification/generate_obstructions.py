#!/usr/bin/env python3
"""Derive upper certificates independently of the lower schedule search.

Each successful recursive return states that any age state at least as
old as the returned vector must fail within at most the returned height.
No evaluation of this program is trusted by Lean.
"""
from argparse import ArgumentParser
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
DEST = ROOT.parent / 'lean' / 'Packing'
PRE = """
/-! Generated from finite_words.json by generate_obstructions.py. -/
namespace Packing.Dag

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

"""
POST = """
end Packing.Dag
"""


def derive(periods, lifetime):
    k = len(periods)
    nodes, by_height, cache = [], {}, {}

    def add(x, h, edges):
        j = len(nodes)
        nodes.append((x, h, edges))
        by_height.setdefault(h, []).append((x, j))
        return j

    for i, p in enumerate(periods):
        add(tuple(p if j == i else 0 for j in range(k)), 0, ())

    def recurse(x, budget):
        if x in cache and nodes[cache[x]][1] <= budget:
            return cache[x]
        for h in sorted(by_height):
            if h > budget:
                break
            for y, i in reversed(by_height[h]):
                if all(u <= v for u, v in zip(y, x)):
                    cache[x] = i
                    return i
        if not budget:
            raise ValueError(f'Longer schedule for {periods}')
        r = tuple(t+1 for t in x)
        edges = [recurse(r[:i]+(0,)+r[i+1:], budget-1) for i in range(k)]
        # Weakest age lower bound supporting all the chosen children.
        y = tuple(max(max(nodes[c][0][j] for c in edges)-1, 0) for j in range(k))
        height = 1 + max(nodes[c][1] for c in edges)
        idx = add(y, height, edges)
        cache[x] = idx
        return idx

    root = recurse((0,)*k, lifetime+1)
    if root != len(nodes)-1 or nodes[root][1] != lifetime+1:
        raise ValueError('Root mismatch')
    return nodes


def codes(nodes):
    if len(nodes) > 4096:
        raise ValueError('Link overflow')
    entries = []
    for ages, h, edges in nodes:
        if h >= 256 or len(ages) > 6 or max(ages) >= 32:
            raise ValueError('Entry overflow')
        z = h + sum(v << (8+5*i) for i, v in enumerate(ages))
        z += sum(j << (40+12*i) for i, j in enumerate(edges))
        entries.append(z)
    for i in range(0, len(entries), 128):
        yield hex(sum(e << (128*j) for j, e in enumerate(entries[i:i+128])))


def one(index, periods, word):
    n = len(word)
    w = [ord(t)-65 for t in word]
    nodes = derive(periods, n)
    blocks = ',\n  '.join(codes(nodes))
    return (f'private def d{index} : Blocks := [\n  {blocks}]\n'
            f'theorem life{index} : Lifetime {periods} {n} := by\n'
            f'  apply exact_length (w:={w}) (d:=d{index}) (root:={len(nodes)-1})\n'
            '  · decide +kernel\n  · simp [Positive]\n  · rfl\n  · decide +kernel\n\n')


def sources():
    data = json.loads((ROOT/'finite_words.json').read_text(encoding='ascii'))
    imports = []
    limits = [0, 9, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 31, 34, 41]
    for i, j in zip(limits, limits[1:]):
        name = f'FiniteLife{i}'
        imports.append(f'import Packing.{name}\n')
        entries = [one(t, *data[t]) for t in range(i, j)]
        yield name, ''.join(['import Packing.Dag\n', PRE]+entries)+POST
    result = imports + [PRE]
    for name, start, stop in [('extraTable', 0, 27), ('shortTable', 27, 41)]:
        pairs = ',\n  '.join(f'({a},{len(w)})' for a, w in data[start:stop])
        result.extend([f'def {name} : List (Team × ℕ) := [\n  {pairs}]\n\n',
                       f'theorem {name}_sound {{a : Team}} {{n : ℕ}}\n',
                       f'    (mem : (a,n) ∈ {name}) : Lifetime a n := by\n',
                       f'  simp only [{name},List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem\n',
                       '  rcases mem with ' + '|'.join('⟨rfl,rfl⟩' for t in range(start, stop))+'\n'])
        result.extend(f'  · exact life{t}\n' for t in range(start, stop))
        result.append(f'\n#print axioms {name}_sound\n\n')
    yield 'FiniteLives', ''.join(result)+POST


def main():
    parser = ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for name, expected in sources():
        dest = DEST/(name+'.lean')
        if args.write:
            dest.write_text(expected, encoding='utf-8', newline='\n')
        if dest.read_text(encoding='utf-8') != expected:
            raise SystemExit(f'Not reproduced: {name}')
        print(name, len(expected))


if __name__ == '__main__':
    main()

