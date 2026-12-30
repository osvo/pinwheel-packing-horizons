#!/usr/bin/env python3
"""Translate the explicit window certificate into Lean expressions.

The soundness theorem in Packing.Partition checks the resulting trees.
Run with --write to regenerate the files, or with no arguments to compare.
"""
from pathlib import Path
import argparse
import json

BASE = Path(__file__).resolve().parent
LEAN = BASE.parent / 'lean' / 'Packing'
SPLITS = [(1, 13), (14, 17), (18, 19), (20, 20), (21, 21), (22, 22), (23, 23), (24, 24)]
PRE = '''
/-! Generated from windows.json. Every tree is verified by kernel reduction. -/
namespace Packing.FiniteCheck

set_option maxRecDepth 50000
set_option maxHeartbeats 128000000
set_option Elab.async false

'''
POST = '''
end Packing.FiniteCheck
'''


def translate(t, lo, hi):
    if t is None:
        return '.high'
    if t == '-':
        if lo != hi:
            raise ValueError('non-singleton exception')
        return '(.exceptional [' + ','.join(map(str, lo)) + '])'
    if isinstance(t, str):
        code = sum(1 << (32 * (ord(c)-65) + j) for j, c in enumerate(t) if c != '.')
        return f'(.word {code})'
    i, m, left, right = t
    top = [min(y, m) if j <= i else y for j, y in enumerate(hi)]
    bottom = [max(x, m+1) if j >= i else x for j, x in enumerate(lo)]
    return f'(.cut {i} {m} {translate(left, lo, top)} {translate(right, bottom, hi)})'


def sources():
    rows = json.loads((BASE / 'windows.json').read_text(encoding='ascii'))
    imports = []
    for start, end in SPLITS:
        name = f'Data{end}'
        imports.append(f'import Packing.{name}\n')
        lines = ['import Packing.Partition\n', PRE]
        for n in range(start, end + 1):
            tables = rows[str(n)]
            for k, tree in enumerate(tables, 1):
                expr = translate(tree, [1]*k, [n]*k)
                lines += [f'private def w{n}_{k} : Tree := {expr}\n',
                          f'private theorem v{n}_{k} : Verified {n} {k} :=\n',
                          f'  ⟨w{n}_{k}, by decide +kernel⟩\n\n']
            lines += [f'theorem at{n} (k : ℕ) (lo : 0 < k) (hi : k ≤ cap {n}) : Verified {n} k := by\n',
                      f'  change k ≤ {len(tables)} at hi\n', '  interval_cases k\n']
            lines += [f'  · exact v{n}_{k}\n' for k in range(1, len(tables)+1)]
            lines.append('\n')
        yield name, ''.join(lines) + POST
    lines = imports + [PRE, 'theorem data (n : ℕ) (low : 0 < n) (high : n ≤ 24) :\n',
                       '    ∀ k, 0 < k → k ≤ cap n → Verified n k := by\n', '  interval_cases n\n']
    lines += [f'  · exact at{n}\n' for n in range(1, 25)]
    yield 'Data', ''.join(lines) + POST


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for name, src in sources():
        path = LEAN / (name + '.lean')
        if args.write:
            path.write_text(src, encoding='utf8', newline='\n')
        elif path.read_text(encoding='utf8') != src:
            raise ValueError('source mismatch in ' + name)
        print(name, len(src), 'characters')


if __name__ == '__main__':
    main()

