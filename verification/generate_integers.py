#!/usr/bin/env python3
"""Recreate (or compare) the small integer-domain Lean certificates."""
from argparse import ArgumentParser
from pathlib import Path
import json
from generate_cover import DEST, ROOT, witness

ROOTS = [[2, 3], [3, 4, 4], [3, 4, 7, 9]]
PRE = """
/-! Generated from integers.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Small
open Rational

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

"""
POST = """
end Packing.Small
"""


def calendar(periods, word):
    values = [[1, p, 0, word[::-1].index(chr(65+i))] for i, p in enumerate(periods)]
    return word.replace('.', chr(65+len(periods))), values


def source(row, ends):
    k, words = row['k'], row['words']
    imports = []
    for i in range(0, len(words), 240):
        name = f'IntWords{k}Part{i//240}'
        imports.append(f'import Packing.{name}\n')
        lines = ['import Packing.Small\n', PRE]
        lines.extend(witness(f'c{k}_{i+j}', k, calendar(p, w))
                     for j, (p,w) in enumerate(words[i:i+240]))
        yield name, ''.join(lines)+POST
    chunks = []

    def code(t):
        if isinstance(t, int):
            if t >= 0:
                return f'(.word c{k}_{t})', 1
            if t == -1:
                return '.mass', 1
            if t >= -4:
                return f'(.root {ROOTS[-2-t]})', 1
            return f'(.row {ends[-5-t]})', 1
        i, m, left, right = t
        el, nl = code(left)
        er, nr = code(right)
        s = f'(.cut {i} {m} {el} {er})'
        if nl+nr >= 100:
            label = f'intTree{k}_{len(chunks)}'
            chunks.append(f'private def {label} : Tree {k} := {s}\n')
            return label, 1
        return s, nl+nr

    tree, _ = code(row['tree'])
    yield f'Integer{k}', ''.join(imports+[PRE]+chunks) + (
        f'private def t{k} : Tree {k} := {tree}\n'
        f'theorem ok{k} : Verified {k} := ⟨t{k}, by decide +kernel⟩\n'
        f'#print axioms ok{k}\n') + POST


def sources():
    data = json.loads((ROOT/'integers.json').read_text(encoding='ascii'))
    for row in data['rows']:
        yield from source(row, data['ends'])
    imports = ''.join(f'import Packing.Integer{k}\n' for k in range(2, 9))
    eqs = ' ∨ '.join(f'k = {k}' for k in range(2, 9))
    cases = '|'.join('rfl' for _ in range(2, 9))
    results = ''.join(f'  · exact ok{k}\n' for k in range(2, 9))
    yield 'Integers', imports + PRE + (
        'theorem verified {k : ℕ} (low : 2 ≤ k) (high : k ≤ 8) : Verified k := by\n'
        f'  have hh : {eqs} := by omega\n'
        f'  rcases hh with {cases}\n' + results +
        '#print axioms verified\n') + POST


def main():
    parser = ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for name, expected in sources():
        path = DEST/(name+'.lean')
        if args.write:
            path.write_text(expected, encoding='utf-8', newline='\n')
        if path.read_text(encoding='utf-8') != expected:
            raise SystemExit(f'Not reproduced: {name}')
        print(name, len(expected))


if __name__ == '__main__':
    main()

