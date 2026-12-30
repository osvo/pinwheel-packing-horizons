#!/usr/bin/env python3
"""Generate the Lean checks of the rational-demand certificates.

Inputs are the included numeric data. This program never searches for
schedules. Lean verifies every supplied calendar, the handling of the open
endpoints, every case split and the coverage of all the adjacent bands.
"""
from argparse import ArgumentParser
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
DEST = ROOT.parent / 'lean' / 'Packing'
PRE = """
/-! Generated from cover.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Rational.Cert

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

"""
POST = """
end Packing.Rational.Cert
"""
TARGETS = {
    (8, 0): ('two', '[1/2]', '(1/4)'),
    (8, 1): ('threes', '[1/3,1/3]', '(1/3)'),
    (8, 2): ('threeFour', '[1/3,1/4]', '(21/100)'),
    (8, 3): ('three', '[1/3]', '(21/100)'),
    (9, 0): ('four', '[]', '(1/4)'),
}


def join_fields(numbers, bits):
    return sum(x << (bits*i) for i, x in enumerate(numbers))


def pack_calendar(data):
    word, values = data
    slots = join_fields((ord(x)-65 for x in reversed(word)), 4)
    nums, dens, flags, start = zip(*values)
    entries = [len(word), slots, join_fields(nums, 12), join_fields(dens, 12),
               join_fields(flags, 1), join_fields(start, 12)]
    return '⟨' + ','.join(map(str, entries)) + '⟩'


def witness(name, k, calendar):
    return (f'def {name} : Witness {k} :=\n'
            f'  ⟨{pack_calendar(calendar)}, by decide +kernel⟩\n')


def express(k, tree):
    j, children = tree
    pairs = []
    fuel = 1
    for i, child in children:
        e, depth = express(k, child)
        pairs.append(f'({i},{e})')
        fuel = max(fuel, 1+depth)
    return f'.node w{k}_{j} [' + ','.join(pairs) + ']', fuel


def datafiles(group):
    k, scale = group['k'], group['U']
    calendars = group['calendars']
    n = k-1
    includes = []
    for i in range(0, len(calendars), 250):
        name = f'Words{k}Part{i//250}'
        includes.append(f'import Packing.{name}\n')
        lines = ['import Packing.Bands\n', PRE]
        lines.extend(witness(f'w{k}_{i+j}', k, desc)
                     for j, desc in enumerate(calendars[i:i+250]))
        yield name, ''.join(lines) + POST
    lines = includes + [PRE]
    for j, (prefix, cap, bands) in enumerate(group['regions']):
        nums = ','.join(map(str, prefix))
        lines.append(f'def g{k}_{j} : Limits := ⟨{scale},[{nums}],{cap}⟩\n')
    yield f'Library{k}', ''.join(lines) + POST
    results = []
    imports = []
    for j, (prefix, cap, bands) in enumerate(group['regions']):
        g = f'g{k}_{j}'
        proofs = []
        lines = [f'import Packing.Library{k}\n', PRE]
        for index, (left, right, t) in enumerate(bands):
            key = f'b{k}_{j}_{index}'
            expr, fuel = express(k, t)
            lines.extend([f'private def p{key} : Plan {n} := {expr}\n',
                          f'theorem {key} : Covered {g} {n} {left} {right} := by\n',
                          f'  apply cover_band (tree:=p{key}) (fuel:={fuel})\n',
                          '  all_goals decide +kernel\n\n'])
            proofs.append(key)
            if k == 9 or index+1 == len(bands):
                name = f'Band{k}Group{j}Part{index}'
                imports.append(f'import Packing.{name}\n')
                yield name, ''.join(lines) + POST
                lines = [f'import Packing.Library{k}\n', PRE]
        title, fixed, top = TARGETS[k, j]
        proof = proofs[0]
        for p in proofs[1:]:
            proof = f'({proof}.join {p})'
        results += [f'theorem {title} : BaseCase {fixed} {top} {k} := by\n',
                    f'  have aux := complete_bands (g:={g}) (n:={n}) (R:={bands[-1][1]})\n',
                    f'    (by decide +kernel) (by decide) (by decide +kernel) {proof}\n',
                    f'  have pref : {g}.prefix = {fixed} := by decide +kernel\n',
                    f'  have lim : {g}.bound = {top} := by decide +kernel\n',
                    '  rw [pref,lim] at aux\n  exact aux\n\n',
                    f'#print axioms {title}\n']
    yield f'Dimension{k}', ''.join(imports + [PRE] + results) + POST


def sources():
    for group in json.loads((ROOT/'cover.json').read_text(encoding='ascii')):
        yield from datafiles(group)


def main():
    parser = ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    for name, expected in sources():
        dest = DEST / (name+'.lean')
        if args.write:
            dest.write_text(expected, encoding='utf-8', newline='\n')
        if dest.read_text(encoding='utf-8') != expected:
            raise SystemExit(f'Not reproduced: {name}')
        print(name, len(expected))


if __name__ == '__main__':
    main()

