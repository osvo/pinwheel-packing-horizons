#!/usr/bin/env python3
"""Separate seven-day test for the envelope at exact lifetime six."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from generate_windows import BASE, LEAN, translate
from check import require, infeasible
import json


def direct():
    out = []
    for k in range(1, 8):
        for a in combinations_with_replacement(range(1,8), k):
            if sum(Q(1,p) for p in a) <= Q(16,15) and infeasible(a,7):
                out.append(a)
    require(out == [(2,3,5),(3,3,5,5)])
    require(infeasible(out[0],6) and not infeasible(out[1],6))
    print('All active seven-day failures of density at most 16/15', out)


def source():
    data = json.loads((BASE/'seven.json').read_text(encoding='ascii'))
    require(len(data) == 7)
    lines = ['''import Packing.Partition

/-! Additional seven-day check for the sharp bound at exact lifetime six. -/
namespace Packing.FiniteCheck

def seven : Row := ⟨16,15,[[2,3,5],[3,3,5,5]]⟩

def SevenVerified (k : ℕ) : Prop :=
  ∃ t, check seven 7 k (fun _ => 1) (fun _ => 7) t = true

''']
    for k,t in enumerate(data,1):
        s = translate(t,[1]*k,[7]*k)
        lines.append(f'private def s{k} : Tree := {s}\n')
        lines.append(f'private theorem ok{k} : SevenVerified {k} := ⟨s{k}, by decide +kernel⟩\n\n')
    lines += ['theorem seven_verified (k : ℕ) (lo : 0 < k) (hi : k ≤ 7) : SevenVerified k := by\n',
              '  interval_cases k\n']
    lines.extend(f'  · exact ok{k}\n' for k in range(1,8))
    return ''.join(lines)+'\nend Packing.FiniteCheck\n'


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    direct()
    expected = source()
    dest = LEAN/'Seven.lean'
    if args.write:
        dest.write_text(expected, encoding='utf-8', newline='\n')
    require(dest.read_text(encoding='utf-8') == expected)
    print('Seven-day certificate reproduced.')

