#!/usr/bin/env python3
"""Run all offline Python proof checks and verify generated Lean sources."""
from pathlib import Path
import argparse
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--catalogue', type=Path, help='optional path to FGOW combined.txt')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    if sys.version_info < (3,10):
        raise SystemExit('Python 3.10 or newer is required')
    if not __debug__:
        raise SystemExit('Run without -O')
    audit = ['check', 'seven', 'check_classification', 'compression', 'scaling', 'test_construct']
    compilers = ['generate_windows', 'generate_integers', 'generate_cover', 'generate_obstructions']
    for name in audit+compilers:
        print(f'\n>>> {name}.py',flush=True)
        command = [sys.executable, '-B', str(root/(name+'.py'))]
        if name in compilers:
            run = subprocess.run(command,check=True,stdout=subprocess.PIPE)
            print(len(run.stdout.splitlines()),'Lean sources reproduced',flush=True)
        else:
            subprocess.run(command,check=True)
    if args.catalogue:
        subprocess.run([sys.executable,'-B',str(root/'compare_library.py'),
                        str(args.catalogue.resolve())], check=True)
    print('\nAll requested checks passed. Lean build and kernel replay are separate.')


if __name__ == '__main__':
    main()

