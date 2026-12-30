#!/usr/bin/env python3
"""Optional, offline comparison with the pinned FGOW combined.txt.

Usage: python compare_library.py PATH/TO/combined.txt
See PROVENANCE.md. This program does not download any files.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from check_classification import read, require, den, H

SHA = '99434e69702de9c1ee49bad23ac9e4ce50ff80eec0ecfd976cd2a02872e46306'
EXAMPLE = (3,4,10,12,15,504,504,504)


def gaps(word):
    where = {}
    for i,c in enumerate(word):
        where.setdefault(c, []).append(i)
    require(set(where) == set('ABCDEFGH'))
    return tuple(max(y-x for x,y in zip(u,u[1:]+[u[0]+len(word)]))
                 for _,u in sorted(where.items()))


def fits(word):
    # Reassignment of labels is allowed. Matching sorted gaps to sorted
    # periods is necessary and sufficient for such an assignment.
    return all(x <= y for x,y in zip(sorted(gaps(word)), EXAMPLE))


def main():
    parser = ArgumentParser()
    parser.add_argument('combined', type=Path)
    data = parser.parse_args().combined.read_bytes().replace(b'\r\n',b'\n')
    require(sha256(data).hexdigest() == SHA, 'Use the pinned text, with LF line endings')
    original = [line.split(',',1)[0] for line in data.decode('ascii').splitlines()]
    eight = [w for w in original if len(set(w)) == 8]
    require(len(eight) == 5581 and not any(fits(w) for w in eight))
    require(den(EXAMPLE[:-1]) == H)
    known = set(original)
    for group in read('cover.json'):
        words = [w for w,rates in group['calendars']]
        extra = [w for w in words if w not in known]
        if group['k'] == 8:
            require(sorted(map(len,extra)) == [68,70,107,372,420,428,468])
            require([gaps(w) for w in extra if fits(w)] == [(3,4,10,12,15,45,88,88)])
        else:
            require(group['k'] == 9 and not extra)
        print('Dimension',group['k'],'included words',len(words),'outside combined.txt',len(extra))
    print('No eight-letter word in the pinned file covers the example, even up to relabeling.')


if __name__ == '__main__':
    main()

