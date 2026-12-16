#!/usr/bin/env python3
"""Verify the archive-only coordinate cover against original release files.

No Lean invocations. In particular no early singleton certificate is compiled.
"""
from pathlib import Path
import ast
import hashlib
import sys


def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()


def definition(f, name):
    body = f.read_text(encoding='utf-8')
    a = body.index('def ' + name + ' : List Point :=')
    b = body.index('\n\n', a)
    return body[a:b]


def extract(root):
    blocks, points = [], []
    for i in range(60):
        block = definition(root / f'SingleBlackEarly/G{i:02d}.lean', f'sbGroup{i:02d}')
        blocks.append(block)
        points += ast.literal_eval(block.split(':=', 1)[1].strip())
    blocks.append(definition(root / 'SingleBlackEarly/Cells.lean', 'earlyCells'))
    src = (root / 'SingleBlackCoverCells.lean').read_text(encoding='utf-8')
    blocks.append(src[src.index('set_option maxRecDepth'):src.index('\n\nend LangtonsAnt')])
    template = ('import SingleBlackCover\nnamespace LangtonsAnt.SingleSandbox\n'
                + '\n\n\n'.join(blocks)
                + '\n\n\n#print axioms LangtonsAnt.SingleSandbox.earlyCells_cover\n'
                + 'end LangtonsAnt.SingleSandbox\n')
    return template.encode(), points


def check(root):
    here = Path(__file__).resolve().parent
    for line in (here / 'COVER.sha256').read_text(encoding='utf-8').splitlines():
        digest, name = line.split('  ')
        if sha(root / name) != digest:
            raise ValueError(f'unexpected original source: {name}')
    template, points = extract(root)
    if template != (here / 'CoverPreflight.lean').read_bytes():
        raise ValueError('extraction does not match archived source')
    print('Archived source reproduced exactly,', len(points), 'entries,',
          len(set(points)), 'distinct coordinates,', points.count((0, 0)), 'origin entries.')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit(f'usage: python3 {sys.argv[0]} RELEASE_SOURCE_ROOT')
    check(Path(sys.argv[1]))
