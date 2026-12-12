"""Independent finite cross-check, not used by the proof.
A state prefix is identified by its start direction and colors read at steps
0..10. Translating the starting vertex does not change any counter. Every
choice at an unread vertex extends to a board by filling the rest white.
"""
from collections import Counter

counts = Counter()
dirs = ((0,1),(1,0),(0,-1),(-1,0))

def walk(pos, d, board, verts, edges, n):
    bits = (board[pos],) if pos in board else (False, True)
    for c in bits:
        k = (d + (-1 if c else 1)) % 4
        q = tuple(x + y for x, y in zip(pos, dirs[k]))
        edge = frozenset((pos,q))
        if n == 10:
            counts['realizable11'] += 1
            if len(edges) + 1 - len(verts) == 1 and 10 - len(edges) == 1:
                counts['r10=rev10=1'] += 1
                if edge in edges:
                    counts['firstEdge10 violations'] += 1
            if len(edges | {edge}) + 1 - len(verts | {q}) <= 1 and 11 - len(edges | {edge}) >= 2:
                counts['corridor11 violations'] += 1
        else:
            walk(q, k, {**board,pos:not c}, verts | {q}, edges | {edge}, n+1)

if __name__ == '__main__':
    for d in range(4):
        walk((0,0), d, {}, {(0,0)}, set(), 0)
    for metric in ('realizable11', 'r10=rev10=1', 'firstEdge10 violations', 'corridor11 violations'):
        print(f'{metric}: {counts[metric]}')
    assert counts['r10=rev10=1'] > 0
    assert not counts['firstEdge10 violations'] and not counts['corridor11 violations']
