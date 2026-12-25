"""Separate simulator (set of black squares) for the pictures of closed_step.py. Usage: python check_closed.py STEPS FILE..."""
import re, sys
V3 = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR" * 3
for f in sys.argv[2:]:
    head, *rows = open(f).read().split('\n'); r0, c0, h = map(int, head.split())
    black = {complex(c, r) for r, row in enumerate(rows) for c, ch in enumerate(row) if ch == 'X'}   # row number grows downwards
    n = len(black); z = complex(c0, r0); d = [-1j, 1, 1j, -1][h]; out = []
    for t in range(int(sys.argv[1])):
        if z in black: black.remove(z); d *= -1j; out.append('L')
        else: black.add(z); d *= 1j; out.append('R')
        z += d
    w = ''.join(out); hw = w[-60000:-104] == w[-59896:]
    kinds = []; pos = [(m.start(), m.end()) for m in re.finditer('(?:%s){3,}' % V3[:32], w)]
    for (a, b), (c, _) in zip(pos, pos[1:]):
        if c - b != 303: kinds.append(((b - a) // 32, c - b))
    odd = [k for k in kinds if k[1] not in (333, 363, 393, 423)]   # convex corners left out
    known = {k[1] for k in odd[:4]} | {44, 76, 88, 152}; dead = next((i for i, k in enumerate(odd) if k[1] not in known), len(odd))
    print(f.split('/')[-1], 'black squares', n, 'highway' if hw else 'NO highway', '| (V before, word length):', odd[:3], '..', odd[max(0, dead - 3):dead], 'then', odd[dead:dead + 5], flush=True)
