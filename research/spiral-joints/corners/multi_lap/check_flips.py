"""Replays, in Python, three collisions with a fixed single joint that flips.rs found to be survivable with two flipped squares."""
import sys
sys.argv = ['x']
import step, alternating as alt, collide
from local import C, V, D, walk, toks


def replay(name, init, start, stop, flips, at, laps):
    g = dict(init); print(name, 'flips', flips, 'before lap', at)
    for m in range(laps):
        if m == at:
            for c in flips: g[c] = not g.get(c, False)
        x, y, h = start - 6 * m, 2 * m, 0; w = []
        while not stop(m, x, y) and len(w) < 200000:
            k = len(w); b = (V[k % 32] == 'L') if k < 96 else g.get((x, y), False)
            g[x, y] = not b; w.append('L' if b else 'R'); h = (h + (3 if b else 1)) & 3; x += D[h][0]; y += D[h][1]
        t = toks(''.join(w))
        if m in (0, 1) or at - 3 <= m < at + 6 or m >= laps - 2: print('  lap', m, [(len(a), t[i + 1]) for i, a in enumerate(t[:-1]) if not isinstance(a, int) and a])


replay('step 476/556 takes in a single joint and becomes the step 468/548:', step.paint(step.laps_for(0, [(step.inj(12, 1), 1)], [], 12)), step.XS + 2,
       lambda m, x, y: x <= step.XE + 8 * m, [(47, 58), (48, 61)], 26, 80)
alt.A = [C, C]; alt.DY = walk(C, 0, 0, 0)[2]
replay('27-step corner takes in a single joint of the wall after it and becomes the corner 167/247:', alt.paint(alt.laps_for(0, [], [(alt.DY + 48, 0)], 12)), alt.XS,
       lambda m, x, y: y >= alt.YS - 6 * m, [(52, 49), (53, 50)], 25, 70)
s = collide.Setup([('m', 0, 20), ('j', 0, 16)])
replay('moving joint 62/134 passes a single joint:', collide.paint(s.laps(12)), s.X0, lambda m, x, y: x <= -800 + 8 * m, [(1, 52), (-2, 56)], 29, 80)
