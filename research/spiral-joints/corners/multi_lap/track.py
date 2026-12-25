"""Positions of the non-wall words lap by lap in the local model of step.py, with squares flipped by hand before one lap.
Usage: python track.py WORDFILE q "[(x, y), ...]" LAP LAPS   ->   lap, [(word length, start square, periods of V after it)]"""
import ast, sys
wf, q, F, at, n_laps = sys.argv[1], int(sys.argv[2]), ast.literal_eval(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
sys.argv = ['x', wf]
import step as M


def track(g, X0, laps, at=None, F=()):
    for m in range(laps):
        if m == at:
            for c in F: g[c] = not g.get(c, False)
        x, y, h = X0 - 6 * m, 2 * m, 0; w = []; P = []
        while x > M.XE + 8 * m:
            n = len(w); b = (M.V[n % 32] == 'L') if n < 96 else g.get((x, y), False)
            P.append((x, y)); g[x, y] = not b; w.append('L' if b else 'R'); h = (h + (3 if b else 1)) & 3; x += M.D[h][0]; y += M.D[h][1]
            if n > 200000: yield m, 'no exit'; return
        t = M.toks(''.join(w)); pos = 0; o = []
        for i, a in enumerate(t):
            if isinstance(a, int): pos += 32 * a
            else:
                if 0 < i < len(t) - 1: o.append((len(a), P[pos], t[i + 1]))
                pos += len(a)
        yield m, o


if __name__ == '__main__':
    for r in track(dict(M.paint(M.laps_for(q, [], [], 12))), M.XS, n_laps, at, F): print(*r)
