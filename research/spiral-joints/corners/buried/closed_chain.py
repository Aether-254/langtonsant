"""Finite L-shaped spirals whose notch corner is 113/193, with N joints on the wall after it and two extra black squares per joint.
Usage: python closed_chain.py OUT "gap,gap,..."     N = 2 * (number of gaps + 1), gaps as in chain.rs; "none" for no joints
       options after that: noise = joints without squares, bare = squares without joints
Needs the two boards described in ../README.md under ../davi/."""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.abspath(sys.argv[1]); os.chdir(os.path.join(H, '..', 'closed'))
exec(open('build.py').read())
J = ["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR", "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]
S = next(l.split()[1:] for l in open(os.path.join(H, 'corners.txt')) if l.startswith('two113_193 '))
DY = walk(S[0], 0, 0, 0)[2]; START = 16; GROW = [0, 0, 1, 1, 1, 1]; TIN = 30


def lap(m, X5, ns, joints):
    """turns of planned lap m: wall in, notch corner, wall out with the joints, five convex corners"""
    w = V * ns[0] + S[m % 2]; y = 2 * m + DY; used = 0; t = m % 2
    for b in joints:
        b -= 2 * t; assert b >= y and (b - y) % 4 == 0; w += V * ((b - y) // 4) + J[t]; used += (b - y) // 4; y = b + 6
    w += V * (ns[1] - used)
    for i, x in enumerate(X5): w += x + (V * (ns[i + 2] + m) if i < 4 else '')
    return w


def paint(ls):
    col, first, new = {}, {}, []; x = y = h = 0
    for w in ls:
        P, x, y, h = walk(w, x, y, h); b = 0
        for c, z in zip(w, P):
            if col.get(z) == c: return None, None
            if z not in col: first[z] = c; b += c == 'L'
            col[z] = c
        new.append(b)
    return first, new


def make(gaps, joints=True, squares=True, K=16, side=40):
    base = [START] if gaps is not None else []
    for g in gaps or []: base.append(base[-1] + g)
    js = [b + s for s in base for b in (30, 68)] if joints else []
    sq = [(x + s, y + s) for s in base for x, y in ((19, 28), (19, 32), (51, 64), (54, 67))] if squares else []
    tout = ((base[-1] if base else 0) + 160) // 4 - 3 * len(js) // 2
    for k in sorted(itertools.product(range(3, 8), repeat=5), key=sum):
        X5 = [X(a) for a in k]; ns = [TIN, tout, side, side, side, side]
        r = solve([S[0], J[0] * len(js) + X5[0]] + X5[1:], None, ns)
        if r is None: continue
        dx, dy, o, adv = r
        for ax, d in ((0, dx), (1, dy)):
            for u in range(4):
                a = adv[u][ax] // 4
                if a and a * d > 0: ns[next(i for i in range(6) if o[i] == u and GROW[i])] += abs(d); break
        ls = [lap(m, X5, ns, js) for m in range(K)]; f, e = paint(ls)
        if f is None or any(e[-2:]): continue
        B = {z for z, c in f.items() if c == 'L'}
        for x, y in sq:
            z = (x - 4 * TIN, y); assert z not in f, ('square is used by the first laps', z); B.add(z)
        return B, k, ns, len(js), len(sq), e
    return None


if __name__ == '__main__':
    g = None if sys.argv[2] == 'none' else [int(z) for z in sys.argv[2].split(',') if z]; opt = sys.argv[3:]
    r = make(g, 'bare' not in opt, 'noise' not in opt)
    if r is None: sys.exit('no start found')
    B, k, ns, nj, nq, e = r; xs = [z[0] for z in B] + [0]; ys = [z[1] for z in B] + [0]
    rows = [''.join('X' if (x, y) in B else '.' for x in range(min(xs), max(xs) + 1)).rstrip('.') for y in range(max(ys), min(ys) - 1, -1)]
    open(OUT, 'w').write('%d %d 0\n' % (max(ys), -min(xs)) + '\n'.join(rows) + '\n')
    print(os.path.basename(OUT), 'black squares', len(B), 'joints', nj, 'extra squares', nq, 'convex pieces', k, 'walls', ns, 'new black per planned lap', e)
