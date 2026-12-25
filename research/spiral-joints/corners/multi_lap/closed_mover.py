"""Finite spirals with four convex corners whose first wall carries the moving joint 62/134, alone or with a fixed single joint
ahead of it. Usage: python closed_mover.py BOARDS OUT   (as closed_step.py)"""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); BOARDS, OUT = (os.path.abspath(a) for a in sys.argv[1:3])
exec(open(os.path.join(H, '..', 'closed', 'build.py')).read().replace("'../davi/'", repr(BOARDS + '/')))
M = open(os.path.join(H, 'mover_words.txt')).read().split()
J = ["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR", "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]


def q4(a): assert a % 4 == 0 and a >= 0, a; return V * (a // 4)


def laps(X4, ns, q, p, T, G, E, K):
    out = []
    for m in range(K):
        t = (m + q) % 2; s = (m + p) % 2
        w = q4(4 * T + 4 * m - 4 * t + 4 * q) + M[t]                      # wall start +2 per lap, mover -2 per lap (+4 on its long word)
        w += q4(4 * E) if p is None or G is None else q4(4 * G - 2 * m - 2 * s + 2 * p) + J[s] + q4(4 * E + 2 * m + 2 * s - 2 * p)
        out.append(w + ''.join(x + (V * (n + m) if i < 3 else '') for i, (x, n) in enumerate(zip(X4, ns + [0]))))
    return out


def paint(ls):
    col = {}; first = {}; x = y = h = 0; new = []
    for w in ls:
        P, x, y, h = walk(w, x, y, h); b = 0
        for c, z in zip(w, P):
            if col.get(z) == c: return None, None
            if z not in col: first[z] = c; b += c == 'L'
            col[z] = c
        new.append(b)
    return first, new


def make(q, p, G, T=20, E=30, K=14):
    for k in sorted(itertools.product(range(3, 8), repeat=4), key=sum):
        X4 = [X(a) for a in k]; eff = [M[q] + (J[p] if G is not None else '')] + X4
        r = solve(eff, None, [T + E + (G or 0), 0, 60, 60, 60])           # the wall of 0 periods stands for the end of wall 0
        if r is None: continue
        dx, dy, o, adv = r; ns = [60, 60, 60]; e = E; bad = False
        for ax, d in ((0, dx), (1, dy)):
            for u in range(4):
                a = adv[u][ax] // 4
                if a and a * d > 0:
                    i = next((i for i in range(3) if o[i + 2] == u), None)
                    if i is None: e += abs(d)
                    else: ns[i] += abs(d)
                    break
        f, new = paint(laps(X4, ns, q, p or 0, T, G, e, K))
        if f is None or any(new[-2:]): continue
        return k, ns, e, f


def main():
    os.makedirs(OUT, exist_ok=True)
    for lab, G in (('mover', None), ('mover_joint', 12)):
        for q in (0, 1):
            for p in ((0, 1) if G is not None else (0,)):
                r = make(q, p, G); name = '%s_q%d_p%d' % (lab, q, p)
                if r is None: print(name, 'no start found'); continue
                k, ns, e, f = r; B = {z for z, c in f.items() if c == 'L'}; xs = [z[0] for z in B] + [0]; ys = [z[1] for z in B] + [0]
                rows = [''.join('X' if (x, y) in B else '.' for x in range(min(xs), max(xs) + 1)).rstrip('.') for y in range(max(ys), min(ys) - 1, -1)]
                open(os.path.join(OUT, name + '.txt'), 'w').write('%d %d 0\n' % (max(ys), -min(xs)) + '\n'.join(rows) + '\n')
                print(name, 'black', len(B), 'pieces', k, 'walls', 20, G, e, ns, flush=True)


main()
