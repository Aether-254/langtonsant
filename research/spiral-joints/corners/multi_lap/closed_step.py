"""Finite spirals with a two-lap object (moving step or concave corner) in or after a wall of T = 30 periods of V: without
a joint, with one single joint and with one double joint in that wall. Usage: python closed_step.py BOARDS OUT [WORDFILE]
BOARDS: directory with L_594.txt and plus_1142.txt; pictures go to OUT; WORDFILE: the two lap words (default step_words.txt)."""
import itertools, os, sys
H = os.path.dirname(os.path.abspath(__file__)); BOARDS, OUT = (os.path.abspath(a) for a in sys.argv[1:3])
src = open(os.path.join(H, '..', 'closed', 'build.py')).read().replace("'../davi/'", repr(BOARDS + '/')); exec(src)
WF = (sys.argv[3:] + ['step_words.txt'])[0]; S = open(os.path.join(H, WF)).read().split(); TURN = walk(S[0], 0, 0, 0)[3]   # 0 step, 1 concave corner
assert walk(S[0], 0, 0, 0)[1:] == walk(S[1], 0, 0, 0)[1:]; NX = 4 + TURN; GROW = [0] + [1 - TURN] + [1] * (NX - 1)
J = ["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR", "RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"]


def laps(X4, ns, q, a0, p, nj, K):
    out = []
    for m in range(K):
        t = (m + p) % 2; w = ''
        for i, n in enumerate(ns):
            if i == 0 and nj:
                sh = 2 * m - 2 * t + 2 * p; assert sh % 4 == 0; a = a0 + sh // 4; assert 0 <= a <= n; w += V * a + J[t] * nj + V * (n - a)
            else: w += V * (n + m * GROW[i])
            w += S[(m + q) % 2] if i == 0 else X4[i - 1]
        out.append(w)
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


def make(q, p, nj, T=30, K=14):
    for k in sorted(itertools.product(range(3, 8), repeat=NX), key=sum):
        X4 = [X(a) for a in k]; r = solve([J[p] * nj + S[q]] + X4, None, [T] + [T if TURN else 60] + [60] * (NX - 1))
        if r is None: continue
        dx, dy, o, adv = r; ns = [T] + [T if TURN else 60] + [60] * (NX - 1)
        for ax, d in ((0, dx), (1, dy)):
            for u in range(4):
                a = adv[u][ax] // 4
                if a and a * d > 0: ns[next(i for i in range(1, NX + 1) if o[i] == u and GROW[i])] += abs(d); break
        f, e = paint(laps(X4, ns, q, T - 14, p, nj, K))
        if f is None or any(e[-2:]): continue
        return k, ns, f, laps(X4, ns, q, T - 14, p, nj, K)


def main():
    os.makedirs(OUT, exist_ok=True)
    for nj, lab in ((0, 'none'), (1, 'single'), (2, 'double')):
        for q in (0, 1):
            for p in ((0, 1) if nj else (0,)):
                r = make(q, p, nj)
                name = '%d_%s_q%d_p%d' % (len(S[0]), lab, q, p)
                if r is None: print(name, 'no start found'); continue
                k, ns, f, ls = r; B = {z for z, c in f.items() if c == 'L'} ; xs = [z[0] for z in B] + [0]; ys = [z[1] for z in B] + [0]
                rows = [''.join('X' if (x, y) in B else '.' for x in range(min(xs), max(xs) + 1)).rstrip('.') for y in range(max(ys), min(ys) - 1, -1)]
                open(os.path.join(OUT, name + '.txt'), 'w').write('%d %d 0\n' % (max(ys), -min(xs)) + '\n'.join(rows) + '\n')
                print(name, 'black', len(B), 'pieces', k, 'walls', ns, 'planned laps', len(ls), 'steps', sum(map(len, ls)), flush=True)


main()
