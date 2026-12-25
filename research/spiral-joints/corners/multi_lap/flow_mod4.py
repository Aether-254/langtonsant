"""Does counting forbid the class dx+dy = 3?  A relaxation of the lap equation, solved completely.

Fold the plane by the lap shift (2,2): coordinates f = y-x and s = x+y mod 4. On each folded square the turns, ordered by
lap, alternate R, L, R, ... starting with R. So #R - #L is the parity of the number of visits. Squares are always entered
horizontally or always vertically, depending on x+y mod 2. Keep only the number of passages mod 4 through each of the four folded
edges between diagonals f and f+1; the two facts give two equations mod 4 at every square. A corner of class 3 is excluded
by this counting only if no chain of solutions joins the counts of the wall before to the counts of the wall after."""
import os, sys
from collections import Counter
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'single_joint'))
from local import V, D, corners


def flows(w, x, y, h):
    E = Counter()                                # (lower diagonal, s of the lower square, upwards?) -> passages
    for c in w:
        a = y - x, (x + y) % 4; h = (h + (3 if c == 'L' else 1)) & 3; x += D[h][0]; y += D[h][1]; b = y - x, (x + y) % 4
        E[(a[0], a[1], 1) if b[0] > a[0] else (b[0], b[1], 0)] += 1
    return E


def state(E, g): return tuple(E[g, s, u] % 4 for s in (g % 2, g % 2 + 2) for u in (1, 0))


def step(g, st):
    """all counts between g+1 and g+2 that agree with counts st between g and g+1"""
    s0, t = g % 2, (g + 1) % 2; up = {s0: st[0], s0 + 2: st[2]}; dn = {s0: st[1], s0 + 2: st[3]}; o = {}
    for s in (t, t + 2):
        o[s] = []
        if t:                                    # entered vertically: N from below, S from above; left by E below, W above
            N, E = up[(s - 1) % 4], dn[(s + 1) % 4]
            for e in (0, 1):
                S = (e + N + 2 * E) % 4
                if (N + S) % 2 == e: o[s].append(((N + S - E) % 4, S))
        else:                                    # entered horizontally: W from below, E from above; left by S below, N above
            W, S = up[(s + 1) % 4], dn[(s - 1) % 4]
            for e in (0, 1):
                E = (2 * S + W - e) % 4
                if (E + W) % 2 == e: o[s].append(((E + W - S) % 4, E))
    return [a + b for a in o[t] for b in o[t + 2]]


if __name__ == '__main__':
    before, after = flows(V * 60, -1, 0, 0), flows(V * 60, 0, 0, 1)      # phase 0 at (f,s) = (1,3) and (0,0)
    ok = all(state(E, g + 1) in step(g, state(E, g)) for E in (before, after) for g in range(100, 110))
    for w in corners(3, 2).values():
        E = flows(V * 30 + w + V * 30, -1, 0, 0); ok &= all(state(E, g + 1) in step(g, state(E, g)) for g in range(60, 210))
    print('control: walls and known corners satisfy the equations:', ok)
    seen = {(0, state(before, 120))}; q = list(seen)
    for g, s in q:
        for t in step(g, s):
            k = (g + 1) % 4, t
            if k not in seen: seen.add(k); q.append(k)
    print('reachable (diagonal mod 4, counts):', len(seen))
    for f1 in (0, 2):
        for s1 in (0, 2):
            hit = []
            for g in range(4):
                k = (g - f1) % 4; st = state(after, 120 + k); d = {(k % 2 + 2 * i + s1) % 4: st[2 * i:2 * i + 2] for i in (0, 1)}
                hit.append((g, d[g % 2] + d[g % 2 + 2]) in seen)
            print('dy-dx = %d mod 4, dx+dy = %d mod 4: wall after reachable:' % ((f1 - 1) % 4, (s1 - 3) % 4), all(hit))
