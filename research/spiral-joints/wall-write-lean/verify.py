#!/usr/bin/env python3
"""Plain simulation (a set of black squares) of the statements in WallWrite.lean and WallWriteX.lean, from the 12 squares.
It does not use the table of the Lean file, only the squares and times of the statements."""
import itertools, random
CELLS = [(-2,1),(1,9),(1,11),(2,-11),(2,-3),(2,0),(2,11),(3,-10),(4,10),(9,-2),(9,4),(11,-1)]
WRITE = {1: 85793, 2: 151409, 3: 235457, 4: 337937}      # writeTime N, printed by Lean
TIME_D = {1: [39928, 54240, 69064], 2: [58568, 79072, 100088]}                # timeD N (j + 3)
READ_D = {1: [[41755], [56131], [71019]], 2: [[61163, 61539], [81731, 82107], [102811, 103187]]}  # readD N j t
BOUND = {1: [31008, 42368, 54240], 2: [40728, 55328, 70440], 3: [50448, 68288, 86640]}   # bound N (j + 3)

class Ant:
    def __init__(s): s.b = set(CELLS); s.x = s.y = s.dx = 0; s.dy = 1; s.n = 0
    def step(s):
        p = (s.x, s.y); black = p in s.b
        if black: s.b.discard(p); s.dx, s.dy = -s.dy, s.dx
        else: s.b.add(p); s.dx, s.dy = s.dy, -s.dx
        s.x += s.dx; s.y += s.dy; s.n += 1
        return black
    def to(s, n):
        while s.n < n: s.step()
    def lap(s, m):          # run to the start of double lap m
        while (s.x, s.y, s.dx, s.dy) != (33 + 4 * m, 4, 1, 0): s.step()
def copy(a):
    c = Ant(); c.b = set(a.b); c.x, c.y, c.dx, c.dy, c.n = a.x, a.y, a.dx, a.dy, a.n; return c
def cells3(N, t): return [(-14-24*t, 45+24*N), (-14-24*t, 47+24*N), (-17-24*t, 48+24*N)]
MV = [[(-9,-4),(-9,-2),(-12,-1)], [(-13,-2),(-14,-3),(-17,0)], [(-12,0),(-14,-1),(-16,0)]]

def sparse():               # write_once and write_sparse
    for N in (1, 2, 3):
        a = Ant(); a.lap(6 * N + 4); assert a.n == WRITE[N]
        for b in itertools.product((0, 1), repeat=N):
            c = copy(a)
            for t in range(N):
                if b[t]: c.b ^= set(cells3(N, t))
            d = copy(c)
            for j in range(3):
                c.lap(6 * N + 4 + j + 3)
                assert c.n - WRITE[N] <= BOUND[N][j]
                assert all(((-17-24*t, 58+24*N+4*j) in c.b) == (not b[t]) for t in range(N))
            for j in range(3):
                d.to(WRITE[N] + BOUND[N][j])
                assert all(((-16-24*t, 56+24*N+4*i) in d.b) == bool(b[t]) for t in range(N) for i in range(j + 1))
        print('sparse   N =', N, 'all', 2 ** N, 'strings ok')
def balanced():             # write_balanced: 2N slots, times independent of the bits
    for N in (1, 2):
        a = Ant(); a.to(WRITE[2 * N])
        for b in itertools.product((0, 1), repeat=N):
            c = copy(a)
            for t in range(N): c.b ^= set(cells3(2 * N, 2 * t if b[t] else 2 * t + 1))
            for j in range(3):
                c.to(WRITE[2 * N] + TIME_D[N][j])
                assert all(((-17-48*t, 58+48*N+4*j) in c.b) == (not b[t]) for t in range(N))
                for t in range(N):
                    c.to(WRITE[2 * N] + READ_D[N][j][t]); assert ((c.x, c.y) in c.b) == (not b[t])
        print('balanced N =', N, 'all', 2 ** N, 'strings ok')
def tape(N, laps, seed):    # toggle_tape: random plan, each slot used at most once in three double laps
    rng = random.Random(seed); a = Ant(); state = [0] * N; last = [-9] * N; cnt = [0] * N; used = reads = 0
    for j in range(laps):
        m = 6 * N + 4 + j; a.lap(m)
        for t in range(N):
            if last[t] < j - 2:
                assert ((-17-24*t, 46+24*N+4*j) in a.b) == (not cnt[t] % 2); reads += 1
                if rng.random() < .5:
                    a.b ^= {(x-5-24*t, 33+4*m+y) for x, y in MV[state[t]]}
                    state[t] = 2 if state[t] == 1 else 1; last[t] = j; cnt[t] += 1; used += 1
    print('tape     N =', N, laps, 'double laps,', used, 'uses of a slot,', reads, 'reads ok')
def erase(N, J):             # write_erase: all strings b, all sets e, compared with the untouched spiral
    a = Ant(); a.to(WRITE[N])
    m = 6 * N + 4 + J + 3; free = Ant(); free.lap(m + 3); word = [free.step() for _ in range(40000)]
    for b in itertools.product((0, 1), repeat=N):
        c = copy(a)
        for t in range(N):
            if b[t]: c.b ^= set(cells3(N, t))
        c.lap(m)
        while (c.x, c.y, c.dx, c.dy) != (-5 - 24 * N, 33 + 4 * m, 0, 1): c.step()
        for e in itertools.product((0, 1), repeat=N):
            d = copy(c)
            for t in range(N):
                if b[t] and e[t]: d.b ^= {(x-5-24*t, 35+4*m+y) for x, y in ((-7,-4),(-10,0),(-12,-3),(-12,-2))}
            left = [b[t] and not e[t] for t in range(N)]; f = None
            for j in range(3):
                d.lap(m + 3 + j)
                if j == 0: f = copy(d)
                assert all(((-17-24*t, 70+24*N+4*J+4*j) in d.b) == (not left[t]) for t in range(N))
            assert any(left) or [f.step() for _ in range(40000)] == word
    print('erase    N =', N, 'J =', J, 'all strings and all sets ok')
if __name__ == '__main__':
    sparse(); balanced(); tape(1, 24, 1); tape(3, 24, 2); tape(5, 16, 3); erase(1, 0); erase(2, 1); erase(3, 2)
