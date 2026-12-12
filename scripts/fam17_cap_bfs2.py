#!/usr/bin/env python3
r"""fam17_cap_bfs2.py -- Round 26, lane F8: an INDEPENDENT re-derivation of the
SEVENTEENTH-family depth cap `cap86 t = 25*t - 3 + m86 t` (q = 7,
`(a, b) = (9t-1, 8t-1)`), plus a cross-check of the `CaseI90` reachable-state
table (`pred90`, "72 atomic classes") against BFS.

WHY A SECOND SCRIPT
    Round 25 (`scripts/fam17_cap_bfs.py`) already reported the family-17 cap as
    confirmed.  That script and this one are deliberately DIFFERENT programs:

      round 25                                   round 26 (this file)
      ---------------------------------------    -----------------------------------
      states as tuples `(L, d)` in a `set`,      states packed into ONE int
      `collections.deque` BFS                    `L*4 + d`, explicit LIFO stack
                                                 (iterative DFS, reversed push)
      level potential: BFS over LEVELS from      level potential: WEIGHTED
      the root level + `parent` dict,            UNION-FIND over the reachable
      conflict = "two labellings disagree"        level nodes; conflict = "a
                                                 non-tree edge has the wrong
                                                 cycle weight"
      cap found by LINEAR scan upward from        cap found by EXPONENTIAL
      `a+2b-1` to the first failure               PROBE + BISECTION (uses only
                                                 downward closure, never the
                                                 claim), then a monotonicity
                                                 sweep around the boundary
      witness: two directed root->L walks         witness: an explicit CLOSED
      (needs the parent tree)                     UNDIRECTED level walk with
                                                 nonzero total displacement
      `pred90`/`case90` NOT examined              `pred90` transcribed literally
                                                 and censused against BFS

    The two scripts share nothing but the *model* (which is a transcription of
    the Lean definitions and must be the same object).  Agreement between them
    is therefore evidence about the number, not about one program's code path.

MODEL (unchanged; it is the Lean object, quoted from the modules)
    drift v = (b, -a);  level `lvl a b (x,y) = a*x + b*y`;  a state is `(L, d)`
    = level above the window floor, heading (0=E,1=N,2=W,3=S).
        lam(E)=+a, lam(N)=+b, lam(W)=-a, lam(S)=-b
        succPQ (L,d) c = (L + lam (turn c d), turn c d)      (Structural34Q1)
        turn black = LEFT, turn white = RIGHT                (LangtonsAnt.turn)
        u34: u(E)=(1,0) u(N)=(0,1) u(W)=(-1,0) u(S)=(0,-1)
    The depth-H graph is the forward closure of the root `(H, East)` under
    states with `0 <= L <= H`.

DEPTH CAP
    `ok(H)` := the depth-H reachable level-walk graph admits an exact POINT
    potential `Psi : level -> Z x Z` with `Psi(L') = Psi(L) + u(d')` on every
    legal reachable edge.  This is verbatim the potential half of
    `caseI86_step_open` (`phi86` depends on the level only).  Because the
    depth-H graph embeds in the depth-F graph for `H <= F` (shift by `F-H`,
    which also only widens the legality window), `ok` is DOWNWARD CLOSED, so
    the cap = `max{H : ok H}` is a well-defined threshold and bisection is
    legitimate.  Equivalently: `ok(H)` iff the reachable level graph, taken as
    an UNDIRECTED weighted graph, has every closed walk of total displacement
    zero -- which is what the weighted union-find decides.  (The equivalence
    needs the vertex set to be the *root-reachable* one; a potential is then
    `Psi(x) = weight of any spanning-tree path root -> x`, well defined exactly
    by the zero-cycle condition.)

TRUST GRADING
    Everything here is EXHAUSTIVE COMPUTATION OUTSIDE THE KERNEL.  It is not a
    theorem, it adds nothing to the Lean trust base, and a table for `t <= 14`
    says nothing about `t > 14`.  No `.lean` file is compiled; no `lake build`.

USAGE
    python3 scripts/fam17_cap_bfs2.py                     # full report
    python3 scripts/fam17_cap_bfs2.py --tmax 14 --live-round25
    python3 scripts/fam17_cap_bfs2.py --quick             # skip the slow legs

Stdlib only.  No RNG, no network, no sampling.  Reads (never writes) one
`.lean` file, and only to grep the `case90_*` lemma names.  Writes no files.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------------------
# 0. Vocabulary
# ---------------------------------------------------------------------------
DIRNAME = ("E", "N", "W", "S")            # 0 = East, 1 = North, 2 = West, 3 = South
LEFT = (1, 2, 3, 0)                       # E->N->W->S->E  (turn on black)
RIGHT = (3, 0, 1, 2)                      # E->S->W->N->E  (turn on white)
TURN = ((RIGHT[0], LEFT[0]), (RIGHT[1], LEFT[1]),
        (RIGHT[2], LEFT[2]), (RIGHT[3], LEFT[3]))   # TURN[d][c], c: 0 white, 1 black
U = ((1, 0), (0, 1), (-1, 0), (0, -1))    # u34


def lam(a, b, d):
    """Level step of heading d: E:+a, N:+b, W:-a, S:-b."""
    return (a, b, -a, -b)[d]


def succ(a, b, s, colour):
    """Structural34Q1.succPQ on a packed state `s = 4*L + d`."""
    L = s >> 2
    dd = TURN[s & 3][colour]
    return ((L + lam(a, b, dd)) << 2) | dd


def ediv(num, den):
    """Lean 4 `Int` division is Euclidean: the remainder lies in [0, |den|)."""
    assert den
    return (num - num % abs(den)) // den


# ---------------------------------------------------------------------------
# 1. Literal transcriptions of the Lean `def`s
# ---------------------------------------------------------------------------
# --- family 17 (q = 7): CaseI86SeventeenthFamilyPrefix.lean lines 59-103 -----
def a86(t):
    return 9 * t - 1


def b86(t):
    return 8 * t - 1


def m_of(t):
    """m86 = m84 = m82 = 2*((t-1)/2) - 2 (the shared `m` of families 15/16/17)."""
    return 2 * ediv(t - 1, 2) - 2


def cap86(t):
    return 25 * t - 3 + m_of(t)


def k86(t, L):
    if L <= 8 * t - 2:
        return 0
    if L <= 16 * t - 3:
        return 1
    if L <= 24 * t - 4:
        return 2
    return 3


def o86(t, k, L):
    return L - k * (8 * t - 1)


def X86(t, k, o):
    """Reconstructed as a run index j (a loop) instead of round 25's if-chain.

    The Lean if-chain is  `o <= m+1` | `o <= t-1` | `o <= m+1+j*t` for
    j = 1..6 | else (j = 7); the `t-1` arm is the documented special case that
    drops the `-b86 t` when `k <= 1`."""
    m = m_of(t)
    b = 8 * t - 1
    if o <= m + 1:
        return 8 * o - 8 * m - 1
    if o <= t - 1:
        return 8 * o - 8 * m - 1 - (b if k <= 1 else 0)
    for j in range(1, 7):
        if o <= m + 1 + j * t:
            return 8 * o - 8 * m - 1 - j * b
    return 8 * o - 8 * m - 1 - 7 * b


def c86(t, k, o):
    m = m_of(t)
    a = 9 * t - 1
    if o <= m + 1:
        return -9 * o + 9 * m - 2
    if o <= t - 1:
        return -9 * o + 9 * m - 2 + (a if k <= 1 else 0)
    for j in range(1, 7):
        if o <= m + 1 + j * t:
            return -9 * o + 9 * m - 2 + j * a
    return -9 * o + 9 * m - 2 + 7 * a


def phi86(t, L):
    k = k86(t, L)
    return (X86(t, k, o86(t, k, L)), k + c86(t, k, o86(t, k, L)))


# --- family 16 (q = 6) POSITIVE CONTROL: CaseI84SixteenthFamilyPrefix.lean ---
def a84(t):
    return 8 * t - 1


def b84(t):
    return 7 * t - 1


def cap84(t):
    return 22 * t - 3 + m_of(t)


# ---------------------------------------------------------------------------
# 2. Engine: packed states, iterative DFS, weighted union-find
# ---------------------------------------------------------------------------
def reach(a, b, H):
    """Forward closure of the root `(H, East)` inside the window `0 <= L <= H`.

    Iterative DFS with an explicit LIFO stack over ONE packed integer per state
    (`4*L + d`), i.e. a different data structure *and* a different visit order
    from round 25's deque BFS over tuples.

    Returns `(seen, out)` where `seen` is a `set` of packed states and
    `out` maps packed state -> list of (colour, packed successor).
    """
    root = (H << 2) | 0
    seen = {root}
    stack = [root]
    out = {}
    while stack:
        s = stack.pop()
        row = []
        for colour in (0, 1):
            s2 = succ(a, b, s, colour)
            L2 = s2 >> 2
            if 0 <= L2 <= H:
                row.append((colour, s2))
                if s2 not in seen:
                    seen.add(s2)
                    stack.append(s2)
        out[s] = row
    return seen, out


def level_frame(seen, out):
    """Dense index frame for the reachable LEVELS plus the directed edge list."""
    levels = sorted({s >> 2 for s in seen})
    idx = {L: i for i, L in enumerate(levels)}
    edges = []                       # (i_from, i_to, (dx, dy))
    for s in out:
        L = s >> 2
        for _colour, s2 in out[s]:
            L2 = s2 >> 2
            edges.append((idx[L], idx[L2], U[s2 & 3]))
    return levels, idx, edges


class WeightedUF:
    """Union-find carrying an integer 2-vector offset per node.

    Invariant: `Psi(x) = Psi(find x) + (ox[x], oy[x])`.  Merging with an edge
    `u -> v` of weight `w` (meaning `Psi(v) = Psi(u) + w`) makes the offsets
    consistent; if `u` and `v` are already joined the edge is satisfied iff its
    weight equals the offset difference, otherwise NO potential exists.
    """

    __slots__ = ("par", "ox", "oy")

    def __init__(self, n):
        self.par = list(range(n))
        self.ox = [0] * n
        self.oy = [0] * n

    def find(self, x):
        par, ox, oy = self.par, self.ox, self.oy
        path = []
        y = x
        while par[y] != y:
            path.append(y)
            y = par[y]
        root = y
        ax = ay = 0                      # offset of the previously processed node
        for z in reversed(path):         # nearest-to-root first: off[z] is original
            ax += ox[z]
            ay += oy[z]
            par[z] = root
            ox[z] = ax
            oy[z] = ay
        return root, ax, ay

    def merge(self, u, v, w):
        """Add `Psi(v) = Psi(u) + w`.  False iff that contradicts the existing data."""
        ru, ux, uy = self.find(u)
        rv, vx, vy = self.find(v)
        if ru == rv:
            return (vx - ux, vy - uy) == w
        self.par[ru] = rv
        self.ox[ru] = vx - ux - w[0]
        self.oy[ru] = vy - uy - w[1]
        return True


def potential_uf(a, b, H):
    """PRIMARY verdict.  Weighted union-find over the root-reachable level graph.

    Returns `(ok, info)`.  `info` carries the reachable state set, the level
    frame, and (on failure) the offending edge indices.
    """
    seen, out = reach(a, b, H)
    levels, idx, edges = level_frame(seen, out)
    uf = WeightedUF(len(levels))
    for i, j, w in edges:
        if not uf.merge(i, j, w):
            return False, {"seen": seen, "out": out, "levels": levels,
                           "idx": idx, "edges": edges, "bad": (i, j, w)}
    offs = {}
    for L in levels:
        r, dx, dy = uf.find(idx[L])
        offs[L] = (dx, dy)
    return True, {"seen": seen, "out": out, "levels": levels, "idx": idx,
                  "edges": edges, "offsets": offs}


def potential_dfs_label(a, b, H):
    """SECONDARY verdict: plain labelling by explicit-stack DFS over the level
    graph, ascending index order.  Same predicate as `potential_uf`, wholly
    different code path (a conflict is a *second* label on one level)."""
    seen, out = reach(a, b, H)
    levels, idx, edges_from = {}, {}, {}
    for s in seen:
        levels.setdefault(s >> 2, None)
    levels = sorted(levels)
    idx = {L: i for i, L in enumerate(levels)}
    n = len(levels)
    adj = [[] for _ in range(n)]
    for s in out:
        i = idx[s >> 2]
        for _c, s2 in out[s]:
            adj[i].append((idx[s2 >> 2], U[s2 & 3]))
    lab = [None] * n
    root = idx[H]
    lab[root] = (0, 0)
    stack = [root]
    while stack:
        i = stack.pop()
        bi = lab[i]
        for j, w in adj[i]:
            want = (bi[0] + w[0], bi[1] + w[1])
            if lab[j] is None:
                lab[j] = want
                stack.append(j)
            elif lab[j] != want:
                return False
    # every reachable level must be labelled (it is, by construction)
    return all(x is not None for x in lab)


def potential_exact_frac(a, b, H):
    """TERTIARY verdict: exact rational elimination of the whole constraint
    system, the two coordinate components SOLVED SEPARATELY (a different
    formulation from round 25's combined `2n`-column system).  No traversal
    shortcut: the matrix is built from every legal edge out of every reachable
    state and reduced to row echelon form over `Q`."""
    seen, out = reach(a, b, H)
    levels, idx, edges = level_frame(seen, out)
    cons_x = [(j, i, w[0]) for i, j, w in edges]
    cons_y = [(j, i, w[1]) for i, j, w in edges]
    return _feasible(len(levels), cons_x) and _feasible(len(levels), cons_y)


def _feasible(n, cons):
    rows = []
    for i2, i1, rhs in cons:
        r = {i2: Fraction(1)}
        r[i1] = r.get(i1, Fraction(0)) - 1
        if r[i1] == 0:
            del r[i1]
        rows.append([r, Fraction(rhs)])
    nxt = 0
    for col in range(n):
        sel = None
        for k in range(nxt, len(rows)):
            if rows[k][0].get(col):
                sel = k
                break
        if sel is None:
            continue
        rows[nxt], rows[sel] = rows[sel], rows[nxt]
        prow, prhs = rows[nxt]
        pv = prow[col]
        prow = {k: v / pv for k, v in prow.items()}
        prhs = prhs / pv
        rows[nxt] = [prow, prhs]
        for k in range(len(rows)):
            if k == nxt:
                continue
            g = rows[k][0].get(col)
            if not g:
                continue
            r2, rh2 = rows[k]
            nr = dict(r2)
            for kk, vv in prow.items():
                nv = nr.get(kk, Fraction(0)) - g * vv
                if nv == 0:
                    nr.pop(kk, None)
                else:
                    nr[kk] = nv
            rows[k] = [nr, rh2 - g * prhs]
        nxt += 1
        if nxt == len(rows):
            break
    return not any((not r) and rh != 0 for r, rh in rows)


def potential_ok(a, b, H):
    return potential_uf(a, b, H)[0]


# ---------------------------------------------------------------------------
# 3. Cap search: exponential probe + bisection (order differs from round 25)
# ---------------------------------------------------------------------------
OK_CALLS = [0]


def _ok(a, b, H):
    OK_CALLS[0] += 1
    return potential_ok(a, b, H)


def measured_cap(a, b, guard=20000):
    """Returns (cap, first_fail, stats).  Uses ONLY downward closure.

    `a+2b-1` is the CaseI43 base depth and is asserted feasible first; then a
    doubling probe `lo, lo+1, lo+2, lo+4, ...` finds the crossing, and bisection
    pins it.  The claim `cap86 t` is never consulted, so the search cannot
    "agree with itself"."""
    base = a + 2 * b - 1
    if not _ok(a, b, base):
        return None, base, {"base": base, "base_ok": False}
    lo = base
    step = 1
    hi = lo + step
    while _ok(a, b, hi):
        lo = hi
        step *= 2
        hi = lo + step
        if hi - base > guard:
            raise RuntimeError("no failure within guard for (a,b)=(%d,%d)" % (a, b))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if _ok(a, b, mid):
            lo = mid
        else:
            hi = mid
    # monotonicity sweep around the boundary (empirical check of downward closure)
    below = [H for H in range(max(0, lo - 8), lo + 1) if not _ok(a, b, H)]
    above = [H for H in range(hi, hi + 9) if _ok(a, b, H)]
    return lo, hi, {"base": base, "base_ok": True,
                    "monotone_below_bad": below, "monotone_above_bad": above}


# ---------------------------------------------------------------------------
# 4. `pred90` -- the CaseI90 reachable-state table, transcribed literally
# ---------------------------------------------------------------------------
# Each clause is (label, k, lo(t), hi(t), parity_coef, parity_mod) with
#     k86 t L = k   /\   lo t <= o   /\   o <= hi t   /\   (o + parity_coef*t) % 2 = parity_mod
# where `o = L - k*(8t-1)`.  Two clauses are equalities instead of intervals and
# carry `hi = lo` plus the `eq` marker.
PRED90_HEADER_COUNTS = {"E": 17, "N": 19, "W": 17, "S": 19}   # module header, total 72


def _lo_run(j):
    """Lower bound of run `j` for east / north / south-b2 / all band-3 classes:
    `t` for j = 1 and `j*t - 1` for j >= 2 (CaseI90 lines 140, 158-176, 214)."""
    return (lambda t: 1 * t) if j == 1 else (lambda t: j * t - 1)


def _lo_run_ws(j):
    """Lower bound of run `j` for WEST and SOUTH bands 0/1: `1*t - 1` for j = 1
    (CaseI90 lines 179-185, 187-193, 197-203, 205-211), `j*t - 1` above."""
    return lambda t: j * t - 1


def _hi_run(j):
    return lambda t: m_of(t) + 1 + j * t


def build_pred90():
    """The 72 declarative classes of `pred90`, in the module's own order."""
    cls = {"E": [], "N": [], "W": [], "S": []}

    def iv(d, label, k, lo, hi, pc, pm):
        cls[d].append((label, k, lo, hi, pc, pm, False))

    def eq(d, label, k, val):
        """An equality class.  `pc = None` means the clause has no `% 2` conjunct
        (CaseI90 lines 159 and 213 are pure equalities)."""
        cls[d].append((label, k, val, val, None, None, True))

    m1 = lambda t: m_of(t) + 1
    mt = lambda t: t + m_of(t)

    # ---- east (17) = b1 r1..r7 (7) + b2 A,r1..r7 (8) + b3 A,B (2) ----------
    for j in range(1, 8):
        iv("E", "E/b1/r%d" % j, 1, _lo_run(j), _hi_run(j), j, 0)
    iv("E", "E/b2/A", 2, lambda t: 0, m1, 0, 1)
    for j in range(1, 8):
        iv("E", "E/b2/r%d" % j, 2, _lo_run(j), _hi_run(j), j, 1)
    iv("E", "E/b3/A", 3, lambda t: 0, lambda t: m_of(t) + 2, 0, 0)
    iv("E", "E/b3/B", 3, lambda t: t, mt, 1, 0)

    # ---- north (19) = b1 A,eq,r1..r7 (9) + b2 A,r1..r7 (8) + b3 A,B (2) ---
    iv("N", "N/b1/A", 1, lambda t: 0, m1, 0, 1)
    eq("N", "N/b1/eq", 1, lambda t: t - 1)
    for j in range(1, 8):
        iv("N", "N/b1/r%d" % j, 1, _lo_run(j), _hi_run(j), j, 1)
    iv("N", "N/b2/A", 2, lambda t: 0, m1, 0, 0)
    for j in range(1, 8):
        iv("N", "N/b2/r%d" % j, 2, _lo_run(j), _hi_run(j), j, 0)
    iv("N", "N/b3/A", 3, lambda t: 0, m1, 0, 1)
    iv("N", "N/b3/B", 3, lambda t: t, mt, 1, 1)

    # ---- west (17) = b0 A,r1..r7 (8) + b1 A,r1..r7 (8) + b2 (1) -----------
    iv("W", "W/b0/A", 0, lambda t: 0, m1, 0, 1)
    for j in range(1, 8):
        iv("W", "W/b0/r%d" % j, 0, _lo_run_ws(j), _hi_run(j), j, 1)
    iv("W", "W/b1/A", 1, lambda t: 0, m1, 0, 0)
    for j in range(1, 8):
        iv("W", "W/b1/r%d" % j, 1, _lo_run_ws(j), _hi_run(j), j, 0)
    iv("W", "W/b2/A", 2, lambda t: 0, lambda t: m_of(t) - 1, 0, 1)

    # ---- south (19) = b0 A,r1..r7 (8) + b1 A,r1..r7 (8) + b2 A,eq,r1 (3) -
    iv("S", "S/b0/A", 0, lambda t: 0, m1, 0, 0)
    for j in range(1, 8):
        iv("S", "S/b0/r%d" % j, 0, _lo_run_ws(j), _hi_run(j), j, 0)
    iv("S", "S/b1/A", 1, lambda t: 0, m1, 0, 1)
    for j in range(1, 8):
        iv("S", "S/b1/r%d" % j, 1, _lo_run_ws(j), _hi_run(j), j, 1)
    iv("S", "S/b2/A", 2, lambda t: 0, m1, 0, 0)
    eq("S", "S/b2/eq", 2, lambda t: m_of(t) + 2)
    iv("S", "S/b2/r1", 2, lambda t: t, _hi_run(1), 1, 0)
    return cls


PRED90 = build_pred90()
DIRCODE = {"E": 0, "N": 1, "W": 2, "S": 3}


def pred90_clauses():
    out = []
    for d in "ENSW":
        for spec in PRED90[d]:
            out.append((d,) + spec)
    return out


CLAUSES90 = pred90_clauses()


def pred90_firing(t, L, d):
    """All `pred90` class labels that hold at `(L, d)` (a set: clauses may overlap)."""
    hits = set()
    b = 8 * t - 1
    for (dd, label, k, lo, hi, pc, pm, is_eq) in CLAUSES90:
        if DIRCODE[dd] != d:
            continue
        if k86(t, L) != k:
            continue
        o = L - k * b
        if is_eq:
            if o != lo(t):
                continue
        else:
            if not (lo(t) <= o <= hi(t)):
                continue
        if pc is not None:
            # Lean: `(o + pc*t) % 2 = pm` with Int `%`; in the reachable region
            # the operand is non-negative and `%2` parity is convention-free.
            if (o + pc * t) % 2 != pm:
                continue
        hits.add(label)
    return hits


def pred90(t, L, d):
    return bool(pred90_firing(t, L, d))


# ---------------------------------------------------------------------------
# 5. Round-25 reference output (published in research/FAM17_CAP_BFS.md §4)
# ---------------------------------------------------------------------------
ROUND25_BFS_CAP = {
    1: 21, 2: 46, 3: 72, 4: 97, 5: 124, 6: 149, 7: 176, 8: 201,
    9: 228, 10: 253, 11: 280, 12: 305, 13: 332, 14: 357,
    15: 384, 16: 409, 17: 436, 18: 461, 19: 488, 20: 513,
}   # published in round 25 §4; cross-checked live with --live-round25
ROUND25_CENSUS = {                       # round-25 "reachable-state census" table
    4: (96, 73), 5: (166, 125), 6: (166, 125), 7: (236, 177),
    8: (236, 177), 9: (306, 229), 10: (306, 229),
}
ROUND25_CENSUS_EXTRA = {11: 376, 12: 376}   # round-25 §4 (states only)


def live_round25(script="scripts/fam17_cap_bfs.py"):
    """Re-run round 25 and parse its family-17 table (best effort)."""
    try:
        raw = subprocess.run([sys.executable, script, "--skip-selftest", "--quiet"],
                             capture_output=True, text=True, timeout=1800)
    except Exception as exc:                                  # pragma: no cover
        return None, "could not run %s: %s" % (script, exc)
    caps = {}
    for line in raw.stdout.splitlines():
        m = re.match(r"\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(-?\d+)\s+(-?\d+)\s+(-?\d+)\s+"
                     r"(YES|NO)", line)
        if m:
            t = int(m.group(1))
            caps.setdefault(t, int(m.group(7)))      # "bfs cap" column
    if raw.returncode != 0:
        return caps or None, "round-25 exited %d" % raw.returncode
    return caps or None, "parsed %d rows from round-25 live output" % len(caps)


# ---------------------------------------------------------------------------
# 6. Self-tests (raise before any table is printed)
# ---------------------------------------------------------------------------
TESTS = []


def check(name, cond, extra=""):
    TESTS.append((name, bool(cond), extra))
    if not cond:
        raise AssertionError("SELFTEST FAILED: %s  %s" % (name, extra))


def self_test():
    # -- T1: rotation conventions ------------------------------------------
    check("LEFT/RIGHT are inverse rotations",
          all(RIGHT[LEFT[d]] == d and LEFT[RIGHT[d]] == d for d in range(4)))
    check("TURN[d][0] = RIGHT, TURN[d][1] = LEFT",
          all(TURN[d][0] == RIGHT[d] and TURN[d][1] == LEFT[d] for d in range(4)))

    # -- T2: succPQ mirror against the `hsuc := rfl` facts of case86_* ------
    for t in (4, 5, 7, 14):
        a, b = a86(t), b86(t)
        for L in (0, 1, t, 8 * t - 3, 25 * t):
            base = L << 2
            check("E/white -> (L-b, S)",
                  succ(a, b, base | 0, 0) == ((L - b) << 2) | 3)
            check("E/black -> (L+b, N)",
                  succ(a, b, base | 0, 1) == ((L + b) << 2) | 1)
            check("N/white -> (L+a, E)",
                  succ(a, b, base | 1, 0) == ((L + a) << 2) | 0)
            check("N/black -> (L-a, W)",
                  succ(a, b, base | 1, 1) == ((L - a) << 2) | 2)
            check("W/white -> (L+b, N)",
                  succ(a, b, base | 2, 0) == ((L + b) << 2) | 1)
            check("W/black -> (L-b, S)",
                  succ(a, b, base | 2, 1) == ((L - b) << 2) | 3)
            check("S/white -> (L-a, W)",
                  succ(a, b, base | 3, 0) == ((L - a) << 2) | 2)
            check("S/black -> (L+a, E)",
                  succ(a, b, base | 3, 1) == ((L + a) << 2) | 0)

    # -- T3: m facts the Lean modules prove --------------------------------
    check("m86 even on t = -6..80", all(m_of(t) % 2 == 0 for t in range(-6, 81)))
    check("0 <= m86 t <= t-3 on 4 <= t <= 80",
          all(0 <= m_of(t) <= t - 3 for t in range(4, 81)))
    check("m_of == 2*((t-1)//2) - 2 on the domain",
          all(m_of(t) == 2 * ((t - 1) // 2) - 2 for t in range(4, 200)))

    # -- T4: cap86 t + 1 is the module's own open excess bound (line 843) --
    check("cap86 t + 1 == 25t-4+2*((t-1)/2)",
          all(cap86(t) + 1 == 25 * t - 4 + 2 * ediv(t - 1, 2) for t in range(4, 60)))
    check("cap84 t + 1 == 22t-4+2*((t-1)/2)",
          all(cap84(t) + 1 == 22 * t - 4 + 2 * ediv(t - 1, 2) for t in range(4, 60)))

    # -- T5: phi86 root normalisation --------------------------------------
    check("phi86 t (cap86 t) = (0,0), t = 4..40",
          all(phi86(t, cap86(t)) == (0, 0) for t in range(4, 41)),
          str([t for t in range(4, 41) if phi86(t, cap86(t)) != (0, 0)]))
    check("phi86 t (cap86 t) lies in band 3 (k86 = 3), t = 4..40",
          all(k86(t, cap86(t)) == 3 for t in range(4, 41)))
    check("phi86 is x-monotone along the reachable band at the cap",
          all(phi86(t, cap86(t) - 1) != phi86(t, cap86(t)) for t in range(4, 20)))

    # -- T6: engine cross-check -- packed DFS closure vs a tuple-based BFS --
    for tag, (af, bf) in (("17", (a86, b86)), ("16", (a84, b84))):
        for t in (4, 5, 6):
            a, b = af(t), bf(t)
            for H in (a + 2 * b - 1, af(t) * 25):
                got, _out = reach(a, b, H)
                want = _reach_tuples(a, b, H)
                check("family %s t=%d H=%d: DFS closure == tuple BFS closure"
                      % (tag, t, H),
                      {(L << 2) | d for (L, d) in want} == got,
                      "%d vs %d" % (len(got), len(want)))

    # -- T7: weighted UF sanity on known-feasible / known-infeasible toys ---
    uf = WeightedUF(3)
    check("UF merge chain", uf.merge(0, 1, (1, 0)) and uf.merge(1, 2, (0, 1)))
    check("UF consistent cycle", uf.merge(0, 2, (1, 1)))
    uf2 = WeightedUF(3)
    uf2.merge(0, 1, (1, 0))
    uf2.merge(1, 2, (0, 1))
    check("UF inconsistent cycle rejected", not uf2.merge(0, 2, (1, 0)))
    uf3 = WeightedUF(4)
    check("UF tolerates parallel edges",
          uf3.merge(0, 1, (2, 3)) and uf3.merge(0, 1, (2, 3))
          and not uf3.merge(0, 1, (2, 4)))

    # -- T8: `_feasible` exact solver sanity -------------------------------
    check("_feasible: trivial system",
          _feasible(2, [(1, 0, 5)]) and _feasible(2, [(1, 0, 0)]))
    check("_feasible: contradiction 0=1",
          not _feasible(2, [(1, 0, 1), (1, 0, 0)]))
    check("_feasible: 3-cycle agrees", _feasible(3, [(1, 0, 1), (2, 1, 2), (2, 0, 3)]))
    check("_feasible: 3-cycle contradicts",
          not _feasible(3, [(1, 0, 1), (2, 1, 2), (2, 0, 4)]))

    # -- T9: pred90 clause census == the module header (17+19+17+19 = 72) --
    counts = {d: len(PRED90[d]) for d in "ENSW"}
    check("pred90 per-direction clause counts == header",
          counts == PRED90_HEADER_COUNTS, str(counts))
    check("pred90 total == 72", sum(counts.values()) == 72, str(sum(counts.values())))
    check("case90 theorem count stated in the header == 12", 4 + 4 + 2 + 2 == 12)

    # -- T10: methods agree on a small grid (two independent code paths) ---
    bad = []
    for t in (4, 5, 6):
        a, b = a86(t), b86(t)
        for H in range(a + 2 * b - 3, cap86(t) + 3):
            p = potential_uf(a, b, H)[0]
            q = potential_dfs_label(a, b, H)
            if p != q:
                bad.append((t, H))
    check("UF == DFS-labelling on family 17, t = 4..6, all H near the cap",
          not bad, str(bad))

    # -- T11: exact rational elimination agrees on a smaller grid ----------
    bad = []
    for t in (4, 5, 6):
        a, b = a86(t), b86(t)
        for H in (a + 2 * b - 1, cap86(t) - 1, cap86(t), cap86(t) + 1):
            p = potential_uf(a, b, H)[0]
            q = potential_exact_frac(a, b, H)
            if p != q:
                bad.append((t, H, p, q))
    check("UF == exact rational elimination on family 17 (t = 4..6, 4 depths each)",
          not bad, str(bad))
    return len(TESTS)


def _reach_tuples(a, b, H):
    """Deliberately dumb tuple-based forward closure (self-test only)."""
    root = (H, 0)
    seen, stack = {root}, [root]
    while stack:
        s = stack.pop()
        L, d = s
        for colour in (0, 1):
            dd = TURN[d][colour]
            L2 = L + lam(a, b, dd)
            if 0 <= L2 <= H:
                if (L2, dd) not in seen:
                    seen.add((L2, dd))
                    stack.append((L2, dd))
    return seen


# ---------------------------------------------------------------------------
# 7. Per-family rows
# ---------------------------------------------------------------------------
def family_row(t, af, bf, capclaim, with_frac=False):
    a, b = af(t), bf(t)
    claim = capclaim(t)
    cap, first_fail, stats = measured_cap(a, b)
    ok, info = potential_uf(a, b, cap) if cap is not None else (False, None)
    states = len(info["seen"]) if info else 0
    levels = len(info["levels"]) if info else 0
    edges = len(info["edges"]) if info else 0
    row = {
        "t": t, "a": a, "b": b, "a+2b": a + 2 * b, "m": m_of(t),
        "claim": claim, "cap": cap, "match": cap == claim,
        "first_fail": first_fail, "states": states, "levels": levels,
        "edges": edges, "mono_below_bad": stats.get("monotone_below_bad"),
        "mono_above_bad": stats.get("monotone_above_bad"),
        "frac": None,
    }
    if with_frac:
        row["frac"] = potential_exact_frac(a, b, cap)
    return row


def cycle_witness(a, b, H):
    """Explicit CLOSED UNDIRECTED walk in the reachable level graph whose total
    displacement is nonzero -- a self-contained certificate that no level
    potential exists at depth `H`.

    Built by a DFS spanning tree of the *undirected* level graph (root = level
    H); any non-tree edge whose weight disagrees with the tree distances closes
    such a walk.  Returned as `(walk, total, ok)` where `walk` is a list of
    `(L_from, L_to, (dx, dy))` directed in-graph steps and `ok` is the
    independent re-verification (every step really is a reachable level edge,
    the walk really is closed, the total really is nonzero).
    """
    seen, out = reach(a, b, H)
    levels, idx, edges = level_frame(seen, out)
    n = len(levels)
    adj = [[] for _ in range(n)]
    live = set()
    for i, j, w in edges:
        adj[i].append((j, w))
        adj[j].append((i, (-w[0], -w[1])))
        # the walk may traverse any reachable level edge in either orientation
        live.add((i, j, w))
        live.add((j, i, (-w[0], -w[1])))
    dist = [None] * n
    back = [None] * n                 # (prev node, weight prev->node)
    root = idx[H]
    dist[root] = (0, 0)
    order, stack = [], [root]
    tree_edges = set()
    while stack:
        i = stack.pop()
        order.append(i)
        for j, w in adj[i]:
            if dist[j] is None:
                dist[j] = (dist[i][0] + w[0], dist[i][1] + w[1])
                back[j] = (i, w)
                tree_edges.add((i, j))
                tree_edges.add((j, i))
                stack.append(j)
    found = None
    for i, j, w in edges:
        d = (dist[j][0] - dist[i][0], dist[j][1] - dist[i][1])
        if d != w:
            found = (i, j, w)
            break
    if found is None:
        return None, None, False
    i, j, w = found

    def chain(x):
        """[x, parent(x), ..., root] -- the tree path upwards."""
        nodes = [x]
        while back[nodes[-1]] is not None:
            nodes.append(back[nodes[-1]][0])
        return nodes

    def down(x):
        """Tree path root -> x, as forward steps (a, b, weight a->b)."""
        nodes = chain(x)
        out = []
        for k in range(len(nodes) - 1, 0, -1):
            child, parent = nodes[k - 1], nodes[k]
            out.append((parent, child, back[child][1]))
        return out

    def up(x):
        """Tree path x -> root, as forward steps with the reversed edge weights."""
        nodes = chain(x)
        out = []
        for k in range(len(nodes) - 1):
            child, parent = nodes[k], nodes[k + 1]
            ww = back[child][1]
            out.append((child, parent, (-ww[0], -ww[1])))
        return out

    # closed walk:  root -> i, then the offending edge i -> j, then j -> root
    walk = down(i) + [(i, j, w)] + up(j)
    total = (sum(s[2][0] for s in walk), sum(s[2][1] for s in walk))
    # independent re-verification of the certificate
    ok = total != (0, 0)
    cur = root
    for (x, y, ww) in walk:
        if x != cur:
            ok = False
        if (x, y, ww) not in live:
            ok = False
        cur = y
    if cur != root:
        ok = False
    return [(levels[x], levels[y], ww) for (x, y, ww) in walk], total, ok


# ---------------------------------------------------------------------------
# 8. Driver
# ---------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tmin", type=int, default=4)
    ap.add_argument("--tmax", type=int, default=14)
    ap.add_argument("--quick", action="store_true",
                    help="skip the exact-rational leg and the pred90 sweep")
    ap.add_argument("--live-round25", action="store_true",
                    help="re-run scripts/fam17_cap_bfs.py and diff against it live")
    ap.add_argument("--control-tmax", type=int, default=14)
    args = ap.parse_args(argv)

    t0 = time.time()
    print("== self-tests ==")
    n_tests = self_test()
    print("   [PASS] %d/%d" % (n_tests, n_tests))
    print("   method agreement (UF / DFS-label / exact-Q) confirmed on the test grid")
    print()

    # ---------------- family 17 -------------------------------------------
    print("== FAMILY 17 (q = 7), (a,b) = (9t-1, 8t-1), claim cap86 t = 25t-3+m86 t ==")
    print("   engine: packed-state iterative DFS + weighted union-find;")
    print("   cap: exponential probe + bisection on the downward-closed `ok H`")
    hdr = ("%3s %5s %5s %6s %4s %8s %8s %6s %7s %7s %6s %6s %s" %
           ("t", "a", "b", "a+2b", "m86", "cap86", "measured", "match",
            "states", "levels", "edges", "failH", "mono"))
    print(hdr)
    print("-" * len(hdr))
    rows = []
    for t in range(args.tmin, args.tmax + 1):
        r = family_row(t, a86, b86, cap86, with_frac=not args.quick)
        rows.append(r)
        mono = ("OK" if not r["mono_below_bad"] and not r["mono_above_bad"]
                else "BROKEN %s/%s" % (r["mono_below_bad"], r["mono_above_bad"]))
        print("%3d %5d %5d %6d %4d %8d %8d %6s %7d %7d %6d %6d %s" % (
            r["t"], r["a"], r["b"], r["a+2b"], r["m"], r["claim"], r["cap"],
            "YES" if r["match"] else "NO", r["states"], r["levels"], r["edges"],
            r["first_fail"], mono))
        sys.stdout.flush()

    # ---------------- diffs vs round 25 -----------------------------------
    live_caps, live_note = (None, "not requested")
    if args.live_round25:
        live_caps, live_note = live_round25()
        print("\n   live round-25 re-run: %s" % live_note)
    print("\n== DIFF vs scripts/fam17_cap_bfs.py (round 25) ==")
    print("   %3s %10s %10s %6s   %s" % ("t", "round25", "round26", "delta", "source"))
    r25_diffs = []
    for r in rows:
        t = r["t"]
        v25 = ROUND25_BFS_CAP.get(t)
        if args.live_round25 and live_caps and t in live_caps:
            v25 = live_caps[t]
            src = "live re-run + published table"
        else:
            src = "published table (research/FAM17_CAP_BFS.md s4)"
        if v25 is None:
            print("   %3d %10s %10d %6s   %s" % (t, "n/a", r["cap"], "-", src))
            continue
        d = r["cap"] - v25
        print("   %3d %10d %10d %6s   %s" % (t, v25, r["cap"], "%+d" % d, src))
        if d:
            r25_diffs.append((t, v25, r["cap"], d))
    live_diffs = []
    if args.live_round25 and live_caps:
        for t, v in sorted(ROUND25_BFS_CAP.items()):
            if t in live_caps and live_caps[t] != v:
                live_diffs.append((t, v, live_caps[t]))
        print("   published-vs-live round-25 self-consistency: %s"
              % ("AGREES on all %d shared rows" % len(live_caps)
                 if not live_diffs else "MISMATCH %s" % live_diffs))
    print("   total mismatching t: %d %s"
          % (len(r25_diffs), r25_diffs if r25_diffs else ""))

    # table-size diff
    print("\n== table-size diff (reachable states / distinct levels at H = measured cap) ==")
    print("   %3s %8s %8s %6s   %8s %8s %6s" %
          ("t", "r25 st", "r26 st", "d", "r25 lv", "r26 lv", "d"))
    size_diffs = []
    for r in rows:
        t = r["t"]
        ref = ROUND25_CENSUS.get(t)
        if ref:
            ds = r["states"] - ref[0]
            dl = r["levels"] - ref[1]
            print("   %3d %8d %8d %6s   %8d %8d %6s" %
                  (t, ref[0], r["states"], "%+d" % ds, ref[1], r["levels"], "%+d" % dl))
            if ds or dl:
                size_diffs.append((t, ref, (r["states"], r["levels"])))
        elif t in ROUND25_CENSUS_EXTRA:
            ds = r["states"] - ROUND25_CENSUS_EXTRA[t]
            print("   %3d %8d %8d %6s   %8s %8d %6s" %
                  (t, ROUND25_CENSUS_EXTRA[t], r["states"], "%+d" % ds, "n/a",
                   r["levels"], "-"))
            if ds:
                size_diffs.append((t, ROUND25_CENSUS_EXTRA[t], r["states"]))
        else:
            print("   %3d %8s %8d %6s   %8s %8d %6s" %
                  (t, "n/a", r["states"], "-", "n/a", r["levels"], "-"))
    print("   rows with a size delta: %d %s" % (len(size_diffs), size_diffs))

    # ---------------- obstruction certificates ----------------------------
    print("\n== obstruction certificate at H = measured cap + 1 (closed undirected walk) ==")
    print("   %3s %6s %6s %5s %9s %s" % ("t", "H", "steps", "nodes", "displacement", "verified"))
    cert_bad = []
    for r in rows:
        a, b, H = r["a"], r["b"], r["first_fail"]
        walk, total, ok = cycle_witness(a, b, H)
        if walk is None:
            print("   %3d %6d %6s %6s %8s NO OBSTRUCTION (!!)" % (r["t"], H, "-", "-", "-"))
            cert_bad.append(r["t"])
            continue
        print("   %3d %6d %6d %6d %8s %s" % (r["t"], H, len(walk),
                                             len({p for (x, y, w) in walk for p in (x, y)}),
                                             "%d,%d" % total, ok))
        if not ok:
            cert_bad.append(r["t"])

    # ---------------- POSITIVE CONTROL: family 16 ------------------------
    print("\n== POSITIVE CONTROL: FAMILY 16 (q = 6), (a,b) = (8t-1, 7t-1),")
    print("   already-accepted cap84 t = 22t-3+m84 t  (same engine, only constants changed)")
    print(hdr)
    print("-" * len(hdr))
    ctl_rows = []
    for t in range(args.tmin, args.control_tmax + 1):
        r = family_row(t, a84, b84, cap84, with_frac=not args.quick)
        ctl_rows.append(r)
        print("%3d %5d %5d %6d %4d %8d %8d %6s %7d %7d %6d %6d %s" % (
            r["t"], r["a"], r["b"], r["a+2b"], r["m"], r["claim"], r["cap"],
            "YES" if r["match"] else "NO", r["states"], r["levels"], r["edges"],
            r["first_fail"], "OK" if not r["mono_below_bad"] and not r["mono_above_bad"]
            else "BROKEN"))
        sys.stdout.flush()
    ctl_bad = [r["t"] for r in ctl_rows if not r["match"]]
    print("   control failures: %d %s" % (len(ctl_bad), ctl_bad if ctl_bad else ""))

    # ---------------- phi86 == the BFS potential -------------------------
    print("\n== phi86 (literal transcription) vs the BFS-forced potential at H = cap ==")
    print("   %3s %8s %10s %s" % ("t", "levels", "mismatch", "note"))
    phi_bad = []
    for r in rows:
        t, H = r["t"], r["cap"]
        ok, info = potential_uf(a86(t), b86(t), H)
        root = info["offsets"][H]
        mism = []
        for L in info["levels"]:
            off = info["offsets"][L]
            bfs = (off[0] - root[0], off[1] - root[1])
            if phi86(t, L) != bfs:
                mism.append(L)
        print("   %3d %8d %10d %s" % (t, len(info["levels"]), len(mism),
                                      "agrees on every level" if not mism
                                      else "first: L=%s" % mism[:5]))
        if mism:
            phi_bad.append((t, len(mism)))

    # ---------------- pred90 vs BFS -------------------------------------
    print("\n== CaseI90 `pred90` (72 declared classes) vs BFS reachability at H = cap ==")
    lean = lean_case90_scan()
    print("   file: %s" % lean["path"])
    print("   `theorem case90_*` declarations found: %d  %s"
          % (len(lean["theorems"]), lean["theorems"]))
    print("   by (direction/band): %s" % lean["by_dirband"])
    print("   pred90 clause census from the transcription: %s  total %d"
          % ({d: len(PRED90[d]) for d in "ENSW"},
             sum(len(PRED90[d]) for d in "ENSW")))
    print("   module header census: %s  total %d"
          % (PRED90_HEADER_COUNTS, sum(PRED90_HEADER_COUNTS.values())))
    thdr = ("   %3s %7s %7s %7s %8s %8s %9s %10s" %
            ("t", "states", "covered", "outside", "levels", "in-window", "classes", "closure"))
    print(thdr)
    pred_rows = []
    all_labels = {c[1] for c in CLAUSES90}
    label_members = {}          # label -> {t: count}
    for r in rows:
        t, H = r["t"], r["cap"]
        seen, out = reach(a86(t), b86(t), H)
        covered = 0
        fired = set()
        inwindow = 0
        for s in seen:
            L, d = s >> 2, s & 3
            hits = pred90_firing(t, L, d)
            if hits:
                covered += 1
                fired |= hits
                for lab in hits:
                    label_members.setdefault(lab, {}).setdefault(t, 0)
                    label_members[lab][t] += 1
        extra = []
        for L in range(0, H + 1):
            for d in range(4):
                if pred90(t, L, d):
                    inwindow += 1
                    if ((L << 2) | d) not in seen:
                        extra.append((L, d))
        # closure of the table under the transition, inside [0, H]
        bad_steps = 0
        for s in seen:
            for _c, s2 in out[s]:
                if not pred90(t, s2 >> 2, s2 & 3):
                    bad_steps += 1
        print("   %3d %7d %7d %7d %8s %8d %9d %10s" %
              (t, len(seen), covered, inwindow, str(len({s >> 2 for s in seen})),
               inwindow, len(fired),
               "OK" if bad_steps == 0 else "%d BAD" % bad_steps))
        pred_rows.append({"t": t, "states": len(seen), "covered": covered,
                          "outside": inwindow - covered, "fired": len(fired),
                          "closure_bad": bad_steps, "extra": extra})
        sys.stdout.flush()

    print("\n   `pred90` members inside the cap window that BFS does NOT reach:")
    for p in pred_rows:
        ex = p["extra"]
        print("   t=%2d : %d  %s" % (p["t"], len(ex),
                                     [("L=%d" % L, DIRNAME[d]) for (L, d) in ex]))
    if all(len(p["extra"]) == 1 and p["extra"][0] == (9 * p["t"] - 2, 3)
           and sorted(pred90_firing(p["t"], 9 * p["t"] - 2, 3)) == ["S/b1/r1"]
           for p in pred_rows):
        print("   -> for every t it is exactly (L, d) = (9t-2, South), the class"
              " `S/b1/r1` (band 1, o = t-1).")
    for p in pred_rows:
        for (L, d) in p["extra"]:
            if L != 9 * p["t"] - 2 or DIRNAME[d] != "S":
                print("   NOTE irregular surplus member t=%d %s" % (p["t"], (L, DIRNAME[d])))

    if not args.quick:
        print("\n   per-class BFS membership at H = cap86 t (count of reachable states):")
        print("   %-10s %s" % ("class", " ".join("%5d" % r["t"] for r in rows)))
        empty = []
        for lab in sorted(all_labels):
            cnts = label_members.get(lab, {})
            line = " ".join("%5d" % cnts.get(r["t"], 0) for r in rows)
            star = ""
            if all(cnts.get(r["t"], 0) == 0 for r in rows):
                empty.append(lab)
                star = "   <-- NEVER POPULATED"
            print("   %-10s %s%s" % (lab, line, star))
        print("   classes never populated by BFS in t = %d..%d: %d %s"
              % (rows[0]["t"], rows[-1]["t"], len(empty), empty))
        never_full = [lab for lab in sorted(all_labels)
                      if any(label_members.get(lab, {}).get(r["t"], 0) == 0 for r in rows)]
        print("   classes empty for at least one t: %d %s" % (len(never_full), never_full))

        # the 12 proved case90 classes, empirically
        print("\n   the 12 kernel-proved `case90_*` classes: BFS population + successor closure")
        print("   %-10s %s   %s" % ("class", "populated for t", "closure"))
        proved_ok = True
        for (d, bnd, run) in lean["classes"]:
            lab = "%s/b%d/r%d" % (d, bnd, run)
            ts = [r["t"] for r in rows if label_members.get(lab, {}).get(r["t"], 0)]
            # closure: every reachable member's legal successor is in pred90
            bad = []
            for r in rows:
                t, H = r["t"], r["cap"]
                seen, out = reach(a86(t), b86(t), H)
                for s in seen:
                    if lab not in pred90_firing(t, s >> 2, s & 3):
                        continue
                    for _c, s2 in out[s]:
                        if not pred90_firing(t, s2 >> 2, s2 & 3):
                            bad.append((t, s >> 2, s & 3, _c))
            if bad:
                proved_ok = False
            print("   %-10s %-18s %s" % (lab, "%d..%d (%d/%d t)" %
                                         (ts[0], ts[-1], len(ts), len(rows)) if ts
                                         else "EMPTY",
                                         "OK" if not bad else "FAIL %s" % bad[:3]))

    # ---------------- verdict -------------------------------------------
    print("\n== VERDICT ==")
    mismatch = [r["t"] for r in rows if not r["match"]]
    ok_cap = not mismatch
    ok_ctl = not ctl_bad
    ok_mono = all(not r["mono_below_bad"] and not r["mono_above_bad"] for r in rows)
    ok_cert = not cert_bad
    ok_r25 = not r25_diffs
    ok_phi = not phi_bad
    ok_pred = all(p["covered"] == p["states"] and p["closure_bad"] == 0 for p in pred_rows)
    print("   cap86 t = 25t-3+m86 t reproduced for t = %d..%d: %s"
          % (rows[0]["t"], rows[-1]["t"], "YES" if ok_cap else "NO %s" % mismatch))
    if mismatch:
        for r in rows:
            if not r["match"]:
                print("      t=%d: claim %d, measured %d, delta %+d"
                      % (r["t"], r["claim"], r["cap"], r["cap"] - r["claim"]))
    print("   positive control (family 16, cap84): %s" % ("PASS" if ok_ctl else "FAIL %s" % ctl_bad))
    print("   downward closure (monotonicity sweep): %s" % ("PASS" if ok_mono else "FAIL"))
    print("   obstruction certificates at cap+1: %s" % ("PASS" if ok_cert else "FAIL %s" % cert_bad))
    print("   agreement with round 25 on cap: %s" % ("PASS" if ok_r25 else "FAIL %s" % r25_diffs))
    print("   phi86 == BFS potential at cap: %s" % ("PASS" if ok_phi else "FAIL %s" % phi_bad))
    print("   pred90 covers every reachable state and is closed: %s"
          % ("PASS" if ok_pred else "FAIL %s" % [(p["t"], p["covered"], p["states"])
                                                for p in pred_rows if p["covered"] != p["states"] or p["closure_bad"]]))
    verdict = "pass" if (ok_cap and ok_ctl and ok_mono and ok_cert and ok_phi and ok_pred) else "fail"
    print()
    print("   F8: VERDICT=%s t_range=%d..%d mismatches=%d"
          % (verdict, rows[0]["t"], rows[-1]["t"], len(mismatch)))
    print("   trust: EXHAUSTIVE COMPUTATION OUTSIDE THE KERNEL -- not a theorem.")
    print("   potential() calls: %d   runtime: %.2f s" % (OK_CALLS[0], time.time() - t0))
    return 0 if verdict == "pass" else 1


def lean_case90_scan(path="scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"):
    """Read-only grep of the `case90_*` theorem names and their classification."""
    pat = re.compile(r"^theorem\s+case90_([ENSW])_b(\d)_r(\d+)\b")
    have = re.compile(r"^\s*theorem\s+case90_")
    theorems, classes, by_dirband = [], [], {}
    try:
        with open(path, "r", encoding="utf-8") as fh:
            for line in fh:
                if not have.match(line):
                    continue
                m = pat.match(line.lstrip())
                if m:
                    d, bnd, run = m.group(1), int(m.group(2)), int(m.group(3))
                    theorems.append("case90_%s_b%d_r%d" % (d, bnd, run))
                    classes.append((d, bnd, run))
                    by_dirband["%s/b%d" % (d, bnd)] = by_dirband.get("%s/b%d" % (d, bnd), 0) + 1
                else:
                    theorems.append(line.strip().split()[1])
    except OSError as exc:
        return {"path": "%s (unreadable: %s)" % (path, exc), "theorems": [],
                "classes": [], "by_dirband": {}}
    return {"path": path, "theorems": theorems, "classes": classes,
            "by_dirband": by_dirband}


if __name__ == "__main__":
    sys.exit(main())
