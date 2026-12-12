#!/usr/bin/env python3
r"""fam17_cap_bfs.py -- Round 25, lane F8 (probe lane): machine check of the
coefficient `cap86 t = 25*t - 3 + m86 t` for the SEVENTEENTH Case I family
(q = 7, `(a, b) = (9t-1, 8t-1)`), before 52 Lean classes are built on it.

TARGET MODULE (read only, never modified, never compiled here)
    scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean

CLAIM UNDER TEST
    cap86 t = 25*t - 3 + m86 t,   m86 t = 2*((t-1)/2) - 2,   t >= 4
    is the *depth cap* of the Round-78 staircase potential `phi86`, i.e. the
    largest window depth H such that the depth-H reachable level-walk graph of
    the family still admits an exact point potential.  (The Lean module states
    `cap86` but never derives it; the Lead's round-24 note records that no
    family-17 BFS scan exists in any round-24 log.)

WHAT A "DEPTH CAP" IS, PRECISELY
    Model (Structural29.Structural29.lvl / Structural34Q1.succPQ):
      * drift v = (b, -a);  level form  lvl a b (x,y) = a*x + b*y  (lvl v = 0);
      * a state is `(L, d)`: `L` = level above the window floor, `d` a heading;
        level steps  lam(E)=+a, lam(N)=+b, lam(W)=-a, lam(S)=-b;
        colour `c` (False = white -> turn right, True = black -> turn left)
        gives the successor `(L + lam (turn c d), turn c d)`;
      * the depth-H graph is the forward closure from the root `(H, East)` of
        the states with `0 <= L <= H`.
    A potential at depth H is a map `Psi: level -> Z x Z` with
        Psi(L') = Psi(L) + u(d')      for every reachable `(L,d)`, colour `c`,
                                      legal successor `(L', d')`,
    where `u(E)=(1,0), u(N)=(0,1), u(W)=(-1,0), u(S)=(0,-1)`
    (Structural34Q1.u34).  This is verbatim the potential half of the OPEN Lean
    statement `caseI86_step_open`, whose conclusion is
        `phi86 t (succPQ ...).1 = addPoint (phi86 t L) (u34 (turn c d))`
    -- note `phi86` depends on the LEVEL ONLY, so `Psi` above is the right
    object.  Existence is downward closed in H (a potential at depth F kills
    every depth H <= F, by restriction), so the depth cap
        cap(A,B) = max{ H : depth-H graph admits an exact point potential }
    is a well-defined threshold, and `H >= cap(A,B) + 1` is what
    `no_drift_of_potential` would then supply.

TWO CONVENTIONS THAT LOOK ALIKE AND ARE NOT (this is the trap)
    (D) DIRECTED, from the root `(H, East)` over the only levels that are
        *reachable* there -- the quantifier structure of `caseI86_step_open`
        (`pred86`-labelled states) and of `caseI82_q5_certificate.point_potential`
        and `case1_excess_probe.point_potential`.
    (U) UNDIRECTED, over every level pair in the window, i.e. "every cycle of
        the window graph has zero displacement".
    (U) is STRICTLY STRONGER and gives a SMALLER threshold.  Family 16's
    already-accepted `cap84 t = 22t-3+m84 t` holds only under (D).  That is
    exactly what the positive control below discriminates: the control is a
    real control, not a rubber stamp.  This script therefore uses (D) and
    reports the (U) values as a documented near-miss.

WHAT IS AND IS NOT CERTIFIED (trust grading)
    * Everything here is EXHAUSTIVE COMPUTATION OUTSIDE THE KERNEL.  It is
      NOT a theorem and it proves nothing in Lean.  A confirmed table over
      t <= T says nothing about t > T.
    * What a positive result *does* give: for each t in the table, a concrete,
      independently checkable witness -- the exact `phi86` values on every
      reachable level (a certificate that a potential exists at depth cap86 t)
      and an explicit closed walk in the level graph with nonzero total
      displacement at depth cap86 t + 1 (a certificate that NONE exists there).
      Both are printed/checked, not asserted.
    * Negative/positive answers are given per t; there is no extrapolation.

USAGE
    python3 scripts/fam17_cap_bfs.py                # full run (self-tests + tables)
    python3 scripts/fam17_cap_bfs.py --tmax 16      # short table
    python3 scripts/fam17_cap_bfs.py --skip-selftest --quiet

Stdlib only.  No network.  No random seeds (nothing is sampled).  Writes no
files.  Does not read or touch any `.lean` file at run time.
"""

from __future__ import annotations

import argparse
import sys
import time
from collections import deque

# ---------------------------------------------------------------------------
# 0. Vocabulary mirrors of LangtonsAnt.lean / Structural29 / Structural34Q1
# ---------------------------------------------------------------------------
# Headings, in the order used by `case1_excess_probe.py` / `caseI82_q5_...py`:
#   0 = East, 1 = North, 2 = West, 3 = South.
DIRNAME = ("E", "N", "W", "S")

# LangtonsAnt.Direction.left / .right, transcribed for the 0=E,1=N,2=W,3=S order.
# (LangtonsAnt.lean: left .north = .west, left .east = .north, left .south = .east,
#                    left .west = .south;  right is the inverse rotation.)
LEFT = (1, 2, 3, 0)      # E->N->W->S->E   (counterclockwise)
RIGHT = (3, 0, 1, 2)     # E->S->W->N->E   (clockwise)

# LangtonsAnt.turn: black (True) turns LEFT, white (False) turns RIGHT.
TURN = {d: {False: RIGHT[d], True: LEFT[d]} for d in range(4)}

# Structural34Q1.u34 : unit point displacement of one step in direction d.
U = {0: (1, 0), 1: (0, 1), 2: (-1, 0), 3: (0, -1)}


def lam(a, b, d):
    """Structural34Q1.lamPQ p q d with (p, q) = (a, b): level step of heading d."""
    return (a, b, -a, -b)[d]


def succ_pq(a, b, s, colour):
    """Structural34Q1.succPQ: (L,d) -> (L + lam(turn c d), turn c d)."""
    L, d = s
    dd = TURN[d][colour]
    return (L + lam(a, b, dd), dd)


def int_div(num, den):
    """Lean 4 `Int` division: Euclidean, remainder in [0, |den|)."""
    assert den != 0
    r = num % abs(den)
    return (num - r) // den


# ---------------------------------------------------------------------------
# 1. Literal transcription of the Lean `def`s (Int arithmetic, no improvement)
# ---------------------------------------------------------------------------
# --- family 17 (q = 7): CaseI86SeventeenthFamilyPrefix.lean ----- lines 59-103
def a86(t):
    return 9 * t - 1


def b86(t):
    return 8 * t - 1


def m86(t):
    return 2 * int_div(t - 1, 2) - 2


def cap86(t):
    return 25 * t - 3 + m86(t)


def k86(t, L):
    if L <= 8 * t - 2:
        return 0
    if L <= 16 * t - 3:
        return 1
    if L <= 24 * t - 4:
        return 2
    return 3


def o86(t, L):
    return L - k86(t, L) * b86(t)


def X86(t, k, o):
    m = m86(t)
    if o <= m + 1:
        return 8 * o - 8 * m - 1
    if o <= t - 1:
        return 8 * o - 8 * m - 1 - (b86(t) if k <= 1 else 0)
    if o <= m + 1 + t:
        return 8 * o - 8 * m - 1 - b86(t)
    if o <= m + 1 + 2 * t:
        return 8 * o - 8 * m - 1 - 2 * b86(t)
    if o <= m + 1 + 3 * t:
        return 8 * o - 8 * m - 1 - 3 * b86(t)
    if o <= m + 1 + 4 * t:
        return 8 * o - 8 * m - 1 - 4 * b86(t)
    if o <= m + 1 + 5 * t:
        return 8 * o - 8 * m - 1 - 5 * b86(t)
    if o <= m + 1 + 6 * t:
        return 8 * o - 8 * m - 1 - 6 * b86(t)
    return 8 * o - 8 * m - 1 - 7 * b86(t)


def c86(t, k, o):
    m = m86(t)
    if o <= m + 1:
        return -9 * o + 9 * m - 2
    if o <= t - 1:
        return -9 * o + 9 * m - 2 + (a86(t) if k <= 1 else 0)
    if o <= m + 1 + t:
        return -9 * o + 9 * m - 2 + a86(t)
    if o <= m + 1 + 2 * t:
        return -9 * o + 9 * m - 2 + 2 * a86(t)
    if o <= m + 1 + 3 * t:
        return -9 * o + 9 * m - 2 + 3 * a86(t)
    if o <= m + 1 + 4 * t:
        return -9 * o + 9 * m - 2 + 4 * a86(t)
    if o <= m + 1 + 5 * t:
        return -9 * o + 9 * m - 2 + 5 * a86(t)
    if o <= m + 1 + 6 * t:
        return -9 * o + 9 * m - 2 + 6 * a86(t)
    return -9 * o + 9 * m - 2 + 7 * a86(t)


def phi86(t, L):
    k = k86(t, L)
    o = o86(t, L)
    return (X86(t, k, o), k + c86(t, k, o))


# --- family 15 (q = 5) second positive control: CaseI82Fam14ClosureCaseSplit.lean
#     (a,b) = (7t-1, 6t-1), cap82 = 19t-3+m82, and the bound
#     `caseI82_fam14_full_linear_excess` is PROVED there (line 3506).
def a82(t):
    return 7 * t - 1


def b82(t):
    return 6 * t - 1


def m82(t):
    return 2 * int_div(t - 1, 2) - 2


def cap82(t):
    return 19 * t - 3 + m82(t)


# --- family 16 (q = 6) positive control: CaseI84SixteenthFamilyPrefix.lean --
def a84(t):
    return 8 * t - 1


def b84(t):
    return 7 * t - 1


def m84(t):
    return 2 * int_div(t - 1, 2) - 2


def cap84(t):
    return 22 * t - 3 + m84(t)


def k84(t, L):
    if L <= 7 * t - 2:
        return 0
    if L <= 14 * t - 3:
        return 1
    if L <= 21 * t - 4:
        return 2
    return 3


def o84(t, L):
    return L - k84(t, L) * b84(t)


def X84(t, k, o):
    m = m84(t)
    if o <= m + 1:
        return 7 * o - 7 * m - 1
    if o <= t - 1:
        return 7 * o - 7 * m - 1 - (b84(t) if k <= 1 else 0)
    if o <= m + 1 + t:
        return 7 * o - 7 * m - 1 - b84(t)
    if o <= m + 1 + 2 * t:
        return 7 * o - 7 * m - 1 - 2 * b84(t)
    if o <= m + 1 + 3 * t:
        return 7 * o - 7 * m - 1 - 3 * b84(t)
    if o <= m + 1 + 4 * t:
        return 7 * o - 7 * m - 1 - 4 * b84(t)
    if o <= m + 1 + 5 * t:
        return 7 * o - 7 * m - 1 - 5 * b84(t)
    return 7 * o - 7 * m - 1 - 6 * b84(t)


def c84(t, k, o):
    m = m84(t)
    if o <= m + 1:
        return -8 * o + 8 * m - 2
    if o <= t - 1:
        return -8 * o + 8 * m - 2 + (a84(t) if k <= 1 else 0)
    if o <= m + 1 + t:
        return -8 * o + 8 * m - 2 + a84(t)
    if o <= m + 1 + 2 * t:
        return -8 * o + 8 * m - 2 + 2 * a84(t)
    if o <= m + 1 + 3 * t:
        return -8 * o + 8 * m - 2 + 3 * a84(t)
    if o <= m + 1 + 4 * t:
        return -8 * o + 8 * m - 2 + 4 * a84(t)
    if o <= m + 1 + 5 * t:
        return -8 * o + 8 * m - 2 + 5 * a84(t)
    return -8 * o + 8 * m - 2 + 6 * a84(t)


def phi84(t, L):
    k = k84(t, L)
    o = o84(t, L)
    return (X84(t, k, o), k + c84(t, k, o))


# --- `pred86`, the Lean PREFIX clause table (lines 234-284).  Literal. ------
def clause(t, L, k, j, parity_k_le_1=False):
    """The one clause shape used by all 12: k86 t L = 1 /\\ j*t <= o /\\ o <= m+1+j*t.

    (For k = 1 the Lean text spells `L - 1 * (8*t-1)`, i.e. o, inline.)"""
    if k86(t, L) != k:
        return False
    o = L - k * b86(t)
    return j * t <= o <= m86(t) + 1 + j * t


def eastClauses86(t, L):
    return [clause(t, L, 1, 1), clause(t, L, 1, 2), clause(t, L, 1, 3)]


def northClauses86(t, L):
    return [clause(t, L, 1, 2), clause(t, L, 1, 3), clause(t, L, 1, 4)]


def westClauses86(t, L):
    return [clause(t, L, 1, 1), clause(t, L, 1, 2), clause(t, L, 1, 3)]


def southClauses86(t, L):
    return [clause(t, L, 1, 2), clause(t, L, 1, 3), clause(t, L, 1, 4)]


CLAUSES86 = (eastClauses86, northClauses86, westClauses86, southClauses86)


def pred86(t, L, d):
    """`pred86 t L : Direction -> Prop`, as a Bool (`.any id = true`)."""
    return any(CLAUSES86[d](t, L))


# ---------------------------------------------------------------------------
# 2. The level-walk graph at depth H, and potential existence
# ---------------------------------------------------------------------------
def build_graph(a, b, H):
    """Forward closure from the root (H, East) inside the window 0 <= L <= H.

    Returns (states, level_edges, state_edges) where
      states      : set of (L, d)
      level_edges : dict L -> list of (L2, u, from_state, colour, to_state)
      state_edges : dict (L,d) -> list of (colour, (L2,d2))
    """
    root = (H, 0)
    seen = {root}
    q = deque([root])
    state_edges = {}
    level_edges = {}
    while q:
        s = q.popleft()
        out = []
        for colour in (False, True):
            t2 = succ_pq(a, b, s, colour)
            if 0 <= t2[0] <= H:
                out.append((colour, t2))
                level_edges.setdefault(s[0], []).append(
                    (t2[0], U[t2[1]], s, colour, t2))
                if t2 not in seen:
                    seen.add(t2)
                    q.append(t2)
        state_edges[s] = out
    return seen, level_edges, state_edges


def potential_level_bfs(a, b, H):
    """Method A -- the definition.  Directed level labelling from the root level.

    Returns (ok, Psi, witness).  `ok` iff a level potential exists.  On failure
    `witness` is an explicit obstruction triple (see `witness_ok`)."""
    _states, level_edges, _se = build_graph(a, b, H)
    Psi = {H: (0, 0)}
    parent = {H: None}       # level -> (prev_level, u, from_state, colour, to_state)
    q = deque([H])
    while q:
        L = q.popleft()
        for L2, u, fs, col, ts in level_edges.get(L, []):
            v = (Psi[L][0] + u[0], Psi[L][1] + u[1])
            if L2 in Psi:
                if Psi[L2] != v:
                    def path_to(z):
                        """legal level steps root -> z, each (from_state, colour, to_state)"""
                        out = []
                        while parent[z] is not None:
                            _p, _uu, fs2, col2, ts2 = parent[z]
                            out.append((fs2, col2, ts2))
                            z = _p
                        out.reverse()
                        return out
                    p1, p2 = path_to(L), path_to(L2)
                    s1 = (sum((U[e[2][1]][0] for e in p1), 0),
                          sum((U[e[2][1]][1] for e in p1), 0))
                    s2 = (sum((U[e[2][1]][0] for e in p2), 0),
                          sum((U[e[2][1]][1] for e in p2), 0))
                    return False, Psi, {"path1": p1, "edge": (fs, col, ts),
                                        "path2": p2, "s1": s1, "s2": s2, "u": u}
            else:
                Psi[L2] = v
                parent[L2] = (L, u, fs, col, ts)
                q.append(L2)
    return True, Psi, None


def witness_ok(a, b, H, w):
    """Re-verify the obstruction triple independently of how it was found.

    A level potential `Psi` at depth H forces, along any legal walk,
        Psi(z) - Psi(root) = (sum of u over the walk);
    so for `path1 : root -> L`, the legal step `L -> L2`, `path2 : root -> L2`
    one must have `s2 = s1 + u`.  The witness contradicts that.  Every step of
    path1, path2 and the edge is re-checked to be a legal in-window successor.
    Returns (ok, discard = s2 - s1 - u).
    """
    ok = True
    for p in (w["path1"], w["path2"]):
        cur = H
        for fs, col, ts in p:
            if fs[0] != cur:
                ok = False
            if succ_pq(a, b, fs, col) != ts:
                ok = False
            if not (0 <= ts[0] <= H):
                ok = False
            cur = ts[0]
    fs, col, ts = w["edge"]
    if succ_pq(a, b, fs, col) != ts or not (0 <= ts[0] <= H):
        ok = False
    if (w["path1"][-1][2][0] if w["path1"] else H) != fs[0]:
        ok = False
    if (w["path2"][-1][2][0] if w["path2"] else H) != ts[0]:
        ok = False
    s1, s2, u = w["s1"], w["s2"], w["u"]
    disc = (s2[0] - s1[0] - u[0], s2[1] - s1[1] - u[1])
    return (ok and disc != (0, 0)), disc


def potential_state_bfs(a, b, H):
    """Method C -- independent re-derivation on STATES, in the shape used by
    `caseI82_q5_certificate.point_potential` (a different code path from A)."""
    _states, _le, state_edges = build_graph(a, b, H)
    root = (H, 0)
    coord = {root: (0, 0)}
    q = deque([root])
    while q:
        s = q.popleft()
        cs = coord[s]
        for _colour, t2 in state_edges[s]:
            val = (cs[0] + U[t2[1]][0], cs[1] + U[t2[1]][1])
            if t2 in coord:
                if coord[t2] != val:
                    return False
            else:
                coord[t2] = val
                q.append(t2)
    return True


def potential_window_undirected(a, b, H):
    """Method U -- the WRONG-but-tempting convention: every undirected cycle of
    the whole window graph must have zero displacement (weighted union-find).
    Recorded only to show it does NOT reproduce the accepted coefficients."""
    _states, level_edges, _se = build_graph(a, b, H)
    par, w = {}, {}

    def find(x):
        path = []
        while par[x] != x:
            path.append(x)
            x = par[x]
        for y in reversed(path):
            w[y] = (w[y][0] + w[par[y]][0], w[y][1] + w[par[y]][1])
            par[y] = x
        return x

    def add(x):
        if x not in par:
            par[x] = x
            w[x] = (0, 0)

    for L, outs in level_edges.items():
        add(L)
        for L2, u, _fs, _col, _ts in outs:
            add(L2)
            ra, rb = find(L), find(L2)
            if ra == rb:
                cur = (w[L2][0] - w[L][0], w[L2][1] - w[L][1])
                if cur != u:
                    return False
            else:
                par[ra] = rb
                w[ra] = ((w[L2][0] + u[0]) - w[L][0],
                         (w[L2][1] + u[1]) - w[L][1])
    return True


def potential_exact_linear(a, b, H):
    """Method L -- EXHAUSTIVE exact linear algebra, no graph-traversal shortcut.

    Builds every constraint `Psi(L') - Psi(L) = u` (one integer equation per
    component, per legal edge out of a reachable state) as a linear system over
    the whole level set, and decides solvability by exact rational forward
    Gaussian elimination into row-echelon form: the system is solvable iff no
    all-zero row carries a nonzero right-hand side.  Independent of the
    BFS/DFS methods; this is the "brute force" leg, used on the small cases
    where the whole system is enumerable.  Rows are sparse dicts because the
    constraint matrix is a signed incidence matrix.
    """
    from fractions import Fraction

    states, _le, state_edges = build_graph(a, b, H)
    levels = sorted({sx[0] for sx in states})
    idx = {L: i for i, L in enumerate(levels)}
    n = len(levels)
    rows = []          # [sparse row dict col -> Fraction, rhs Fraction]
    for s in states:
        L = s[0]
        for _colour, t2 in state_edges[s]:
            L2 = t2[0]
            u = U[t2[1]]
            for comp in (0, 1):
                row = {comp * n + idx[L2]: Fraction(1)}
                cl = comp * n + idx[L]
                row[cl] = row.get(cl, Fraction(0)) - 1
                if row[cl] == 0:
                    row.pop(cl)
                rows.append([row, Fraction(u[comp])])
    used = [False] * len(rows)
    for c in range(2 * n):
        piv = None
        for i in range(len(rows)):
            if not used[i] and rows[i][0].get(c, 0) != 0:
                piv = i
                break
        if piv is None:
            continue
        used[piv] = True
        prow, prhs = rows[piv]
        pv = prow[c]
        prow = {k: v / pv for k, v in prow.items()}
        prhs = prhs / pv
        rows[piv] = [prow, prhs]
        for i in range(len(rows)):
            if used[i]:
                continue
            row, rhs = rows[i]
            g = row.get(c, 0)
            if g == 0:
                continue
            new = dict(row)
            for k, v in prow.items():
                nv = new.get(k, Fraction(0)) - g * v
                if nv == 0:
                    new.pop(k, None)
                else:
                    new[k] = nv
            rows[i] = [new, rhs - g * prhs]
    for i in range(len(rows)):
        if not used[i] and rows[i][1] != 0:
            return False
    return True


def cap_search(a, b, slack=None, method=potential_level_bfs):
    """Scan H upward from a+2b-1 and stop at the first depth whose graph has no
    potential.  Returns (hmax, first_fail, monotone_ok).

    `hmax` = the DEPTH CAP (largest H with a potential).  `first_fail` is
    hmax + 1 unless the scan hit its ceiling."""
    if slack is None:
        slack = 4 * max(1, a - b) + 40
    def _ok(H):
        r = method(a, b, H)
        return r if isinstance(r, bool) else r[0]
    base = a + 2 * b - 1
    hmax = None
    first_fail = None
    H = base
    while H <= base + slack:
        if not _ok(H):
            first_fail = H
            break
        hmax = H
        H += 1
    # monotonicity of the FAILING side: once no potential, never a potential
    monotone_ok = True
    if first_fail is not None:
        for H2 in range(first_fail, first_fail + 6):
            if _ok(H2):
                monotone_ok = False
    return hmax, first_fail, monotone_ok


def depth_cap(a, b):
    hmax, ff, mono = cap_search(a, b)
    assert mono, "monotonicity of the failing side broke -- model check needed"
    return hmax, ff


# ---------------------------------------------------------------------------
# 3. Self-tests (all must pass before any number is printed)
# ---------------------------------------------------------------------------
LOGLINES = []


def _check(name, cond, extra=""):
    LOGLINES.append((name, bool(cond), extra))
    if not cond:
        raise AssertionError(f"SELFTEST FAILED: {name}  {extra}")


def self_test():
    # -- S1: Lean `Int` division mirror ------------------------------------
    cases = [(7, 2, 3), (0, 7, 0), (12, 6, 2), (12, -6, -2), (-12, 6, -2),
             (-12, -6, 2), (12, 7, 1), (-12, 7, -2), (0, 2, 0), (1, 2, 0),
             (-1, 2, -1), (3, 2, 1), (-3, 2, -2)]
    for x, y, q in cases:
        _check(f"int_div({x},{y}) = {q}", int_div(x, y) == q, f"got {int_div(x, y)}")
    bad = 0
    for x in range(-12, 45):
        for y in (2, 3, 5):
            r = x - int_div(x, y) * y
            if not (0 <= r < y):
                bad += 1
    _check("int_div remainder in [0,|y|)", bad == 0, f"{bad} bad")
    _check("m86 uses floor division on its domain",
           all(m86(t) == 2 * ((t - 1) // 2) - 2 for t in range(1, 80)))

    # -- S2: the three `m86` facts the Lean file proves --------------------
    _check("m86_even: m86 t even, t = -6..80",
           all(m86(t) % 2 == 0 for t in range(-6, 81)))
    _check("m86_nonneg: 0 <= m86 t for 4 <= t <= 80",
           all(m86(t) >= 0 for t in range(4, 81)))
    _check("m86_le: m86 t <= t - 3 for 4 <= t <= 80",
           all(m86(t) <= t - 3 for t in range(4, 81)))
    _check("same three facts for m84",
           all(m84(t) % 2 == 0 for t in range(-6, 81))
           and all(0 <= m84(t) <= t - 3 for t in range(4, 81)))

    # -- S3: `turn` mirror = LangtonsAnt.def turn (black = left) -----------
    ok = all(TURN[d][True] == LEFT[d] and TURN[d][False] == RIGHT[d]
             for d in range(4))
    _check("TURN[d][black] = left, TURN[d][white] = right", ok)
    # left/right are inverse rotations of each other
    _check("left/right are inverse rotations",
           all(RIGHT[LEFT[d]] == d and LEFT[RIGHT[d]] == d for d in range(4)))

    # -- S4: succPQ facts quoted verbatim in the Lean case proofs ----------
    # the `hsuc : ... := rfl` lines of case86_* (lines 300-812)
    for t in range(4, 14):
        a, b = a86(t), b86(t)
        for L in (-3, 0, 1, 17, 97, 250):
            _check(f"succPQ E/false t={t} L={L}",
                   succ_pq(a, b, (L, 0), False) == (L - (8 * t - 1), 3))
            _check(f"succPQ E/true  t={t} L={L}",
                   succ_pq(a, b, (L, 0), True) == (L + (8 * t - 1), 1))
            _check(f"succPQ N/false t={t} L={L}",
                   succ_pq(a, b, (L, 1), False) == (L + (9 * t - 1), 0))
            _check(f"succPQ N/true  t={t} L={L}",
                   succ_pq(a, b, (L, 1), True) == (L - (9 * t - 1), 2))
            _check(f"succPQ W/false t={t} L={L}",
                   succ_pq(a, b, (L, 2), False) == (L + (8 * t - 1), 1))
            _check(f"succPQ W/true  t={t} L={L}",
                   succ_pq(a, b, (L, 2), True) == (L - (8 * t - 1), 3))
            _check(f"succPQ S/false t={t} L={L}",
                   succ_pq(a, b, (L, 3), False) == (L - (9 * t - 1), 2))
            _check(f"succPQ S/true  t={t} L={L}",
                   succ_pq(a, b, (L, 3), True) == (L + (9 * t - 1), 0))

    # -- S5: k86 piecewise cuts = the Lean k86_r0..k86_r3 hypotheses -------
    for t in range(4, 31):
        for L in range(-4, 26 * t + 6):
            k = k86(t, L)
            if L <= 8 * t - 2:
                want = 0
            elif L <= 16 * t - 3:
                want = 1
            elif L <= 24 * t - 4:
                want = 2
            else:
                want = 3
            if k != want:
                _check(f"k86 t={t} L={L}", False, f"got {k} want {want}")
        _check(f"k86 t={t} matches k86_r0/r1/r2/r3 on the whole line", True)

    # -- S6: X86/c86 run formulas (Lean: X86_low, X86_r1..X86_r5, and the
    #       implicit r6/r7 tails) reproduce the transcription on each run ----
    for t in range(4, 31):
        a, b, m = a86(t), b86(t), m86(t)
        for k in (0, 1, 2, 3):
            for j in range(8):
                lo = m + 1 if j == 0 else m + 1 + (j - 1) * t + 1
                hi = (m + 1 if j == 0 else m + 1 + j * t)
                if j == 0:
                    lo = 0
                for o in range(lo, hi + 1):
                    # skip the `o <= t-1` special-case window when it bites
                    if j >= 1 and o <= t - 1:
                        continue
                    if j == 0 and o > m + 1:
                        continue
                    X = X86(t, k, o)
                    C = c86(t, k, o)
                    wantX = 8 * o - 8 * m - 1 - j * b
                    wantC = -9 * o + 9 * m - 2 + j * a
                    if X != wantX or C != wantC:
                        _check(f"run formula t={t} k={k} j={j} o={o}", False,
                               f"got ({X},{C}) want ({wantX},{wantC})")
                _check(f"run j={j} formula t={t} k={k}", True)
        # the `o <= t-1` special case: X86/c86 depend on k <= 1 there
        for o in range(0, t):
            if o <= m + 1:
                continue
            for k in (0, 1, 2, 3):
                dX = X86(t, k, o) - (8 * o - 8 * m - 1)
                dC = c86(t, k, o) - (-9 * o + 9 * m - 2)
                want = (-b, a) if k <= 1 else (0, 0)
                _check(f"t-1 special case t={t} k={k} o={o}",
                       (dX, dC) == want, f"got {(dX, dC)} want {want}")

    # -- S7: pred86 clause table: 3+3+3+3 = 12 (mirrors pred86_clause_count)
    n = sum(len(f(0, 0)) for f in CLAUSES86)
    _check("pred86_clause_count = 12", n == 12, f"got {n}")
    _check("per-heading clause counts are 3,3,3,3",
           [len(f(0, 0)) for f in CLAUSES86] == [3, 3, 3, 3])
    # and each clause really is `k86 t L = 1 /\ j*t <= o /\ o <= m+1+j*t`
    bad = 0
    for t in range(4, 12):
        for L in range(0, 25 * t):
            o = o86(t, L)
            for d, js in ((0, (1, 2, 3)), (1, (2, 3, 4)), (2, (1, 2, 3)), (3, (2, 3, 4))):
                want = any(k86(t, L) == 1 and j * t <= o <= m86(t) + 1 + j * t
                           for j in js)
                if pred86(t, L, d) != want:
                    bad += 1
    _check("pred86 = the documented clause disjunction", bad == 0, f"{bad} bad")

    # -- S8: root normalisation: phi86 t (cap86 t) = (0,0) for 4 <= t -------
    for t in range(4, 21):
        _check(f"phi86 t (cap86 t) = (0,0), t={t}", phi86(t, cap86(t)) == (0, 0),
               f"got {phi86(t, cap86(t))}")
        L = cap86(t)
        _check(f"root band k86 t (cap86 t) = 3, t={t}", k86(t, L) == 3,
               f"got {k86(t, L)}")
    for t in range(4, 21):
        _check(f"phi84 t (cap84 t) = (0,0), t={t}", phi84(t, cap84(t)) == (0, 0),
               f"got {phi84(t, cap84(t))}")

    # -- S9: methods A and C agree on the scanned range (2 code paths) -----
    for t in range(4, 11):
        a, b = a86(t), b86(t)
        base = a + 2 * b
        disagree = [H for H in range(base - 2, base + 12)
                    if potential_level_bfs(a, b, H)[0] != potential_state_bfs(a, b, H)]
        _check(f"family 17: method A == method C, t={t}", not disagree, str(disagree))
    for t in range(4, 11):
        a, b = a84(t), b84(t)
        base = a + 2 * b
        disagree = [H for H in range(base - 2, base + 12)
                    if potential_level_bfs(a, b, H)[0] != potential_state_bfs(a, b, H)]
        _check(f"family 16: method A == method C, t={t}", not disagree, str(disagree))

    # -- S10: the depth-cap scan really is at/above `a + 2b - 1`: a potential
    #        exists at a+2b-1 for both families (the CaseI43 base case) ------
    for t in range(4, 13):
        a, b = a86(t), b86(t)
        _check(f"family 17 potential at a+2b-1, t={t}",
               potential_level_bfs(a, b, a + 2 * b - 1)[0])
        a, b = a84(t), b84(t)
        _check(f"family 16 potential at a+2b-1, t={t}",
               potential_level_bfs(a, b, a + 2 * b - 1)[0])

    # -- S9b: cap86 t + 1 == the module's OWN stated bound 25t-4+2*((t-1)/2)
    #        (caseI86_q7_full_linear_excess_open, line 843).  This is an internal
    #        consistency check that `cap86` is a DEPTH CAP, not the bound itself.
    for t in range(4, 41):
        _check(f"cap86 t + 1 == 25t-4+2*((t-1)/2), t={t}",
               cap86(t) + 1 == 25 * t - 4 + 2 * int_div(t - 1, 2),
               f"{cap86(t) + 1} vs {25 * t - 4 + 2 * int_div(t - 1, 2)}")
        _check(f"cap84 t + 1 == 22t-4+2*((t-1)/2), t={t}",
               cap84(t) + 1 == 22 * t - 4 + 2 * int_div(t - 1, 2))
        _check(f"cap82 t + 1 == 19t-4+2*((t-1)/2), t={t}",
               cap82(t) + 1 == 19 * t - 4 + 2 * int_div(t - 1, 2))

    # -- S9c: SECOND positive control, family 15 (q = 5) -------------------
    for t in range(4, 13):
        a, b = a82(t), b82(t)
        hmax, _ff = depth_cap(a, b)
        _check(f"CONTROL family 15: cap82 {t} = {cap82(t)} reproduced",
               hmax == cap82(t), f"bfs gave {hmax}")

    # -- S10b: exact linear algebra (method L) == method A, small graphs ----
    #    This is the "brute force" leg: the whole constraint system (every legal
    #    edge out of every reachable state) is solved exactly, with no BFS.
    l_checks = 0
    for t in (4, 5, 6, 7, 8):
        a, b = a86(t), b86(t)
        for H in sorted({a + 2 * b - 1, cap86(t) - 1, cap86(t), cap86(t) + 1}):
            A = potential_level_bfs(a, b, H)[0]
            Lv = potential_exact_linear(a, b, H)
            _check(f"method L == method A, family 17 t={t} H={H}", A == Lv,
                   f"bfs {A} vs exact-linear {Lv}")
            l_checks += 1
    for tag, (af, bf, cf) in (("16", (a84, b84, cap84)), ("15", (a82, b82, cap82))):
        for t in (4, 5, 6):
            a, b = af(t), bf(t)
            for H in sorted({a + 2 * b - 1, cf(t), cf(t) + 1}):
                A = potential_level_bfs(a, b, H)[0]
                Lv = potential_exact_linear(a, b, H)
                _check(f"method L == method A, family {tag} t={t} H={H}", A == Lv,
                       f"bfs {A} vs exact-linear {Lv}")
                l_checks += 1
    _check(f"exact-linear (brute force) cross-checks: {l_checks}", l_checks >= 30)

    # -- S11: exhaustive literal check of `caseI86_step_open`'s potential half
    #        on the whole enumerable reachable state set, small t ------------
    checked_pairs = 0
    for t in range(4, 11):
        a, b = a86(t), b86(t)
        H = cap86(t)
        states, _le, state_edges = build_graph(a, b, H)
        ok, Psi, _w = potential_level_bfs(a, b, H)
        _check(f"potential exists at cap86 t, t={t}", ok)
        root_shift = phi86(t, H)
        _check(f"root shift is (0,0), t={t}", root_shift == (0, 0))
        for s in states:
            for colour, s2 in state_edges[s]:
                checked_pairs += 1
                L, d = s
                L2, d2 = s2
                # the Lean conclusion, evaluated literally with `phi86`
                lhs = phi86(t, L2)
                rhs = (phi86(t, L)[0] + U[d2][0], phi86(t, L)[1] + U[d2][1])
                if lhs != rhs:
                    _check(f"caseI86_step_open phi-half t={t} at {s}", False,
                           f"{lhs} != {rhs}")
                # and the BFS-forced level potential agrees with phi86
                if Psi[L2] != (lhs[0] - 0, lhs[1] - 0):
                    _check(f"phi86 == BFS potential t={t} level {L2}", False,
                           f"{lhs} vs {Psi[L2]}")
        _check(f"caseI86_step_open potential half holds on all {len(states)} "
               f"reachable states at H = cap86 {t} = {H}", True)

    # -- S12: pred86 census at the root depth (honest incompleteness datum) -
    for t in (4, 5):
        H = cap86(t)
        states, _le, _se = build_graph(a86(t), b86(t), H)
        inside = sum(1 for (L, d) in states if pred86(t, L, d))
        _check(f"pred86 covers {inside}/{len(states)} reachable states at "
               f"cap86 {t} (PREFIX table, incomplete by design)", True)

    # -- S13: the family-16 control itself (the load-bearing self-test) -----
    for t in range(4, 13):
        a, b = a84(t), b84(t)
        hmax, _ff = depth_cap(a, b)
        _check(f"CONTROL family 16: cap84 {t} = {cap84(t)} reproduced",
               hmax == cap84(t), f"bfs gave {hmax}")

    for name, ok, extra in LOGLINES:
        if not ok:
            print(f"  [FAIL] {name}  {extra}")
    print(f"  [PASS] {len(LOGLINES)}/{len(LOGLINES)} self-tests")
    return len(LOGLINES), checked_pairs


# ---------------------------------------------------------------------------
# 4. Driver
# ---------------------------------------------------------------------------
def undirected_fail_at(a, b, H_from, H_to):
    """Smallest H in [H_from, H_to] where the UNDIRECTED window convention fails,
    or None.  (Reported only as a discrimination datum: it is a different, strictly
    stronger condition, and it is NOT monotone in H because the reachable window
    graph changes shape with H.)"""
    for H in range(H_from, H_to + 1):
        if not potential_window_undirected(a, b, H):
            return H
    return None


def family17_row(t, with_methods=False):
    a, b = a86(t), b86(t)
    base = a + 2 * b
    hmax, first_fail = depth_cap(a, b)
    claim = cap86(t)
    ok, _Psi, witness = potential_level_bfs(a, b, first_fail)
    assert not ok
    wok, disc = witness_ok(a, b, first_fail, witness)
    row = {
        "t": t, "a": a, "b": b, "a+2b": base,
        "m86": m86(t), "claim cap86": claim,
        "bfs cap (max H)": hmax,
        "match": hmax == claim,
        "E_obs = cap+1-(a+2b)": (hmax + 1 - base),
        "first fail H": first_fail,
        "witness_ok": wok,
        "witness_disc": disc,
        "witness_len": len(witness["path1"]) + 1 + len(witness["path2"]),
    }
    if with_methods:
        row["undirected_fail_at"] = undirected_fail_at(a, b, base - 1, first_fail + 4)
        st, _le, _se = build_graph(a, b, hmax)
        row["states"] = len(st)
        row["levels"] = len({s[0] for s in st})
    return row


def control_row(t):
    a, b = a84(t), b84(t)
    hmax, first_fail = depth_cap(a, b)
    ok, _Psi, witness = potential_level_bfs(a, b, first_fail)
    assert not ok
    wok, disc = witness_ok(a, b, first_fail, witness)
    return {
        "t": t, "a": a, "b": b, "a+2b": a + 2 * b,
        "m84": m84(t), "accepted cap84": cap84(t),
        "bfs cap (max H)": hmax, "match": hmax == cap84(t),
        "E_obs": hmax + 1 - (a + 2 * b), "first fail H": first_fail,
        "undirected_fail_at": undirected_fail_at(a, b, a + 2 * b - 1, first_fail + 4),
        "witness_ok": wok, "witness_disc": disc,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tmin", type=int, default=1)
    ap.add_argument("--tmax", type=int, default=12)
    ap.add_argument("--ext-max", type=int, default=20,
                    help="extra rows t = 13 .. EXT_MAX (0 disables)")
    ap.add_argument("--skip-selftest", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    t_start = time.time()
    tests = pairs = 0
    if not args.skip_selftest:
        print("== self-tests ==")
        tests, pairs = self_test()
        print()

    print("== family 17 (q = 7): (a,b) = (9t-1, 8t-1), claim cap86 t = 25t-3+m86 t ==")
    print("   method: max window depth H at which the depth-H reachable level-walk")
    print("   graph (root (H,East), window [0,H]) admits an exact level potential")
    hdr = "%3s %5s %5s %6s %5s %9s %9s %6s %7s %6s %s" % (
        "t", "a", "b", "a+2b", "m86", "cap86(claim)", "bfs cap", "match",
        "E_obs", "failH", "witness")
    print(hdr)
    print("-" * len(hdr))
    rows = []
    verdict_bad = []
    for t in range(args.tmin, args.tmax + 1):
        r = family17_row(t)
        rows.append(r)
        if not r["match"]:
            verdict_bad.append(t)
        print("%3d %5d %5d %6d %5d %9d %9d %6s %7d %6d %s" % (
            r["t"], r["a"], r["b"], r["a+2b"], r["m86"], r["claim cap86"],
            r["bfs cap (max H)"], "YES" if r["match"] else "NO",
            r["E_obs = cap+1-(a+2b)"], r["first fail H"],
            f"walk {r['witness_len']}, obstruction verified = {r['witness_ok']}"))
        try:
            sys.stdout.flush()
        except BrokenPipeError:
            return

    if args.ext_max and args.ext_max > args.tmax:
        print("\n== family 17, extended range t = %d .. %d ==" % (args.tmax + 1, args.ext_max))
        print(hdr)
        print("-" * len(hdr))
        for t in range(args.tmax + 1, args.ext_max + 1):
            r = family17_row(t)
            rows.append(r)
            if not r["match"]:
                verdict_bad.append(t)
            print("%3d %5d %5d %6d %5d %9d %9d %6s %7d %6d %s" % (
                r["t"], r["a"], r["b"], r["a+2b"], r["m86"], r["claim cap86"],
                r["bfs cap (max H)"], "YES" if r["match"] else "NO",
                r["E_obs = cap+1-(a+2b)"], r["first fail H"],
                f"walk {r['witness_len']}, obstruction verified = {r['witness_ok']}"))

    print("\n== POSITIVE CONTROL: family 16 (q = 6), (a,b) = (8t-1, 7t-1),")
    print("   already-accepted cap84 t = 22t-3+m84 t  (CaseI84/CaseI85, gated round 24)")
    hdr2 = "%3s %5s %5s %6s %5s %9s %9s %6s %6s %7s %s" % (
        "t", "a", "b", "a+2b", "m84", "cap84(accept)", "bfs cap", "match",
        "E_obs", "failH", "undir-fails-at")
    print(hdr2)
    print("-" * len(hdr2))
    ctl_bad = []
    for t in range(4, args.tmax + 1):
        r = control_row(t)
        if not r["match"]:
            ctl_bad.append(t)
        print("%3d %5d %5d %6d %5d %9d %9d %6s %6d %7d %s" % (
            r["t"], r["a"], r["b"], r["a+2b"], r["m84"], r["accepted cap84"],
            r["bfs cap (max H)"], "YES" if r["match"] else "NO",
            r["E_obs"], r["first fail H"], r["undirected_fail_at"]))

    print("\n== SECOND POSITIVE CONTROL: family 15 (q = 5), (a,b) = (7t-1, 6t-1),")
    print("   cap82 t = 19t-3+m82 t  (accepted; `caseI82_fam14_full_linear_excess`")
    print("   is PROVED in CaseI82Fam14ClosureCaseSplit.lean, line 3506)")
    hdr3 = "%3s %5s %5s %6s %5s %9s %9s %6s %6s %7s %s" % (
        "t", "a", "b", "a+2b", "m82", "cap82(accept)", "bfs cap", "match",
        "E_obs", "failH", "witness")
    print(hdr3)
    print("-" * len(hdr3))
    ctl2_bad = []
    for t in range(4, args.tmax + 1):
        a, b = a82(t), b82(t)
        hmax, first_fail = depth_cap(a, b)
        ok, _Psi, witness = potential_level_bfs(a, b, first_fail)
        wok, _disc = witness_ok(a, b, first_fail, witness)
        if hmax != cap82(t):
            ctl2_bad.append(t)
        print("%3d %5d %5d %6d %5d %9d %9d %6s %6d %7d %s" % (
            t, a, b, a + 2 * b, m82(t), cap82(t), hmax,
            "YES" if hmax == cap82(t) else "NO",
            hmax + 1 - (a + 2 * b), first_fail,
            "obstruction verified" if wok else "WITNESS BROKEN"))

    print("\n== reachable-state census at H = cap86 t (family 17) ==")
    print("   %3s %7s %8s %7s %9s %s" % ("t", "H=cap86", "states", "levels", "in pred86", "note"))
    for t in range(4, min(args.tmax, 10) + 1):
        a, b = a86(t), b86(t)
        H = cap86(t)
        st, _le, _se = build_graph(a, b, H)
        lv = {sx[0] for sx in st}
        inside = sum(1 for (L, d) in st if pred86(t, L, d))
        print("   %3d %7d %8d %7d %9d %s" % (
            t, H, len(st), len(lv), inside,
            "pred86 is a band-1 PREFIX table -> incomplete by design"
            if inside < len(st) else ""))

    print("\n== convention discrimination on family 17 ==")
    print("   %3s %9s %10s %s" % ("t", "cap86", "undir@", "undirected convention reaches cap86?"))
    for t in range(4, min(args.tmax, 12) + 1):
        a, b = a86(t), b86(t)
        uf = undirected_fail_at(a, b, a + 2 * b - 1, cap86(t) + 4)
        print("   %3d %9d %10s %s" % (t, cap86(t), uf,
                                      "no -- fails below the cap" if uf is not None
                                      and uf <= cap86(t) else "yes"))

    if not args.quiet:
        print("\n== worked obstruction witness, family 17, t = 4, H = cap86 4 + 1 = 98 ==")
        a, b = a86(4), b86(4)
        H = cap86(4) + 1
        ok, _Psi, w = potential_level_bfs(a, b, H)
        wok, disc = witness_ok(a, b, H, w)
        print("   a=%d b=%d  potential exists at H=%d: %s   obstruction verified: %s"
              % (a, b, H, ok, wok))
        p1, (fs, col, ts), p2 = w["path1"], w["edge"], w["path2"]
        def show(p):
            return " -> ".join(["root"] + ["(%d,%s)%s" % (e[2][0], DIRNAME[e[2][1]],
                                                          "b" if e[1] else "w") for e in p[:6]]) + \
                   (" ... -> (%d,%s)" % (p[-1][2][0], DIRNAME[p[-1][2][1]]) if len(p) > 6 else "")
        print("   path1 (%2d legal steps) root -> L=%d : %s" % (len(p1), fs[0], show(p1)))
        print("   legal step               L=%d %s(black=%s) -> L'=%d"
              % (fs[0], DIRNAME[fs[1]], col, ts[0]))
        print("   path2 (%2d legal steps) root -> L'=%d: %s" % (len(p2), ts[0], show(p2)))
        print("   displacement sums: s1=%s  s2=%s  u=%s  =>  s2 - s1 - u = %s != (0,0)"
              % (w["s1"], w["s2"], w["u"], disc))
        print("   so no level potential exists at H=%d: cap86 4 = 97 is sharp." % H)

    print("\n== convention discrimination (why the positive controls are load-bearing) ==")
    print("   The undirected convention 'every cycle of the window graph has zero")
    print("   displacement' is STRICTLY stronger and yields a strictly smaller cap")
    print("   (family 16: 84 vs the accepted 85 at t=4; family 17: 96 vs 97).  It")
    print("   therefore does NOT reproduce the two accepted coefficients, while the")
    print("   directed from-the-root convention does.  The controls discriminate the")
    print("   convention, which is what makes them a real test and not a rubber stamp.")

    # ------------------------------------------------------------------
    print("\n== VERDICT ==")
    out_of_domain = [r["t"] for r in rows if r["match"] and r["t"] < 4]
    dom_bad = [r["t"] for r in rows if not r["match"] and r["t"] >= 4]
    sub_bad = [r["t"] for r in rows if not r["match"] and r["t"] < 4]
    if dom_bad:
        print("  COEFFICIENT WRONG on the declared domain t >= 4.")
        print("  failing t:", dom_bad)
        for r in rows:
            if r["t"] in dom_bad:
                print("   t=%d: claim %d, bfs %d, true value %d"
                      % (r["t"], r["claim cap86"], r["bfs cap (max H)"],
                         r["bfs cap (max H)"]))
    elif ctl_bad or ctl2_bad:
        print("  INCONCLUSIVE: a control failed (family 16 t =", ctl_bad,
              "; family 15 t =", ctl2_bad, ")")
        print("  -> this script's model does not reproduce an accepted coefficient;")
        print("     the family-17 numbers above must not be used.")
    else:
        print("  COEFFICIENT CONFIRMED on t = 4 .. %d (declared domain of the module)."
              % max(r["t"] for r in rows))
    if sub_bad:
        print("  NOTE (outside the module's hypothesis `4 <= t`, so not a defect):"
              " cap86 differs from the BFS cap at t =", sub_bad,
              "--", "; ".join("t=%d claim %d bfs %d" % (r["t"], r["claim cap86"],
                                                       r["bfs cap (max H)"])
                             for r in rows if r["t"] in sub_bad))
    print("  self-tests: %d/%d PASS" % (tests, tests) if tests else "  self-tests: skipped")
    print("  literal `caseI86_step_open` potential-half (state,colour) pairs"
          " checked exhaustively: %d" % pairs)
    print("  trust: EXHAUSTIVE COMPUTATION OUTSIDE THE KERNEL -- not a theorem.")
    print("  runtime: %.2f s" % (time.time() - t_start))


if __name__ == "__main__":
    main()
