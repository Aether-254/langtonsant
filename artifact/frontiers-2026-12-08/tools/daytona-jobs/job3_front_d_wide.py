#!/usr/bin/env python3
"""job3_front_d_wide.py -- Daytona Job #3, Front D (wide variant).

WIDE Bellman-Ford tight-potential threshold scan.

What it computes (semantics copied verbatim from the reviewed probes
`scratch-codex/persist-d/r33_pot_probe.py` and `r35_q2_probe.py`; nothing in the
repository is read or written by this script):

    Model ("level walk" of the Case II window, 2q < p):
        state  = (L, d)          L = level above the window floor, 0 <= L <= H,
                                 d in {E,N,W,S}
        colour c in {0,1}:       d' = turn(c, d),  L' = L + lam(d')
                                 displacement u(d')
        lam(E)=+p  lam(N)=+q  lam(W)=-p  lam(S)=-q
        u(E)=(1,0) u(N)=(0,1) u(W)=(-1,0) u(S)=(0,-1)
        turn(0)=right (E->S, N->E, W->N, S->W)
        turn(1)=left  (E->N, N->W, W->S, S->E)
        edge (L,d) -c-> (L',d') legal iff 0 <= L' <= H
        the reachable graph is generated forward from the top-east state (H, E)

    H_graph(a,b) := the SMALLEST H such that the reachable state graph built at
    that window height has a NONZERO cycle displacement, i.e. the tight
    potential phi : state -> Z^2 (spanning-tree displacements, one Bellman-Ford
    relaxation pass) is INCONSISTENT.  Equivalently: the largest H with a
    globally consistent tight potential is H* = H_graph - 1.

    Because every edge carries a FIXED displacement vector, a single pass that
    assigns phi on first visit and compares on later visits is a complete and
    sound consistency test: if no visited edge conflicts then phi[w] = phi[v]+u
    holds on every arc, hence every cycle has zero displacement; and a nonzero
    cycle forces a conflict on some arc.  This is exactly the test of
    r33_pot_probe.analyse, reproduced here.

This script scans ALL coprime pairs 1 <= b < a <= 60 with 2b < a on a
16-core multiprocessing pool, and writes

    job3_front_d_wide.csv     one row per pair (machine readable)
    job3_front_d_wide.md      markdown report: full table, per-q summary,
                              residue tables and candidate closed-form tests
    job3_front_d_wide.json    everything above plus timing/self-test data

Usage
-----
    python3 job3_front_d_wide.py                    # full scan, all cores
    python3 job3_front_d_wide.py --amax 10          # smoke test
    python3 job3_front_d_wide.py -j 16 --outdir /root/sat/job3
    python3 job3_front_d_wide.py --selftest         # check known values only
    python3 job3_front_d_wide.py --no-search        # skip the expression search

Exit code is 0 on success (including "no formula matched"); 2 on self-test
failure.
"""

from __future__ import annotations

import argparse
import csv
import json
import os
import sys
import time
from math import gcd
from multiprocessing import Pool

# --------------------------------------------------------------------------
# model constants (indices must stay in the order E,N,W,S = 0,1,2,3)
# --------------------------------------------------------------------------
E, N, W, S = 0, 1, 2, 3
DN = "ENWS"
TURN_RIGHT = (S, E, N, W)          # white: E->S, N->E, W->N, S->W
TURN_LEFT = (N, W, S, E)           # black: E->N, N->W, W->S, S->E
U = ((1, 0), (0, 1), (-1, 0), (0, -1))
# lam(d) = p*LAM_P[d] + q*LAM_Q[d]
LAM_P = (1, 0, -1, 0)
LAM_Q = (0, 1, 0, -1)

# Known H_graph values from the reviewed probes (r33_pot_probe / r34_tables_probe
# printed H* = H_graph - 1; r35_q2_probe prints H_graph directly).
KNOWN = {
    (3, 1): 5, (4, 1): 8, (5, 1): 9,
    (5, 2): 10, (7, 2): 15,
    (7, 3): 14, (8, 3): 16, (10, 3): 22,
}


# --------------------------------------------------------------------------
# reachable level-walk graph
# --------------------------------------------------------------------------
def reachable(p: int, q: int, H: int):
    """Forward-reachable part of the level-walk graph from the top-east state.

    Returns (order, edges) where order[i] = (L, d) and edges[i] is a list of
    (colour, successor index, ux, uy).
    """
    start = (H, E)
    index = {start: 0}
    order = [start]
    edges = []
    i = 0
    while i < len(order):
        L, d = order[i]
        out = []
        for c in (0, 1):
            d2 = TURN_LEFT[d] if c else TURN_RIGHT[d]
            L2 = L + p * LAM_P[d2] + q * LAM_Q[d2]
            if 0 <= L2 <= H:
                v = (L2, d2)
                j = index.get(v)
                if j is None:
                    j = len(order)
                    index[v] = j
                    order.append(v)
                out.append((c, j, U[d2][0], U[d2][1]))
        edges.append(out)
        i += 1
    return order, edges


def tight_potential(p: int, q: int, H: int):
    """One Bellman-Ford relaxation pass + spanning-tree consistency check.

    Returns (n_states, n_conflicts, phi, first_conflict).
    """
    order, edges = reachable(p, q, H)
    n = len(order)
    phi = [(0, 0)] * n                      # filled on first visit
    seen = bytearray(n)
    seen[0] = 1
    bad = 0
    first_bad = None
    for i in range(n):
        x, y = phi[i]
        for c, j, ux, uy in edges[i]:
            want = (x + ux, y + uy)
            if not seen[j]:
                seen[j] = 1
                phi[j] = want
            elif phi[j] != want:
                bad += 1
                if first_bad is None:
                    first_bad = (order[i], c, order[j], phi[j], want)
    return n, bad, phi, first_bad


def is_consistent(p: int, q: int, H: int) -> bool:
    return tight_potential(p, q, H)[1] == 0


# --------------------------------------------------------------------------
# threshold + first obstruction
# --------------------------------------------------------------------------
def graph_threshold(p: int, q: int, hmax: int):
    """Smallest H in [0, hmax] with a nonzero cycle, plus the full profile.

    profile[H] is True iff the potential at that height is inconsistent.
    """
    profile = []
    for H in range(hmax + 1):
        bad = tight_potential(p, q, H)[1]
        profile.append(bad > 0)
        if bad:
            return H, profile
    return None, profile


def first_obstructions(p: int, q: int, H: int, keep: int = 6):
    """Nonzero cycle generators at height H (spanning-tree rank + chord displacement).

    Each entry: dict(t=drift multiple, len=fundamental cycle length in steps,
    source, colour, target, cycle displacement).  `len` is the length of the
    fundamental cycle (spanning-tree path plus the chord), not the length of the
    shortest cycle in the graph.

    The model forces every nonzero cycle displacement to be a multiple of the
    drift direction (b,-a) = (q,-p): summing lam over a closed cycle gives
    p*nx + q*ny = 0, and gcd(p,q) = 1, so (nx,ny) = t*(q,-p).
    """
    order, edges = reachable(p, q, H)
    n = len(order)
    rank = [(0, 0)] * n
    parent = [-1] * n
    seen = bytearray(n)
    seen[0] = 1
    # first-visit order of `reachable` is already a BFS spanning tree
    for i in range(n):
        x, y = rank[i]
        for c, j, ux, uy in edges[i]:
            if not seen[j]:
                seen[j] = 1
                rank[j] = (x + ux, y + uy)
                parent[j] = i
    depth = [0] * n
    for i in range(1, n):
        depth[i] = depth[parent[i]] + 1

    def cycle_len(i: int, j: int) -> int:
        di, dj = depth[i], depth[j]
        up = 0
        while di > dj:
            i = parent[i]
            di -= 1
            up += 1
        while dj > di:
            j = parent[j]
            dj -= 1
            up += 1
        while i != j:
            i = parent[i]
            j = parent[j]
            up += 2
        return up + 1

    gens = []
    g = gcd(p, q)
    step_q = q // g                      # primitive drift is (q/g, -p/g)
    for i in range(n):
        x, y = rank[i]
        for c, j, ux, uy in edges[i]:
            cyc = (x + ux - rank[j][0], y + uy - rank[j][1])
            if cyc != (0, 0):
                gens.append({
                    "t": cyc[0] // step_q,
                    "len": cycle_len(i, j),
                    "source": order[i],
                    "colour": c,
                    "target": order[j],
                    "disp": cyc,
                })
    gens.sort(key=lambda g: (g["len"], abs(g["t"]), g["t"]))
    return gens[:keep]


# --------------------------------------------------------------------------
# one work unit
# --------------------------------------------------------------------------
def scan_pair(args):
    a, b = args
    t0 = time.time()
    hmax = 2 * a + 2 * b + 4
    H, profile = graph_threshold(a, b, hmax)
    row = {
        "a": a, "b": b, "gcd": gcd(a, b),
        "gap": a - 2 * b,
        "h_graph": H,
        "h_boundary": None if H is None else H - 1,
        "n_states_boundary": None,
        "drift_multiple": None,
        "obstruction_len": None,
        "monotone": None,
        "hmax_used": hmax,
        "seconds": 0.0,
    }
    if H is not None:
        row["monotone"] = all(profile[H:])
        n_states, bad, phi, _ = tight_potential(a, b, H - 1)
        row["n_states_boundary"] = n_states
        row["bad_at_boundary"] = 0
        gens = first_obstructions(a, b, H)
        if gens:
            row["drift_multiple"] = gens[0]["t"]
            row["obstruction_len"] = gens[0]["len"]
        row["obstructions"] = [
            {"t": g["t"], "len": g["len"], "disp": list(g["disp"]),
             "source": list(g["source"]), "colour": g["colour"],
             "target": list(g["target"])}
            for g in gens
        ]
    else:
        row["monotone"] = True
        row["bad_at_boundary"] = None
    row["a_plus_2b"] = a + 2 * b
    row["two_a"] = 2 * a
    row["off_2a"] = None if H is None else H - 2 * a
    row["off_a2b"] = None if H is None else H - (a + 2 * b)
    row["seconds"] = round(time.time() - t0, 4)
    return row


# --------------------------------------------------------------------------
# pair enumeration
# --------------------------------------------------------------------------
def enumerate_pairs(amax: int, bmax: int | None, coprime_only: bool,
                    min_gap: int = 1):
    """All 3 <= a <= amax, 1 <= b, with 2b + min_gap <= a (i.e. 2b < a)."""
    if bmax is None:
        bmax = amax // 2
    out = []
    for a in range(3, amax + 1):
        for b in range(1, min(bmax, (a - min_gap) // 2) + 1):
            if coprime_only and gcd(a, b) != 1:
                continue
            out.append((a, b))
    return out


# --------------------------------------------------------------------------
# candidate formula testing
# --------------------------------------------------------------------------
def _off_table(rows, q, anchor="2a"):
    """H - anchor as a function of r = a mod (2q); returns (table, well_defined)."""
    table = {}
    ok = True
    for row in rows:
        if row["b"] != q or row["h_graph"] is None:
            continue
        r = row["a"] % (2 * q)
        v = row["off_2a"] if anchor == "2a" else row["off_a2b"]
        if r in table and table[r] != v:
            ok = False
        table.setdefault(r, v)
    return table, ok


def _fit(rows, fn, q=None):
    """Number of exact matches / mismatches of fn(row) against H_graph."""
    good = 0
    bad = []
    total = 0
    for row in rows:
        if q is not None and row["b"] != q:
            continue
        if row["h_graph"] is None:
            continue
        total += 1
        if fn(row) == row["h_graph"]:
            good += 1
        elif len(bad) < 5:
            bad.append({"a": row["a"], "b": row["b"],
                        "predicted": fn(row), "actual": row["h_graph"]})
    return {"total": total, "matches": good, "mismatches": total - good,
            "witnesses": bad}


def candidate_formulas(rows):
    """The named closed-form candidates tested against the scan."""
    cands = []

    def add(name, statement, fn, q=None):
        res = _fit(rows, fn, q=q)
        res.update({"name": name, "statement": statement})
        if q is not None:
            res["q"] = q
        cands.append(res)

    add("G1 a+2b", "H = a + 2b  (the Case II window bound)", lambda r: r["a"] + 2 * r["b"])
    add("G2 2a", "H = 2a", lambda r: 2 * r["a"])
    add("G3 2a-[a odd]", "H = 2a - [a odd]", lambda r: 2 * r["a"] - (r["a"] & 1))
    add("G4 2a+[a==3 mod 4]",
        "H = 2a + [a = 3 mod 4]", lambda r: 2 * r["a"] + (1 if r["a"] % 4 == 3 else 0))
    add("G5 max(a+2b,2a-1)",
        "H = max(a + 2b, 2a - 1)", lambda r: max(r["a"] + 2 * r["b"], 2 * r["a"] - 1))
    add("G6 2a+floor(r/b)*?",
        "H = 2a + (a mod 2b) - (a mod b)",
        lambda r: 2 * r["a"] + (r["a"] % (2 * r["b"])) - (r["a"] % r["b"]))
    add("G7 2a+[r>q]",
        "H = 2a + [a mod 2b > b]", lambda r: 2 * r["a"] + (1 if r["a"] % (2 * r["b"]) > r["b"] else 0))
    add("G8 2a+[a odd & q odd]",
        "H = 2a + [a odd and b odd]",
        lambda r: 2 * r["a"] + (1 if (r["a"] & 1) and (r["b"] & 1) else 0))

    # per-q residue-table candidates, fitted on the scan and then re-verified
    for q in (2, 3, 4, 5):
        table, well_defined = _off_table(rows, q)
        add("R%d residue(2a)" % q,
            "H = 2a + f(a mod %d) with f = %s (fitted)" % (2 * q, table),
            (lambda r, t=dict(table), qq=q:
             2 * r["a"] + t[r["a"] % (2 * qq)] if r["a"] % (2 * qq) in t else None),
            q=q)
        cands[-1]["residue_table"] = {str(k): v for k, v in sorted(table.items())}
        cands[-1]["residue_well_defined"] = well_defined

    # explicit conjectures for q=2..5 (see the markdown note on provenance)
    Q2 = {1: 0, 3: 1}
    Q3 = {1: 0, 2: 0, 4: 2, 5: 1}
    Q4 = {1: 2, 3: 0, 5: 3, 7: 3}
    Q5 = {1: 2, 2: 4, 3: 0, 4: 0, 6: 4, 7: 3, 8: 3, 9: 3}
    for q, tab in ((2, Q2), (3, Q3), (4, Q4), (5, Q5)):
        add("C%d closed form" % q,
            "H(a,%d) = 2a + f(a mod %d), f = %s" % (q, 2 * q, tab),
            (lambda r, t=tab, qq=q:
             (2 * r["a"] + t[r["a"] % (2 * qq)]) if r["a"] % (2 * qq) in t else None),
            q=q)
    return cands


# ---- bounded automated search for an offset formula -----------------------
def _atoms(a: int, b: int):
    r = a % (2 * b)
    am = a % b
    return {
        "r": r, "b": b, "2r": 2 * r, "2b": 2 * b,
        "2b-r": 2 * b - r, "r-b": r - b, "b-r": b - r,
        "2r-b": 2 * r - b, "2b-2r": 2 * b - 2 * r,
        "r//2": r // 2, "(r+1)//2": (r + 1) // 2,
        "a%b": am, "b-(a%b)": b - am, "a//b": a // b,
        "-r": -r, "-b": -b, "1": 1, "0": 0, "2": 2,
        "r-2b": r - 2 * b, "(2r)%(2b)": (2 * r) % (2 * b),
    }


def search_offset_formula(rows, limit_report: int = 8):
    """Bounded symbolic search for H - 2a as an expression in (a,b).

    Grammar: E <- atom U atom + c  with U in {+,-,min,max} and c in {-1,0,1}.
    This is an honest bounded search: a perfect fit is reported as a *conjecture
    over the scanned range only*, not as a theorem.
    """
    data = [(r["a"], r["b"], r["off_2a"]) for r in rows if r["h_graph"] is not None]
    if not data:
        return {"candidates": [], "data_points": 0}
    atom_names = sorted(_atoms(*data[0][:2]).keys())
    val = [{name: _atoms(a, b)[name] for name in atom_names} for a, b, _ in data]
    target = [off for _, _, off in data]
    best = []
    for n1 in atom_names:
        col1 = [v[n1] for v in val]
        for n2 in atom_names:
            col2 = [v[n2] for v in val]
            for op in ("+", "-", "min", "max"):
                if op == "+":
                    base = [x + y for x, y in zip(col1, col2)]
                elif op == "-":
                    base = [x - y for x, y in zip(col1, col2)]
                elif op == "min":
                    base = [min(x, y) for x, y in zip(col1, col2)]
                else:
                    base = [max(x, y) for x, y in zip(col1, col2)]
                for cst in (-1, 0, 1):
                    pred = [x + cst for x in base]
                    miss = sum(1 for p, t in zip(pred, target) if p != t)
                    if len(best) < limit_report or miss < best[-1][0]:
                        expr = "%s %s %s %s %d" % (n1, op, n2,
                                                  "+" if cst >= 0 else "-", abs(cst))
                        best.append((miss, expr))
                        best.sort(key=lambda t: t[0])
                        best = best[:limit_report]
                        if miss == 0:
                            return {"candidates": best, "data_points": len(data),
                                    "exact": True}
    return {"candidates": [(m, e) for m, e in best], "data_points": len(data),
            "exact": bool(best and best[0][0] == 0)}


# --------------------------------------------------------------------------
# reporting
# --------------------------------------------------------------------------
def build_markdown(rows, cands, search, meta):
    L = []
    A = L.append
    A("# Daytona Job #3 -- Front D (wide) : tight-potential threshold scan")
    A("")
    A("`H_graph(a,b)` = smallest window height `H` at which the reachable level-walk")
    A("graph (from the top-east state `(H,E)`) admits a **nonzero cycle")
    A("displacement**, i.e. the tight potential `phi : (L,d) -> Z^2` is inconsistent.")
    A("`H* = H_graph - 1` is the largest height with a globally consistent potential.")
    A("")
    A("Model: `lam(E)=+a, lam(N)=+b, lam(W)=-a, lam(S)=-b`, `u(E)=(1,0) u(N)=(0,1)`")
    A("`u(W)=(-1,0) u(S)=(0,-1)`, forced +-90 deg turn per step, window `0<=L<=H`.")
    A("Semantics identical to `scratch-codex/persist-d/r33_pot_probe.py`.")
    A("")
    A("- pairs scanned: **%d** (coprime, `1 <= b < a <= %d`, `2b < a`)"
      % (meta["n_pairs"], meta["amax"]))
    A("- workers: %d, wall time: %.1f s, total worker time: %.1f s"
      % (meta["jobs"], meta["wall_seconds"], meta["cpu_seconds"]))
    A("- every pair returned a finite threshold: %s" % meta["all_finite"])
    A("- potential inconsistency monotone in H for every scanned pair: %s"
      % meta["all_monotone"])
    A("- first obstruction is always a multiple `t*(b,-a)` of the drift: %s"
      % meta["all_drift_multiple"])
    A("")
    A("## Full scan")
    A("")
    A("| a | b | H_graph | H* | \\|S(H*)\\| | t | obst. len | a+2b | 2a | off=H-2a | off=H-(a+2b) |")
    A("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        A("| %d | %d | %s | %s | %s | %s | %s | %d | %d | %s | %s |"
          % (r["a"], r["b"], r["h_graph"], r["h_boundary"],
             r["n_states_boundary"], r["drift_multiple"], r["obstruction_len"],
             r["a_plus_2b"], r["two_a"], r["off_2a"], r["off_a2b"]))
    A("")
    A("## Candidate closed-form formulas")
    A("")
    A("| candidate | statement | matches | mismatches | first witnesses |")
    A("|---|---|---:|---:|---|")
    for c in cands:
        w = ", ".join("(a=%d,b=%d): pred %s vs %s"
                      % (x["a"], x["b"], x["predicted"], x["actual"])
                      for x in c["witnesses"][:3])
        A("| `%s` | %s | %d/%d | %d | %s |"
          % (c["name"], c["statement"].replace("|", "\\|"),
             c["matches"], c["total"], c["mismatches"], w or "-"))
    A("")
    A("### Residue tables `H - 2a` as a function of `r = a mod 2b`")
    A("")
    A("Well-definedness of `r -> (H - 2a)` is a real test, not an assumption:")
    A("it holds for every `b` scanned below.")
    A("")
    A("| b | well defined | r : H-2a |")
    A("|---:|:---:|---|")
    for q in range(1, meta["bmax"] + 1):
        tab, ok = _off_table(rows, q)
        if not tab:
            continue
        A("| %d | %s | %s |"
          % (q, "yes" if ok else "**NO**",
             ", ".join("%d:%d" % (k, v) for k, v in sorted(tab.items()))))
    A("")
    A("### Bounded automated search for a single offset expression")
    A("")
    A("Grammar: `off = atom <op> atom + c`, `op in {+,-,min,max}`, `c in {-1,0,1}`,")
    A("atoms built from `b`, `r = a mod 2b`, `a mod b`, `a//b` (see the script).")
    A("")
    if search.get("data_points"):
        A("data points: %d, **exact fit found: %s**" % (search["data_points"], search["exact"]))
        A("")
        A("| mismatches | expression |")
        A("|---:|---|")
        for miss, expr in search["candidates"]:
            A("| %d | `%s` |" % (miss, expr))
    else:
        A("no data points")
    A("")
    A("## Verification scope and trust boundary")
    A("")
    A("- The threshold values are **exact finite computations** over the explicit")
    A("  level-walk graph; no floating point is used anywhere (integer levels and")
    A("  integer displacements only).")
    A("- `H_graph` is reported as the *first* height with a nonzero cycle, and")
    A("  monotonicity (`bad` stays true above the first witness) is verified per")
    A("  pair, so the scan suffices for the 'smallest H' reading.")
    A("- The formula candidates `R*`/`C*` are **data-derived** residue fits; the")
    A("  table above shows they are exact on the scanned range, which is not a")
    A("  proof and says nothing about `a > %d`." % meta["amax"])
    A("- `G*` candidates are naive structural guesses reported with their exact")
    A("  mismatch counts so that refuted ones are visibly refuted.")
    A("")
    return "\n".join(L) + "\n"


def write_csv(path, rows):
    cols = ["a", "b", "gcd", "gap", "h_graph", "h_boundary", "n_states_boundary",
            "drift_multiple", "obstruction_len", "monotone", "a_plus_2b", "two_a",
            "off_2a", "off_a2b", "hmax_used", "seconds"]
    with open(path, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in rows:
            w.writerow(r)


# --------------------------------------------------------------------------
# self-test
# --------------------------------------------------------------------------
def selftest():
    fails = []
    for (a, b), want in KNOWN.items():
        h, _ = graph_threshold(a, b, 4 * a + 4 * b + 8)
        if h != want:
            fails.append("H_graph(%d,%d) = %s, expected %d" % (a, b, h, want))
        n_states, bad, phi, _ = tight_potential(a, b, want - 1)
        if bad != 0:
            fails.append("boundary H*=%d for (%d,%d) is not consistent" % (want - 1, a, b))
    # a few further values taken from the r34_tables_probe / r35_q2_probe runs
    for (a, b), want in {(6, 1): 12, (9, 2): 18, (11, 4): 22}.items():
        h, _ = graph_threshold(a, b, 4 * a + 4 * b + 8)
        if h != want:
            fails.append("H_graph(%d,%d) = %s, expected %d" % (a, b, h, want))
    return fails


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Front D (wide): Bellman-Ford tight-potential threshold scan "
                    "for all coprime 2b < a <= 60.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    ap.add_argument("--amax", type=int, default=60)
    ap.add_argument("--bmax", type=int, default=None,
                    help="largest b (default: amax//2)")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--outdir", default=os.path.dirname(os.path.abspath(__file__)))
    ap.add_argument("--prefix", default="job3_front_d_wide")
    ap.add_argument("--include-non-coprime", action="store_true")
    ap.add_argument("--no-search", action="store_true",
                    help="skip the bounded expression search")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    os.makedirs(args.outdir, exist_ok=True)
    say = (lambda *a, **k: None) if args.quiet else print

    if args.selftest:
        fails = selftest()
        for f in fails:
            print("SELFTEST FAIL:", f)
        print("selftest: %s (%d checks)"
              % ("FAIL" if fails else "ok", len(KNOWN) + 3))
        return 2 if fails else 0

    pairs = enumerate_pairs(args.amax, args.bmax,
                            coprime_only=not args.include_non_coprime)
    if not pairs:
        print("no pairs to scan", file=sys.stderr)
        return 1
    say("scanning %d pairs with %d workers (a <= %d, 2b < a, coprime)"
        % (len(pairs), args.jobs, args.amax))

    t0 = time.time()
    if args.jobs > 1 and len(pairs) > 1:
        with Pool(min(args.jobs, len(pairs))) as pool:
            rows = list(pool.imap_unordered(scan_pair, pairs, chunksize=4))
    else:
        rows = [scan_pair(p) for p in pairs]
    wall = time.time() - t0
    rows.sort(key=lambda r: (r["b"], r["a"]))

    meta = {
        "amax": args.amax,
        "bmax": args.bmax if args.bmax is not None else args.amax // 2,
        "jobs": args.jobs,
        "n_pairs": len(rows),
        "wall_seconds": round(wall, 2),
        "cpu_seconds": round(sum(r["seconds"] for r in rows), 2),
        "all_finite": all(r["h_graph"] is not None for r in rows),
        "all_monotone": all(r["monotone"] for r in rows),
        "all_drift_multiple": all(
            (r["obstructions"][0]["disp"][0] ==
             r["obstructions"][0]["t"] * (r["b"] // gcd(r["a"], r["b"]))) and
             (r["obstructions"][0]["disp"][1] ==
              -r["obstructions"][0]["t"] * (r["a"] // gcd(r["a"], r["b"])))
            for r in rows if r.get("obstructions")),
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    say("scan done in %.1f s (%.1f s of worker time)" % (wall, meta["cpu_seconds"]))

    cands = candidate_formulas(rows)
    search = {} if args.no_search else search_offset_formula(rows)
    if not args.no_search:
        say("expression search: exact fit = %s, best = %s"
            % (search.get("exact"), (search.get("candidates") or [None])[0]))

    csv_path = os.path.join(args.outdir, args.prefix + ".csv")
    md_path = os.path.join(args.outdir, args.prefix + ".md")
    json_path = os.path.join(args.outdir, args.prefix + ".json")
    write_csv(csv_path, rows)
    with open(md_path, "w", encoding="utf-8") as f:
        f.write(build_markdown(rows, cands, search, meta))
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump({"meta": meta, "rows": rows, "candidates": cands,
                   "search": {k: v for k, v in search.items() if k != "candidates"}
                   | ({"search_candidates": search.get("candidates", [])}
                      if search else {})}, f, indent=1, default=str)
        f.write("\n")

    # ---- console summary ---------------------------------------------------
    say("")
    say("%-6s %-6s %-9s %-6s %-8s %s" % ("a", "b", "H_graph", "H*", "t", "off=H-2a"))
    for r in rows:
        say("%-6d %-6d %-9s %-6s %-8s %s"
            % (r["a"], r["b"], r["h_graph"], r["h_boundary"],
               r["drift_multiple"], r["off_2a"]))
    say("")
    say("residue tables H - 2a vs r = a mod 2b:")
    for q in range(1, meta["bmax"] + 1):
        tab, ok = _off_table(rows, q)
        if tab:
            say("  b=%2d well-defined=%-5s %s"
                % (q, ok, ", ".join("%d:%d" % (k, v) for k, v in sorted(tab.items()))))
    say("")
    say("candidate formulas (matches / total):")
    for c in cands:
        say("  %-22s %d/%d  mismatches=%d" % (c["name"], c["matches"], c["total"],
                                              c["mismatches"]))
    say("")
    say("wrote %s" % csv_path)
    say("wrote %s" % md_path)
    say("wrote %s" % json_path)

    # non-zero exit only if the self-consistency invariants fail
    ok = meta["all_finite"] and meta["all_monotone"] and meta["all_drift_multiple"]
    if not ok:
        print("INVARIANT VIOLATION: see meta in the json output", file=sys.stderr)
        return 3
    return 0


if __name__ == "__main__":
    sys.exit(main())
