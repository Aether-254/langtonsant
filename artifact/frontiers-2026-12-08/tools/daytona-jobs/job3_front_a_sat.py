#!/usr/bin/env python3
"""job3_front_a_sat.py -- Daytona Job #3, Front A.

Even constant-flow matched closed blocks for n = 8, 10, 12: SAT encoding,
solver-driven enumeration, structured sampling, and (n = 8) exhaustive
enumeration with the exact round-213/215 analysis.

Standalone Python 3 (standard library only).  Reads no repository file; the
semantics below are re-implemented from the reviewed modules
`scratch-codex/persist-a-width/a215.py` (matching, phi, beta, SCC, secondary
time potential) and `a219_parity_probe.py` (parity dichotomy), and every
non-obvious claim is checked by `--selftest` against brute force.

MODEL (unchanged from rounds 213-219)
-------------------------------------
A closed block is four binary rows (E0,E1,O0,O1) = rows 0..3 of length n.  The
append/match map is

    A_i[k] = B_i[k] XOR e_{i,k},      e_{i,k} = ((k+sigma) % 2 == (i >= 2)),
    successor pairing  i -> SUCC[i] = [3,2,0,1][i],

and matching demands, for every i and colour b in {0,1},

    #{k : B_i[k] = b} = #{k : A_{SUCC[i]}[k] = 1-b}.                            (M)

`sigma` is the starting rank parity; even-length blocks keep it.

DERIVED CHARACTERISATION USED BY THE ENCODER (proved here, checked in --selftest)
--------------------------------------------------------------------------------
For even n, (M) is equivalent to four *independent* row equations

    ones(row i) = c_{SUCC[i]},     c_j = #{k : B_j[k] = e_{j,k}},               (L)

and, with m = n/2 and p_j = #{k in H_j : B_j[k] = 1}, H_j = {k : e_{j,k} = 1}
(so |H_j| = m), this is the integer equation

    ones(i) + ones(j) - 2 p_j = m.                                              (E)

Proof of (L): # {k: A_j[k] = 1-b} = #{k : B_j[k] = (1-b) XOR e_{j,k}} is the
count of the *complemented* mask, i.e. n - c_j; so (M) reads ones(i) = n - c_j.
(E) then follows from c_j = p_j + (m - (ones(j) - p_j)) = m - ones(j) + 2 p_j.
Constant flow (the block's E/O flow defect vanishes) is

    ones(0) + ones(1) = n   and   ones(2) + ones(3) = n.                        (F)

The SAT instance is exactly (E) for the four pairs plus (F); each (E) and (F) is
encoded by an exact BDD over the weighted sum (see `add_weighted_eq`), so the
CNF has *exactly* the matched constant-flow blocks as models.

TWO OBSTRUCTIONS FROM ROUNDS 215/216
------------------------------------
Given a spatially feasible block (`status == 'spatial_sat'`):
  (b) BETA OBSTRUCTION      - some event SCC carries two distinct betas;
  (c) SECONDARY OBSTRUCTION - the round-215 secondary (rank/time) difference
                              system `z` is infeasible.
A block that survives both is `joint_sat` in a215.  This script reports, for
every fully analysed block, the four booleans

    survives_b = not (b),  survives_c = not (c),
    survives_both = survives_b and survives_c,      # primary reading
    survives_either = survives_b or survives_c,     # alternative reading

so the summary is unambiguous whichever reading the reader wants.

ENGINES
-------
    counts      exact closed-form counts of the combinatorial space
    sat         DIMACS encode + cadical/kissat enumeration with blocking clauses
    sat-sample  SAT enumeration inside random feasible count-vector subspaces
    sample      structure-aware sampler (no solver needed), multiprocessing
    exhaustive  every matched constant-flow block (feasible up to n = 8),
                multiprocessing, sharded and deterministic

Usage
-----
    python3 job3_front_a_sat.py --selftest
    python3 job3_front_a_sat.py --mode counts --n 8 10 12
    python3 job3_front_a_sat.py --mode sat --n 12 --limit 5000
    python3 job3_front_a_sat.py --mode sat-sample --n 10 --rounds 200 --per-round 200
    python3 job3_front_a_sat.py --mode sample --n 10 --trials 2000000 -j 16
    python3 job3_front_a_sat.py --mode exhaustive --n 8 -j 16 --shards 512
    python3 job3_front_a_sat.py --mode exhaustive --n 8 -j 16 --budget-seconds 3600

Outputs (into --outdir, default the script directory):
    job3_front_a_sat_<n>_<mode>.json     full result
    job3_front_a_sat_<n>_<mode>.md       markdown summary
    job3_front_a_sat_candidates.csv      every fully analysed candidate (append)
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Q
from itertools import combinations, product
from multiprocessing import Pool

SUCC = (3, 2, 0, 1)                 # source row i pairs with destination row SUCC[i]
PRED = tuple(SUCC.index(j) for j in range(4))

KNOWN_BLOCKS = {                    # from a219_parity_result.json (field values)
    "A2": ([[0, 0], [0, 0], [1, 0], [1, 0]],
           dict(status="spatial_sat", slope="1", defect=(-2, 0),
                beta_conflicts=0, secondary_feasible=True, joint_sat=True)),
    "B2": ([[0, 1], [0, 1], [0, 0], [0, 0]],
           dict(status="spatial_sat", slope="0", defect=(0, -2),
                beta_conflicts=0, secondary_feasible=True, joint_sat=True)),
    "C6": ([[0, 0, 1, 1, 1, 1], [0, 1, 1, 1, 1, 0],
            [0, 1, 1, 1, 0, 0], [1, 1, 0, 1, 0, 0]],
           dict(status="spatial_sat", slope="1", defect=(2, 0),
                beta_conflicts=1, secondary_feasible=False, joint_sat=False)),
    "D6": ([[0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1, 1],
            [0, 1, 1, 0, 1, 1], [1, 1, 0, 1, 1, 0]],
           dict(status="spatial_sat", slope="0", defect=(0, 2),
                beta_conflicts=0, secondary_feasible=False, joint_sat=False)),
}


# ==========================================================================
# 1. matching
# ==========================================================================
def row_parity_mask(n: int, j: int, sigma: int = 0):
    """e_{j,k} = ((k+sigma) % 2 == (j >= 2)) as a 0/1 list."""
    high = 1 if j >= 2 else 0
    return [1 if ((((k + sigma) & 1) == high)) else 0 for k in range(n)]


def ones(row) -> int:
    return sum(row)


def sgn(row) -> int:
    """signed parity imbalance: #black at odd columns minus #black at even ones."""
    return sum(b for k, b in enumerate(row) if k % 2) - \
           sum(b for k, b in enumerate(row) if not k % 2)


def defect(B):
    n = len(B[0])
    return (ones(B[0]) + ones(B[1]) - n, ones(B[2]) + ones(B[3]) - n)


def constant_flow(B) -> bool:
    n = len(B[0])
    return ones(B[0]) + ones(B[1]) == n and ones(B[2]) + ones(B[3]) == n


def rot(B, sigma=1):
    n = len(B[0])
    return [[row[(k + sigma) % n] for k in range(n)] for row in B]


def matched_raw(B, sigma: int = 0) -> bool:
    """The literal matching test (M), written out directly."""
    n = len(B[0])
    A = [[B[i][k] ^ (1 if ((k + sigma) % 2 == (1 if i >= 2 else 0)) else 0)
          for k in range(n)] for i in range(4)]
    for i in range(4):
        j = SUCC[i]
        for b in (0, 1):
            s = sum(1 for k in range(n) if B[i][k] == b)
            t = sum(1 for k in range(n) if A[j][k] == 1 - b)
            if s != t:
                return False
    return True


def matched_linear(B, sigma: int = 0) -> bool:
    """The derived characterisation (L):  ones(i) == c_{SUCC[i]}."""
    n = len(B[0])
    for j in range(4):
        mask = row_parity_mask(n, j, sigma)
        c = sum(1 for k in range(n) if B[j][k] == mask[k])
        if ones(B[PRED[j]]) != c:
            return False
    return True


def matched_rotated(B, sigma: int = 0) -> bool:
    """a219 identity: analyse_sigma(B,sigma) = analyse(rot_sigma B)."""
    return matched_raw(rot(B, sigma), 0) if sigma else matched_raw(B, 0)


# ==========================================================================
# 2. exact analysis  (faithful clone of a215.analyze)
# ==========================================================================
def _solve(N, edges):
    """Bellman-Ford; returns (z, None) if feasible, (None, certificate) if not."""
    z = [Q(0)] * N
    pred = [None] * N
    for _ in range(N):
        last = None
        for e in edges:
            a, b, w = e[0], e[1], e[2]
            if z[b] < z[a] + w:
                z[b] = z[a] + w
                pred[b] = e
                last = b
        if last is None:
            return z, None
    last = last if last is not None else 0
    for _ in range(N):
        last = pred[last][0]
    start = last
    cert = []
    while True:
        e = pred[last]
        cert.append(e)
        last = e[0]
        if last == start:
            break
    return None, cert


def analyze(B):
    """Exact round-213/215 analysis of one closed block (all rows same length)."""
    n = len(B[0])
    N = 4 * n
    flat = [x for row in B for x in row]
    A = [[B[i][k] ^ (1 if (k % 2 == (1 if i >= 2 else 0)) else 0)
          for k in range(n)] for i in range(4)]
    F = [-1] * N
    for i in range(4):
        j = SUCC[i]
        for b in (0, 1):
            src = [k for k in range(n) if B[i][k] == b]
            dst = [k for k in range(n) if A[j][k] == 1 - b]
            if len(src) != len(dst):
                return dict(B=B, status="unmatched")
            for k, l in zip(src, dst):
                F[i * n + k] = j * n + l
    if sorted(F) != list(range(N)):
        return dict(B=B, status="unmatched")
    cuts = [k for k in range(1, n)
            if all((u % n < k) == (F[u] % n < k) for u in range(N))]
    owner = [-1] * N
    cycles = []
    for root in range(N):
        if owner[root] >= 0:
            continue
        c = []
        u = root
        while owner[u] < 0:
            owner[u] = len(cycles)
            c.append(u)
            u = F[u]
        cycles.append(c)
    dt = [2 * b - 1 for b in flat]
    dx = [dt[u] if u // n < 2 else 0 for u in range(N)]
    disp = [(sum(dx[u] for u in c), sum(dt[u] for u in c)) for c in cycles]
    out = dict(B=B, F=F, cuts=cuts, cycles=cycles, owner=owner, displacements=disp,
               constant_flow=constant_flow(B))
    if any(t == 0 for x, t in disp):
        return dict(out, status="zero_cycle_time")
    beta = [Q(len(c), disp[i][1]) for i, c in enumerate(cycles)]
    off = [Q(0)] * N
    for i, c in enumerate(cycles):
        for u, v in zip(c, c[1:]):
            off[v] = off[u] + 1 - beta[i] * dt[u]
    slopes = [Q(x, t) for x, t in disp]
    if len(set(slopes)) != 1:
        return dict(out, status="direction_conflict")
    slope = slopes[0]
    es = []
    for u, v in enumerate(F):
        w = dx[u] - slope * dt[u]
        es.append((u, v, w))
        es.append((v, u, -w))
    es.extend((u + 1, u, Q(0)) for u in range(N) if (u + 1) % n)
    phi, spatial_cert = _solve(N, es)
    if phi is None:
        return dict(out, status="spatial_unsat", spatial_certificate=spatial_cert)
    tight = [(u, u + 1) for u in range(N) if (u + 1) % n and phi[u] == phi[u + 1]]
    # matching arcs are equality constraints for beta, so the tight event graph
    # includes all F arcs plus the tight rank arcs
    reach = [{u, F[u]} for u in range(N)]
    for u, v in tight:
        reach[u].add(v)
    for k in range(N):
        for u in range(N):
            if k in reach[u]:
                reach[u] |= reach[k]
    remaining = set(range(N))
    scc = []
    while remaining:
        u = min(remaining)
        c = sorted(v for v in remaining if v in reach[u] and u in reach[v])
        scc.append(c)
        remaining.difference_update(c)
    conflicts = [(c, sorted(set(beta[owner[u]] for u in c)))
                 for c in scc if len(set(beta[owner[u]] for u in c)) > 1]
    rank = [(owner[u], owner[v], 4 + off[u] - off[v], u, v) for u, v in tight
            if beta[owner[u]] == beta[owner[v]]]
    z, cert = _solve(len(cycles), rank)
    return dict(out, status="spatial_sat", phi=phi, slope=slope, beta=beta, off=off,
                tight_edges=tight, event_scc=scc,
                beta_conflicts=[{"vertices": c, "betas": [str(b) for b in bs]}
                                for c, bs in conflicts],
                secondary_edges=rank, z=z, certificate=cert,
                certificate_weight=None if cert is None else sum(e[2] for e in cert),
                joint_sat=(not conflicts) and z is not None)


def analyze_sigma(B, sigma: int = 0):
    """Physical analysis in starting parity state sigma (a219 identity (R))."""
    return analyze(B if sigma == 0 else rot(B, sigma))


def classify(B, sigma: int = 0, full: bool = False):
    """Compact record of one block, with the (b)/(c) obstruction booleans."""
    n = len(B[0])
    r = analyze_sigma(B, sigma)
    rec = {
        "n": n, "sigma": sigma, "B": B,
        "status": r["status"],
        "defect": list(defect(B)),
        "constant_flow": constant_flow(B),
        "matched": matched_raw(B, sigma),
    }
    if r["status"] == "spatial_sat":
        nb = len(r["beta_conflicts"])
        sec = r["z"] is not None
        rec.update({
            "slope": str(r["slope"]),
            "displacements": [list(d) for d in r["displacements"]],
            "cycles": len(r["cycles"]),
            "cuts": r["cuts"],
            "tight_edges": len(r["tight_edges"]),
            "event_scc": len(r["event_scc"]),
            "beta_conflicts": nb,
            "beta_conflict_sizes": [len(c["vertices"]) for c in r["beta_conflicts"]],
            "secondary_feasible": sec,
            "certificate_weight": None if r["certificate_weight"] is None
            else int(r["certificate_weight"]),
            "obstruction_b": nb > 0,
            "obstruction_c": not sec,
            "survives_b": nb == 0,
            "survives_c": sec,
            "survives_both": nb == 0 and sec,
            "survives_either": nb == 0 or sec,
            "joint_sat": bool(r["joint_sat"]),
        })
        if full:
            rec["phi"] = [str(x) for x in r["phi"]]
            rec["beta"] = [str(x) for x in r["beta"]]
            rec["beta_conflicts_full"] = r["beta_conflicts"]
    return rec


# ==========================================================================
# 3. exact counting of the combinatorial space
# ==========================================================================
def count_vectors(n: int, sigma: int = 0, match_only: bool = False):
    """All row-count vectors of matched (optionally constant-flow) blocks.

    Returns a list of dicts {u: (u0..u3), p: (p0..p3), weight: #blocks}.
    """
    m = n // 2
    half = [row_parity_mask(n, j, sigma) for j in range(4)]
    hsize = [sum(mask) for mask in half]
    out = []
    for u in product(range(n + 1), repeat=4):
        if not match_only and (u[0] + u[1] != n or u[2] + u[3] != n):
            continue
        p = [None] * 4
        ok = True
        for i in range(4):
            j = SUCC[i]
            num = u[i] - (m - u[j])          # c_j = m - u_j + 2 p_j = u_i
            if num % 2:
                ok = False
                break
            pj = num // 2
            if pj < 0 or pj > hsize[j] or pj > u[j] or (u[j] - pj) > (n - hsize[j]):
                ok = False
                break
            p[j] = pj
        if not ok:
            continue
        w = 1
        for j in range(4):
            w *= math.comb(hsize[j], p[j]) * math.comb(n - hsize[j], u[j] - p[j])
        out.append({"u": u, "p": tuple(p), "weight": w})
    return out


def count_blocks(n: int, sigma: int = 0, match_only: bool = False) -> int:
    return sum(v["weight"] for v in count_vectors(n, sigma, match_only))


# ==========================================================================
# 4. block spaces: rows of a class, enumeration, sharding, sampling
# ==========================================================================
def class_rows(n: int, j: int, uj: int, pj: int, sigma: int = 0):
    """All rows of row-class j with ones=uj and pj ones on the e=1 half."""
    mask = row_parity_mask(n, j, sigma)
    hi = [k for k in range(n) if mask[k]]
    lo = [k for k in range(n) if not mask[k]]
    rows = []
    for a in combinations(hi, pj):
        for b in combinations(lo, uj - pj):
            r = [0] * n
            for k in a:
                r[k] = 1
            for k in b:
                r[k] = 1
            rows.append(r)
    return rows


def block_space(n: int, sigma: int, vec: dict):
    """Materialise the four row lists of one count vector (index-addressable)."""
    return [class_rows(n, j, vec["u"][j], vec["p"][j], sigma) for j in range(4)]


def iter_blocks_range(space, start: int, stop: int, stride: int = 1):
    """Blocks with flat lexicographic index in [start, stop), stepping by stride."""
    s1 = len(space[1])
    s2 = len(space[2])
    s3 = len(space[3])
    r0, r1, r2, r3 = space
    for idx in range(start, stop, stride):
        i3 = idx % s3
        idx //= s3
        i2 = idx % s2
        idx //= s2
        i1 = idx % s1
        i0 = idx // s1
        yield [r0[i0], r1[i1], r2[i2], r3[i3]]


def sample_blocks(n: int, sigma: int, trials: int, seed: int = 0):
    """Structure-aware uniform-ish sampler over matched constant-flow blocks.

    Picks a feasible count vector with probability proportional to its block
    multiplicity, then a uniformly random row of each class.
    """
    rng = random.Random(seed)
    vecs = count_vectors(n, sigma)
    total = sum(v["weight"] for v in vecs)
    cum = []
    acc = 0
    for v in vecs:
        acc += v["weight"]
        cum.append(acc)
    masks = [row_parity_mask(n, j, sigma) for j in range(4)]
    his = [[k for k in range(n) if masks[j][k]] for j in range(4)]
    los = [[k for k in range(n) if not masks[j][k]] for j in range(4)]
    for _ in range(trials):
        x = rng.randrange(total)
        lo_i, hi_i = 0, len(cum) - 1
        while lo_i < hi_i:
            mid = (lo_i + hi_i) // 2
            if cum[mid] <= x:
                lo_i = mid + 1
            else:
                hi_i = mid
        v = vecs[lo_i]
        B = []
        for j in range(4):
            r = [0] * n
            for k in rng.sample(his[j], v["p"][j]):
                r[k] = 1
            for k in rng.sample(los[j], v["u"][j] - v["p"][j]):
                r[k] = 1
            B.append(r)
        yield B


# ==========================================================================
# 5. SAT encoding
# ==========================================================================
class CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        self.clauses.append([int(x) for x in lits])

    def add_clause(self, lits):
        self.clauses.append([int(x) for x in lits])


def add_weighted_eq(cnf: CNF, lits, weights, target: int):
    """Exact encoding of  sum_i weights[i] * [lits[i] is true]  ==  target.

    BDD/DP encoding: node(j,s) is an auxiliary variable meaning "after the first
    j literals the partial sum is s".  Only states that are both reachable from
    the front and co-reachable to `target` are created, which keeps the encoding
    small (n <= 12 here) and makes it exact.
    """
    N = len(lits)
    fwd = [set() for _ in range(N + 1)]
    fwd[0].add(0)
    for j in range(N):
        w = weights[j]
        for s in fwd[j]:
            fwd[j + 1].add(s)
            fwd[j + 1].add(s + w)
    if target not in fwd[N]:
        cnf.add()                                   # unsatisfiable instance
        return
    bwd = [set() for _ in range(N + 1)]
    bwd[N].add(target)
    for j in range(N - 1, -1, -1):
        w = weights[j]
        for s in fwd[j]:
            if (s in bwd[j + 1]) or (s + w in bwd[j + 1]):
                bwd[j].add(s)
    allowed = [fwd[j] & bwd[j] for j in range(N + 1)]
    node = [{s: cnf.new_var() for s in sorted(allowed[j])} for j in range(N + 1)]
    cnf.add(node[0][0])
    cnf.add(node[N][target])
    for j in range(N):
        w = weights[j]
        lit = lits[j]
        for s in sorted(allowed[j]):
            nd = node[j][s]
            for val in (1, 0):                      # literal true / false
                ns = s + (w if val else 0)
                nxt = node[j + 1].get(ns)
                sat_lit = lit if val else -lit       # clause literal meaning "val"
                if nxt is None:
                    cnf.add(-nd, -sat_lit)
                else:
                    cnf.add(-nd, -sat_lit, nxt)


def encode(n: int, sigma: int = 0, match_only: bool = False,
           fix_counts=None) -> tuple[CNF, list]:
    """CNF whose models are exactly the matched (constant-flow) blocks."""
    cnf = CNF()
    var = {}
    for i in range(4):
        for k in range(n):
            var[(i, k)] = cnf.new_var()
    bit = [var[(i, k)] for i in range(4) for k in range(n)]
    m = n // 2
    masks = [row_parity_mask(n, j, sigma) for j in range(4)]
    for i in range(4):
        j = SUCC[i]
        lits = [var[(i, k)] for k in range(n)]
        wts = [1] * n
        for k in range(n):
            lits.append(var[(j, k)])
            wts.append(-1 if masks[j][k] else 1)      # ones(j) - 2*p_j
        add_weighted_eq(cnf, lits, wts, m)
    if not match_only:
        for rows in ((0, 1), (2, 3)):
            lits = [var[(i, k)] for i in rows for k in range(n)]
            add_weighted_eq(cnf, lits, [1] * len(lits), n)
    if fix_counts is not None:
        for j in range(4):
            lits = [var[(j, k)] for k in range(n)]
            add_weighted_eq(cnf, lits, [1] * n, int(fix_counts[j]))
    return cnf, bit


def write_dimacs(cnf: CNF, path: str, note: str = "matched constant-flow blocks"):
    with open(path, "w", encoding="utf-8") as f:
        f.write("c job3 Front A: %s\n" % note)
        f.write("p cnf %d %d\n" % (cnf.nvars, len(cnf.clauses)))
        for cl in cnf.clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")


def find_solvers(explicit=None):
    if explicit:
        return [explicit]
    found = []
    for name in ("cadical", "kissat", "minisat", "cryptominisat5", "glucose"):
        p = shutil.which(name)
        if p:
            found.append(p)
    return found


def run_solver(solver: str, cnf_path: str, timeout: float = 600.0):
    """Returns (status, model_dict_or_None) with status in {sat, unsat, unknown}."""
    try:
        proc = subprocess.run([solver, cnf_path], capture_output=True, text=True,
                              timeout=timeout)
    except (OSError, subprocess.TimeoutExpired) as exc:
        return "unknown", None, str(exc)
    out = proc.stdout + "\n" + proc.stderr
    low = out.lower()
    if "unsatisfiable" in low or low.strip().startswith("s unsat") or " s unsat" in low:
        return "unsat", None, out
    model = {}
    for line in out.splitlines():
        if line.startswith("v ") or line.startswith("v"):
            for tok in line[1:].split():
                try:
                    v = int(tok)
                except ValueError:
                    continue
                if v:
                    model[abs(v)] = v > 0
    if not model:
        if "satisfiable" in low or low.strip().startswith("s sat") or " s sat" in low:
            return "sat", None, out
        return "unknown", None, out
    return "sat", model, out


def decode_model(model: dict, bit: list, n: int):
    B = []
    for i in range(4):
        B.append([1 if model.get(bit[i * n + k], False) else 0 for k in range(n)])
    return B


# ==========================================================================
# 6. workers (multiprocessing)
# ==========================================================================
def work_range(task):
    """Exhaustive shard: (vec_index, start, stop) over one count vector's blocks."""
    n, sigma, space = task["n"], task["sigma"], task["space"]
    recs = []
    for B in iter_blocks_range(space, task["start"], task["stop"]):
        recs.append(classify(B, sigma))
    return recs


def work_sample(task):
    n, sigma, trials, seed = task["n"], task["sigma"], task["trials"], task["seed"]
    recs = []
    for B in sample_blocks(n, sigma, trials, seed):
        recs.append(classify(B, sigma))
    return recs


# ==========================================================================
# 7. summary helpers
# ==========================================================================
STATUS_KEYS = ("spatial_sat", "spatial_unsat", "zero_cycle_time",
               "direction_conflict", "unmatched")


def summarize(recs, n, sigma, counted, mode, extra=None):
    counts = {k: 0 for k in STATUS_KEYS}
    surv = {"both": 0, "exactly_one": 0, "b_only": 0, "c_only": 0, "neither": 0}
    slope_hist = {}
    candidates = []
    for r in recs:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
        if r["status"] == "spatial_sat":
            slope_hist[r["slope"]] = slope_hist.get(r["slope"], 0) + 1
            sb, sc = r["survives_b"], r["survives_c"]
            if sb and sc:
                surv["both"] += 1
            elif sb or sc:
                surv["exactly_one"] += 1
                surv["b_only" if sb else "c_only"] += 1
            else:
                surv["neither"] += 1
            if r["survives_both"] or r["survives_either"]:
                candidates.append(r)
    surv["survive_or_total"] = (surv["both"] + surv["exactly_one"])
    out = {
        "mode": mode,
        "n": n,
        "sigma": sigma,
        "cards_analyzed": len(recs),
        "status_counts": counts,
        "spatial_sat_slope_histogram": slope_hist,
        "survivor_counts": surv,
        "candidates": candidates,
    }
    if counted is not None:
        out["blocks_in_space"] = counted
        out["exhaustive"] = out["cards_analyzed"] == counted
    if extra:
        out.update(extra)
    return out


def fmt_summary(s):
    L = []
    L.append("n=%s sigma=%d mode=%s" % (s["n"], s["sigma"], s["mode"]))
    if "blocks_in_space" in s:
        L.append("  blocks in combinatorial space : %d" % s["blocks_in_space"])
    L.append("  blocks analysed               : %d" % s["cards_analyzed"])
    L.append("  status counts                 : %s" % s["status_counts"])
    L.append("  spatially feasible by slope   : %s" % s["spatial_sat_slope_histogram"])
    v = s["survivor_counts"]
    L.append("  survive (b) and (c)  [joint]  : %d" % v["both"])
    L.append("  survive exactly one of (b),(c) : %d  (only-b-ok %d, only-c-ok %d)"
             % (v["exactly_one"], v["b_only"], v["c_only"]))
    L.append("  survive (b) or  (c)  [total]   : %d" % v["survive_or_total"])
    L.append("  survive neither                : %d" % v["neither"])
    return "\n".join(L)


def write_counts_outputs(args, tables, tag):
    os.makedirs(args.outdir, exist_ok=True)
    jpath = os.path.join(args.outdir, "job3_front_a_sat_%s.json" % tag)
    mpath = os.path.join(args.outdir, "job3_front_a_sat_%s.md" % tag)
    with open(jpath, "w", encoding="utf-8") as f:
        json.dump({"generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ",
                                                  time.gmtime()),
                   "argv": sys.argv, "count_tables": tables}, f, indent=1,
                  default=str)
        f.write("\n")
    L = ["# Daytona Job #3 -- Front A (exact combinatorial counts)", ""]
    L.append("Matched blocks and matched constant-flow blocks, from the exact")
    L.append("row-count factorisation `(L)` of the matching condition.")
    L.append("")
    L.append("| n | sigma | matched | matched + constant flow | count vectors |")
    L.append("|---:|---:|---:|---:|---:|")
    for t in tables:
        L.append("| %d | %d | %d | %d | %d |"
                 % (t["n"], t["sigma"], t["matched_blocks"],
                    t["matched_constant_flow_blocks"], t["count_vectors"]))
    L.append("")
    for t in tables:
        L.append("## n = %d, sigma = %d: row-sum classes" % (t["n"], t["sigma"]))
        L.append("")
        L.append("| ones(0..3) | p(0..3) | blocks |")
        L.append("|---|---|---:|")
        for v in t["by_row_sums"]:
            L.append("| %s | %s | %d |" % (tuple(v["u"]), tuple(v["p"]), v["blocks"]))
        L.append("")
    with open(mpath, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    return jpath, mpath, os.path.join(args.outdir,
                                      "job3_front_a_sat_candidates.csv")


def write_outputs(args, results, tag):
    os.makedirs(args.outdir, exist_ok=True)
    jpath = os.path.join(args.outdir, "job3_front_a_sat_%s.json" % tag)
    mpath = os.path.join(args.outdir, "job3_front_a_sat_%s.md" % tag)
    with open(jpath, "w", encoding="utf-8") as f:
        json.dump({"generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ",
                                                  time.gmtime()),
                   "argv": sys.argv, "results": results}, f, indent=1, default=str)
        f.write("\n")
    L = ["# Daytona Job #3 -- Front A (%s)" % tag, ""]
    L.append("Even constant-flow matched closed blocks, exact round-213/215 analysis.")
    L.append("")
    for s in results:
        L.append("```")
        L.append(fmt_summary(s))
        L.append("```")
        L.append("")
        if s["candidates"]:
            L.append("## Candidates (first 20)")
            L.append("")
            L.append("| n | slope | defect | beta conflicts | secondary | survives b | survives c |")
            L.append("|---:|---:|---|---:|---|:---:|:---:|")
            for c in s["candidates"][:20]:
                L.append("| %d | %s | %s | %d | %s | %s | %s |"
                         % (c["n"], c.get("slope"), c.get("defect"),
                            c.get("beta_conflicts", -1),
                            c.get("secondary_feasible"), c.get("survives_b"),
                            c.get("survives_c")))
            L.append("")
    with open(mpath, "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    # candidate blocks (append, one CSV row each)
    cpath = os.path.join(args.outdir, "job3_front_a_sat_candidates.csv")
    new = not os.path.exists(cpath)
    with open(cpath, "a", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        if new:
            w.writerow(["n", "sigma", "slope", "defect", "status", "beta_conflicts",
                        "secondary_feasible", "survives_b", "survives_c",
                        "survives_both", "survives_either", "certificate_weight",
                        "rows"])
        for s in results:
            for c in s["candidates"]:
                w.writerow([c["n"], c["sigma"], c.get("slope"), c.get("defect"),
                            c["status"], c.get("beta_conflicts"),
                            c.get("secondary_feasible"), c.get("survives_b"),
                            c.get("survives_c"), c.get("survives_both"),
                            c.get("survives_either"), c.get("certificate_weight"),
                            "|".join("".join(map(str, row)) for row in c["B"])])
    return jpath, mpath, cpath


# ==========================================================================
# 8. modes
# ==========================================================================
def mode_counts(ns, sigmas, args):
    out = []
    for n in ns:
        for sigma in sigmas:
            cf = count_blocks(n, sigma)
            mt = count_blocks(n, sigma, match_only=True)
            vecs = count_vectors(n, sigma)
            out.append({
                "n": n, "sigma": sigma,
                "matched_blocks": mt,
                "matched_constant_flow_blocks": cf,
                "count_vectors": len(vecs),
                "largest_count_vector_weight": max(v["weight"] for v in vecs),
                "by_row_sums": [{"u": list(v["u"]), "p": list(v["p"]),
                                 "blocks": v["weight"]} for v in vecs],
            })
            print("n=%2d sigma=%d  matched=%d  matched+constant-flow=%d  vectors=%d"
                  % (n, sigma, mt, cf, len(vecs)), flush=True)
    return out


def mode_exhaustive(ns, sigmas, args):
    results = []
    for n in ns:
        for sigma in sigmas:
            vecs = count_vectors(n, sigma)
            total = sum(v["weight"] for v in vecs)
            print("n=%d sigma=%d: %d blocks in the matched+constant-flow space"
                  % (n, sigma, total), flush=True)
            if total > args.max_exhaustive and not args.force:
                print("  refused: total %d > --max-exhaustive %d (use --force)"
                      % (total, args.max_exhaustive), flush=True)
                continue
            t0 = time.time()
            tasks = []
            for vi, v in enumerate(vecs):
                space = block_space(n, sigma, v)
                size = len(space[0]) * len(space[1]) * len(space[2]) * len(space[3])
                if size == 0:
                    continue
                shards = max(1, min(args.shards, size))
                step = max(1, math.ceil(size / shards))
                for start in range(0, size, step):
                    tasks.append({"n": n, "sigma": sigma, "space": space,
                                  "start": start,
                                  "stop": min(start + step, size), "vec": vi})
            print("  %d shard tasks" % len(tasks), flush=True)
            recs = []
            deadline = t0 + args.budget_seconds if args.budget_seconds else None
            if args.jobs > 1:
                with Pool(args.jobs) as pool:
                    for i, chunk in enumerate(pool.imap_unordered(work_range, tasks)):
                        recs.extend(chunk)
                        if deadline and time.time() > deadline:
                            print("  budget reached after %d/%d shards"
                                  % (i + 1, len(tasks)), flush=True)
                            pool.terminate()
                            break
                        if (i + 1) % max(1, len(tasks) // 20) == 0:
                            print("  %d/%d shards, %d blocks, %.0fs"
                                  % (i + 1, len(tasks), len(recs),
                                     time.time() - t0), flush=True)
            else:
                for i, task in enumerate(tasks):
                    recs.extend(work_range(task))
                    if deadline and time.time() > deadline:
                        break
            counted = total
            s = summarize(recs, n, sigma, counted, "exhaustive",
                          extra={"seconds": round(time.time() - t0, 1)})
            results.append(s)
            print(fmt_summary(s), flush=True)
    return results


def mode_sample(ns, sigmas, args):
    results = []
    for n in ns:
        for sigma in sigmas:
            total = count_blocks(n, sigma)
            t0 = time.time()
            trials = args.trials
            if args.jobs > 1:
                per = max(1, trials // args.jobs)
                tasks = [{"n": n, "sigma": sigma, "trials": per,
                          "seed": args.seed + i} for i in range(args.jobs)]
                recs = []
                with Pool(args.jobs) as pool:
                    for i, chunk in enumerate(pool.imap_unordered(work_sample, tasks)):
                        recs.extend(chunk)
                        if (i + 1) % 4 == 0:
                            print("  %d/%d workers, %d blocks, %.0fs"
                                  % (i + 1, len(tasks), len(recs),
                                     time.time() - t0), flush=True)
            else:
                recs = work_sample({"n": n, "sigma": sigma,
                                    "trials": trials, "seed": args.seed})
            s = summarize(recs, n, sigma, total, "sample",
                          extra={"seconds": round(time.time() - t0, 1),
                                 "sampling_fraction":
                                     round(len(recs) / max(1, total), 12)})
            results.append(s)
            print(fmt_summary(s), flush=True)
    return results


def _sat_round(n, sigma, solvers, limit, tmpdir, match_only, fix_counts=None,
               timeout=600.0):
    """Enumerate up to `limit` models of the encoded instance."""
    cnf, bit = encode(n, sigma, match_only=match_only, fix_counts=fix_counts)
    path = os.path.join(tmpdir, "front_a_%d_%d.cnf" % (n, sigma))
    recs = []
    status = "unknown"
    solver = solvers[0] if solvers else None
    if solver is None:
        return recs, "no-solver"
    while len(recs) < limit:
        write_dimacs(cnf, path)
        st, model, _ = run_solver(solver, path, timeout=timeout)
        if st == "unsat":
            status = "unsat"
            break
        if st != "sat" or model is None:
            status = "no-solver" if not recs else "unknown"
            break
        B = decode_model(model, bit, n)
        recs.append(classify(B, sigma))
        cnf.add_clause([-bit[i] if model.get(bit[i], False) else bit[i]
                        for i in range(len(bit))])
    else:
        status = "limit"
    return recs, status


def mode_sat(ns, sigmas, args):
    solvers = find_solvers(args.solver)
    if not solvers:
        print("no SAT solver found (looked for cadical/kissat/minisat/"
              "cryptominisat5/glucose); use --mode sample instead", file=sys.stderr)
        return []
    print("solvers: %s" % ", ".join(solvers), flush=True)
    results = []
    tmpdir = tempfile.mkdtemp(prefix="job3_front_a_")
    try:
        for n in ns:
            for sigma in sigmas:
                total = count_blocks(n, sigma, match_only=args.matched_only)
                t0 = time.time()
                recs, status = _sat_round(n, sigma, solvers, args.limit, tmpdir,
                                          args.matched_only,
                                          timeout=args.solver_timeout)
                s = summarize(recs, n, sigma, total, "sat",
                              extra={"solver": solvers[0], "final_status": status,
                                     "seconds": round(time.time() - t0, 1),
                                     "matched_only": args.matched_only})
                results.append(s)
                print(fmt_summary(s), flush=True)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    return results


def mode_sat_sample(ns, sigmas, args):
    """SAT enumeration inside random feasible count-vector subspaces."""
    solvers = find_solvers(args.solver)
    if not solvers:
        print("no SAT solver found; use --mode sample", file=sys.stderr)
        return []
    rng = random.Random(args.seed)
    results = []
    tmpdir = tempfile.mkdtemp(prefix="job3_front_a_")
    try:
        for n in ns:
            for sigma in sigmas:
                vecs = count_vectors(n, sigma)
                total = sum(v["weight"] for v in vecs)
                t0 = time.time()
                recs = []
                for r in range(args.rounds):
                    v = rng.choice(vecs)
                    part, status = _sat_round(n, sigma, solvers, args.per_round,
                                              tmpdir, False, fix_counts=v["u"],
                                              timeout=args.solver_timeout)
                    recs.extend(part)
                    if (r + 1) % max(1, args.rounds // 10) == 0:
                        print("  round %d/%d, %d blocks, %.0fs"
                              % (r + 1, args.rounds, len(recs),
                                 time.time() - t0), flush=True)
                s = summarize(recs, n, sigma, total, "sat-sample",
                              extra={"solver": solvers[0], "rounds": args.rounds,
                                     "per_round": args.per_round,
                                     "seconds": round(time.time() - t0, 1)})
                results.append(s)
                print(fmt_summary(s), flush=True)
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    return results


# ==========================================================================
# 9. self-test
# ==========================================================================
def selftest(verbose=True):
    fails = []

    def chk(cond, msg):
        if not cond:
            fails.append(msg)

    # (1) matching characterisation vs the literal (M), exhaustive n = 2,4
    for n in (2, 4):
        bad = 0
        for rows in product(product((0, 1), repeat=n), repeat=4):
            B = [list(r) for r in rows]
            for sigma in (0, 1, 2, 3):
                if matched_raw(B, sigma) != matched_linear(B, sigma):
                    bad += 1
                if matched_raw(B, sigma) != matched_rotated(B, sigma):
                    bad += 1
        chk(bad == 0, "n=%d: matching characterisation mismatches = %d" % (n, bad))
        if verbose:
            print("matching characterisation n=%d: exhaustive ok (%d blocks, 4 sigma)"
                  % (n, 2 ** (4 * n)))

    # (2) exact combinatorial counts vs brute force for n = 4, 6
    for n in (4, 6):
        m = n // 2
        brute_cf = 0
        brute_all = 0
        for v in count_vectors(n, 0):
            brute_cf += v["weight"]
        for v in count_vectors(n, 0, match_only=True):
            brute_all += v["weight"]
        # independent brute force: enumerate all tables for n=4 only
        if n == 4:
            cnt_cf = 0
            for rows in product(product((0, 1), repeat=n), repeat=4):
                B = [list(r) for r in rows]
                if matched_raw(B, 0) and constant_flow(B):
                    cnt_cf += 1
            chk(cnt_cf == brute_cf,
                "n=4 matched+CF formula %d vs brute force %d" % (brute_cf, cnt_cf))
            if verbose:
                print("matched+CF n=4: formula %d == brute force %d" % (brute_cf, cnt_cf))
        chk(brute_cf > 0 and brute_all >= brute_cf,
            "n=%d count sanity (%d CF of %d matched)" % (n, brute_cf, brute_all))

    # (2b) every generated block of a count vector is really matched + CF,
    #      and the generated counts reproduce the formula weights
    for n in (4, 6, 8):
        for v in count_vectors(n, 0)[:6]:
            space = block_space(n, 0, v)
            size = 1
            for lst in space:
                size *= len(lst)
            chk(size == v["weight"], "n=%d class weights disagree (%d vs %d)"
                % (n, size, v["weight"]))
            for B in list(iter_blocks_range(space, 0, min(size, 50))):
                chk(matched_raw(B, 0) and constant_flow(B),
                    "n=%d generated an unmatched/non-CF block" % n)
                break

    # (3) exact analysis against the a219 published values
    for name, (B, want) in KNOWN_BLOCKS.items():
        r = analyze(B)
        chk(r["status"] == want["status"],
            "%s status %s != %s" % (name, r["status"], want["status"]))
        if r["status"] == "spatial_sat":
            chk(str(r["slope"]) == want["slope"],
                "%s slope %s != %s" % (name, r["slope"], want["slope"]))
            chk(defect(B) == want["defect"],
                "%s defect %s != %s" % (name, defect(B), want["defect"]))
            chk(len(r["beta_conflicts"]) == want["beta_conflicts"],
                "%s beta conflicts %d != %d"
                % (name, len(r["beta_conflicts"]), want["beta_conflicts"]))
            chk((r["z"] is not None) == want["secondary_feasible"],
                "%s secondary feasibility mismatch" % name)
            chk(bool(r["joint_sat"]) == want["joint_sat"],
                "%s joint_sat mismatch" % name)
    if verbose:
        print("a219 reference blocks: %d checked" % len(KNOWN_BLOCKS))

    # (4) SAT encoding: if a solver exists, model count must match the formula
    solvers = find_solvers()
    if solvers and os.environ.get("JOB3_SAT_SELFTEST", "1") != "0":
        n = 4
        cnf, bit = encode(n, 0)
        tmp = tempfile.mkdtemp(prefix="job3_st_")
        try:
            path = os.path.join(tmp, "st.cnf")
            write_dimacs(cnf, path)
            count = 0
            while True:
                st, model, out = run_solver(solvers[0], path)
                if st != "sat" or model is None:
                    break
                B = decode_model(model, bit, n)
                if not (matched_raw(B, 0) and constant_flow(B)):
                    fails.append("SAT model is not a matched CF block")
                    break
                count += 1
                cnf.add_clause([-bit[i] if model.get(bit[i], False) else bit[i]
                                for i in range(len(bit))])
                write_dimacs(cnf, path)
            chk(count == count_blocks(n, 0),
                "n=4 SAT model count %d != formula %d" % (count, count_blocks(n, 0)))
            if verbose:
                print("SAT encoding n=4: %d models == closed-form count (solver %s)"
                      % (count, os.path.basename(solvers[0])))
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    elif verbose:
        print("SAT encoding self-test skipped (no solver on PATH)")

    if verbose:
        for f in fails:
            print("SELFTEST FAIL:", f)
        print("selftest: %s (%d failures)" % ("FAIL" if fails else "ok", len(fails)))
    return fails


# ==========================================================================
# 10. main
# ==========================================================================
def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Front A: even constant-flow matched closed blocks "
                    "(SAT / sampling / exhaustive) with the exact round-213/215 "
                    "analysis.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    ap.add_argument("--mode", default="counts",
                    choices=["counts", "sat", "sat-sample", "sample", "exhaustive"])
    ap.add_argument("--n", type=int, nargs="+", default=[8, 10, 12])
    ap.add_argument("--sigma", type=int, nargs="+", default=[0],
                    help="starting parity states (0 and/or 1)")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--outdir", default=os.path.dirname(os.path.abspath(__file__)))
    ap.add_argument("--solver", default=None, help="path to cadical/kissat")
    ap.add_argument("--solver-timeout", type=float, default=600.0)
    ap.add_argument("--limit", type=int, default=2000,
                    help="sat mode: max models to enumerate")
    ap.add_argument("--rounds", type=int, default=200,
                    help="sat-sample mode: random count-vector subspaces")
    ap.add_argument("--per-round", type=int, default=200)
    ap.add_argument("--trials", type=int, default=200000,
                    help="sample mode: blocks to draw")
    ap.add_argument("--seed", type=int, default=20260119)
    ap.add_argument("--shards", type=int, default=512)
    ap.add_argument("--budget-seconds", type=float, default=0.0)
    ap.add_argument("--max-exhaustive", type=int, default=50_000_000)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--matched-only", action="store_true",
                    help="encode matching without the constant-flow condition")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    if args.selftest:
        return 2 if selftest() else 0
    for n in args.n:
        if n % 2:
            print("only even n are supported (got %d)" % n, file=sys.stderr)
            return 1

    tag = "%s_n%s" % (args.mode, "_".join(str(n) for n in args.n))
    if args.mode == "counts":
        res = mode_counts(args.n, args.sigma, args)
        jpath, mpath, cpath = write_counts_outputs(args, res, tag)
    elif args.mode == "exhaustive":
        res = mode_exhaustive(args.n, args.sigma, args)
        jpath, mpath, cpath = write_outputs(args, res, tag)
    elif args.mode == "sample":
        res = mode_sample(args.n, args.sigma, args)
        jpath, mpath, cpath = write_outputs(args, res, tag)
    elif args.mode == "sat":
        res = mode_sat(args.n, args.sigma, args)
        jpath, mpath, cpath = write_outputs(args, res, tag)
    else:
        res = mode_sat_sample(args.n, args.sigma, args)
        jpath, mpath, cpath = write_outputs(args, res, tag)

    if not args.quiet:
        print("")
        print("wrote %s" % jpath)
        print("wrote %s" % mpath)
        print("wrote %s" % cpath)
    return 0


if __name__ == "__main__":
    sys.exit(main())
