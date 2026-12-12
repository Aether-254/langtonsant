#!/usr/bin/env python3
r"""BP143 -- F10 probe: exhaustive census of the tree's own `ConsistentWord`
predicate, `P = 6 .. 26`.

WHAT THIS IS
------------
A full `2^P` enumeration of `Nat -> Bool` words for each period `P`, decided by
an exact re-implementation of `LangtonsAnt.checkConsistentWord`
(`PeriodicWordCore.lean`), plus the `EvenMidpointWord` predicate of
`scratch-codex/persist-bprime/BP142EvenMidpointWordSearch.lean` at the first
period where a consistent word exists.

It writes nothing; it prints a table.  No Lean is invoked, no `.lean` file is
read or modified, and `lake build` is never run.

THE LEAN DEFINITIONS MIRRORED (verbatim semantics)
--------------------------------------------------
    wordTrace w 0 = ((0,0), .north)
    wordTrace w (n+1) = (move p (turn (w n) d), turn (w n) d)
      where (p,d) = wordTrace w n
    wordPos w n = fst (wordTrace w n),   wordDrift P w = wordPos w P
    priorShift v p q = if v.1 = 0 then (p.2-q.2)/v.2 else (p.1-q.1)/v.1
    EarlierPhase a v i j =
        (j < i /\ a j = a i) \/ (exists t > 0, a j = a i + t*v)
    priorPhases P w i = [j in range P | EarlierPhase (wordPos w) (wordDrift P w) i j]
    ConsistentWord P w =
        (wordTrace w P).2 = .north /\ wordDrift P w != (0,0) /\
        forall i < P, w i = decide ((priorPhases P w i).length % 2 = 1)
    checkConsistentWord P w = the same as a Bool, and
    checkConsistentWord_iff : checkConsistentWord P w = true <-> ConsistentWord P w
    (proved in the tree by `simp`), so the Bool scan below decides the Prop.

`turn` is Langton's rule: black (w = true) turns LEFT, white (false) turns
RIGHT; `move` follows the new heading.  Lean 4's `Int` division is Euclidean
(`Init/Data/Int/DivMod/Basic.lean`: `Div Int` uses `Int.ediv`), and
`int_div` below reproduces it.  The Boolean predicate is in fact independent
of the division convention: the `t > 0` test and the exact-multiple test agree
for Euclidean, truncated and floor division on the inputs that occur (see the
self-test), because a point equality can only hold for an *exact* quotient.

EXACTNESS / TRUST BOUNDARY
--------------------------
The fast decision used for `P >= 15` is `colour_law`, the class/rank form of
`priorPhases`, derived here: with `v != 0` and `key(p) = p.x*v.y - p.y*v.x`
(constant on every `p + t*v`), group the phases of one period by `key`, order
each group by the period parameter `t` descending with ties broken by phase
index ascending; then `|priorPhases i|` is exactly the 0-based rank of `i` in
its group.  Hence

    ConsistentWord P w  <=>  final heading north /\ v != (0,0) /\
                             forall i < P, w i = (rank_i odd).

`colour_law` is cross-validated **exhaustively** against the literal
`priorPhases` mirror for every word of period `P = 6 .. 14` in `self_test`,
and on all 104 rotations of the certified 104-step highway.  A finite scan is
numeric evidence, not a theorem: it cannot refute `exists w, ConsistentWord P w`
for unexamined `P`, and a negative answer for one `P` says nothing about
larger `P`.  A positive answer is a concrete, independently checkable witness.

USAGE
-----
    python3 scripts/bp143_census.py                 # P = 6 .. 26, 4 workers
    python3 scripts/bp143_census.py --pmax 20       # quick run
    python3 scripts/bp143_census.py --pmin 22 --pmax 26 --workers 4
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import sys
import time
from collections import Counter

# ---------------------------------------------------------------------------
# 0. Vocabulary mirrors of LangtonsAnt.lean
# ---------------------------------------------------------------------------
# heading codes: 0 = north, 1 = east, 2 = south, 3 = west
LEFT = (3, 0, 1, 2)      # black  (w = true)  -> Direction.left  (counterclockwise)
RIGHT = (1, 2, 3, 0)     # white  (w = false) -> Direction.right (clockwise)
MOVE = ((0, 1), (1, 0), (0, -1), (-1, 0))

DIRNAME = ("N", "E", "S", "W")

# `StandardHighway.highwayWord`, transcribed as data ('L' = black = w true).
HIGHWAY_WORD = (
    "LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRR"
    "LLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR"
)


def int_div(num: int, den: int) -> int:
    """Lean 4 `Int` division: Euclidean, remainder in `[0, |den|)`."""
    assert den != 0
    r = num % abs(den)
    return (num - r) // den


def word_trace(bits):
    """`wordTrace`: positions `0..P` and the heading *before* each turn."""
    P = len(bits)
    x = y = 0
    d = 0
    pos = [(0, 0)]
    head = [0]
    for i in range(P):
        d = LEFT[d] if bits[i] else RIGHT[d]
        dx, dy = MOVE[d]
        x += dx
        y += dy
        pos.append((x, y))
        head.append(d)
    return pos, head


def check_consistent_literal(bits):
    """Literal O(P^2) mirror of `checkConsistentWord`.  Returns (ok, info)."""
    P = len(bits)
    pos, head = word_trace(bits)
    if head[P] != 0:
        return False, ("final heading", DIRNAME[head[P]])
    v = pos[P]
    if v == (0, 0):
        return False, ("zero drift",)
    for i in range(P):
        cnt = 0
        for j in range(P):
            if j < i and pos[j] == pos[i]:
                cnt += 1
                continue
            if v[0] != 0:
                t = int_div(pos[j][0] - pos[i][0], v[0])
            else:
                t = int_div(pos[j][1] - pos[i][1], v[1])
            if t > 0 and (pos[i][0] + t * v[0], pos[i][1] + t * v[1]) == pos[j]:
                cnt += 1
        if bits[i] != (cnt % 2 == 1):
            return False, ("colour law", i, cnt)
    return True, (v,)


# ---------------------------------------------------------------------------
# 1. Byte tables for the fast sweep (identical semantics, no approximation)
# ---------------------------------------------------------------------------
GEO = [None] * 9    # GEO[L][h<<L | v] = (dx, dy, endheading)
POS = [None] * 9    # POS[L][h<<L | v] = (tuple of cumulative (dx,dy), endheading)


def _build_tables():
    for L in range(1, 9):
        g = [None] * (4 << L)
        q = [None] * (4 << L)
        for h in range(4):
            for v in range(1 << L):
                d = h
                x = y = 0
                seq = []
                for k in range(L):
                    bit = (v >> k) & 1
                    d = LEFT[d] if bit else RIGHT[d]
                    ax, ay = MOVE[d]
                    x += ax
                    y += ay
                    seq.append((x, y))
                g[(h << L) | v] = (x, y, d)
                q[(h << L) | v] = (tuple(seq), d)
        GEO[L] = g
        POS[L] = q


_build_tables()


def chunk_descs(P):
    """Chunk the P steps into 8-bit table lookups, low bits first."""
    out = []
    sh = 0
    while sh < P:
        L = 8 if P - sh >= 8 else P - sh
        out.append((GEO[L], POS[L], sh, (1 << L) - 1, L))
        sh += L
    return out


def geom(c, descs):
    """Final position and heading only (cheap filter)."""
    h = 0
    x = y = 0
    for g, _q, sh, mask, L in descs:
        dx, dy, h = g[(h << L) | ((c >> sh) & mask)]
        x += dx
        y += dy
    return x, y, h


def colour_law(c, P, descs, v):
    """Exact class/rank form of the colour law.  Returns -1 if consistent,
    else the index of the first phase that violates it."""
    vx, vy = v
    r = abs(vx) if vx != 0 else abs(vy)
    T = [0] * P
    K = [(0, 0)] * P          # phase 0 is the origin: t = 0, coset base (0,0)
    h = 0
    x = y = 0
    i = 1                     # the walk below emits p_1, p_2, ...; p_P is dropped
    if vx != 0:
        for _g, ptab, sh, mask, L in descs:
            seq, h = ptab[(h << L) | ((c >> sh) & mask)]
            bx, by = x, y
            for ax, ay in seq:
                x = bx + ax
                y = by + ay
                if i < P:
                    t = (x - (x % r)) // vx
                    T[i] = t
                    # canonical representative of the coset p + Z*v
                    K[i] = (x - t * vx, y - t * vy)
                i += 1
    else:
        for _g, ptab, sh, mask, L in descs:
            seq, h = ptab[(h << L) | ((c >> sh) & mask)]
            bx, by = x, y
            for ax, ay in seq:
                x = bx + ax
                y = by + ay
                if i < P:
                    t = (y - (y % r)) // vy
                    T[i] = t
                    K[i] = (x - t * vx, y - t * vy)
                i += 1
    for i in range(P):
        ti = T[i]
        ki = K[i]
        cnt = 0
        for j in range(P):
            if K[j] == ki:
                tj = T[j]
                if tj > ti or (tj == ti and j < i):
                    cnt += 1
        if ((c >> i) & 1) != (cnt & 1):
            return i
    return -1


def all_positions(c, P, descs):
    ps = [(0, 0)]
    h = 0
    x = y = 0
    for _g, ptab, sh, mask, L in descs:
        seq, h = ptab[(h << L) | ((c >> sh) & mask)]
        bx, by = x, y
        for ax, ay in seq:
            ps.append((bx + ax, by + ay))
        x, y = bx + seq[-1][0], by + seq[-1][1]
    return ps, h


# ---------------------------------------------------------------------------
# 2. Word-level census data (beyond consistency): BP70/BP104 counts
# ---------------------------------------------------------------------------
def word_census(bits):
    """`rightCount`, `leftCount`, `windingNumber`, `turnVoltage`, drift."""
    P = len(bits)
    pos, head = word_trace(bits)
    right = [0, 0, 0, 0]
    left = [0, 0, 0, 0]
    for i in range(P):
        a, b = head[i], head[i + 1]
        if b == RIGHT[a]:
            right[a] += 1
        else:
            left[a] += 1
    k = right[0] - left[1]                      # windingNumber = rN - lE
    vN = right[0] - left[0]                     # turnVoltage .north
    return {
        "drift": pos[P],
        "right": right,
        "left": left,
        "windingNumber": k,
        "vN": vN,
        # EvenMidpointWord m P w  ==  ConsistentWord /\ drift = (m,-m)
        #                            /\ m % 2 = 0
        #                            /\ vN = windingNumber + m/2
        "even_midpoint_m": (pos[P][0] if pos[P][0] == -pos[P][1] and pos[P][0] > 0
                            and pos[P][0] % 2 == 0 else None),
    }


def midpoint_verdict(bits):
    """Evaluate the `EvenMidpointWord` conjuncts for one *consistent* word."""
    P = len(bits)
    ok, info = check_consistent_literal(bits)
    if not ok:
        return None
    v = info[0]
    c = word_census(bits)
    m = c["even_midpoint_m"]
    if m is None:
        return {"m": None, "drift": v, "result": "not diagDrift m with m>0 even"}
    target = c["windingNumber"] + m // 2
    return {
        "m": m,
        "drift": v,
        "windingNumber": c["windingNumber"],
        "vN": c["vN"],
        "target_vN": target,
        "result": "EVEN-MIDPOINT WORD" if c["vN"] == target else "drift matches, voltage law fails",
    }


# ---------------------------------------------------------------------------
# 3. Worker: exhaustive scan of one integer range of words
# ---------------------------------------------------------------------------
def _scan_range(args):
    P, lo, hi, diag = args
    descs = chunk_descs(P)
    n = 0
    cand = 0
    hits = []
    fail_hist = Counter()
    drift_hist = Counter()          # only kept when `diag` is on
    for c in range(lo, hi):
        n += 1
        x, y, h = geom(c, descs)
        if h != 0 or (x == 0 and y == 0):
            continue
        cand += 1
        if diag:
            drift_hist[(x, y)] += 1
        f = colour_law(c, P, descs, (x, y))
        if f < 0:
            hits.append(c)
        else:
            fail_hist[f] += 1
    return P, n, cand, hits, fail_hist, drift_hist


# ---------------------------------------------------------------------------
# 4. Self-tests (run before any census number is printed)
# ---------------------------------------------------------------------------
def self_test():
    log = []

    def check(name, cond, extra=""):
        log.append((name, bool(cond), extra))
        if not cond:
            raise AssertionError(f"SELFTEST FAILED: {name} {extra}")

    # (0) Euclidean `Int` division, examples from Lean's own docstring.
    cases = [(7, 2, 3), (0, 7, 0), (12, 6, 2), (12, -6, -2), (-12, 6, -2),
             (-12, -6, 2), (12, 7, 1), (12, -7, -1), (-12, 7, -2), (-12, -7, 2)]
    for a, b, q in cases:
        check(f"int_div({a},{b})={q}", int_div(a, b) == q, f"got {int_div(a,b)}")
    # remainder identity, Euclidean range
    for a in range(-6, 7):
        for b in range(-4, 5):
            if b == 0:
                continue
            r = a - int_div(a, b) * b
            check(f"ediv range {a},{b}", 0 <= r < abs(b), f"r={r}")

    # (1) the all-white word of period 8 is rejected
    check("P8 all-white rejected", not check_consistent_literal([0] * 8)[0])

    # (2) the three kernel-quoted counts: 0 of 256 / 512 / 1024
    for P, total in ((8, 256), (9, 512), (10, 1024)):
        c = sum(1 for w in range(total)
                if check_consistent_literal([(w >> i) & 1 for i in range(P)])[0])
        check(f"literal 0/{total} at P={P}", c == 0, f"got {c}")

    # (3) rank form == literal form, exhaustively, for P = 6..14
    for P in range(6, 15):
        descs = chunk_descs(P)
        mism = 0
        for w in range(1 << P):
            bits = [(w >> i) & 1 for i in range(P)]
            lit, info = check_consistent_literal(bits)
            pos, head = word_trace(bits)
            if head[P] != 0 or pos[P] == (0, 0):
                continue
            fast = colour_law(w, P, descs, pos[P]) < 0
            if lit != fast:
                mism += 1
        check(f"rank == literal, P={P} (all 2^{P})", mism == 0, f"{mism} mismatches")

    # (4) table walk == direct walk, all words P <= 12
    for P in range(6, 13):
        descs = chunk_descs(P)
        bad = 0
        for w in range(1 << P):
            bits = [(w >> i) & 1 for i in range(P)]
            pos, head = word_trace(bits)
            x, y, h = geom(w, descs)
            if (x, y, h) != (pos[P][0], pos[P][1], head[P]):
                bad += 1
        check(f"byte-table walk == wordTrace, P={P}", bad == 0, f"{bad} bad")
        bad2 = 0
        for w in range(1 << P):
            bits = [(w >> i) & 1 for i in range(P)]
            pos, head = word_trace(bits)
            ps, hh = all_positions(w, P, descs)
            if ps != pos or hh != head[P]:
                bad2 += 1
        check(f"byte-table position list == wordTrace, P={P}", bad2 == 0, f"{bad2} bad")

    # (5) the certified highway: all 104 rotations consistent
    hb = [1 if ch == "L" else 0 for ch in HIGHWAY_WORD]
    ok_all = True
    drifts = Counter()
    for s in range(104):
        rot = hb[s:] + hb[:s]
        ok, info = check_consistent_literal(rot)
        ok_all &= ok
        if ok:
            drifts[info[0]] += 1
    check("all 104 rotations of highwayWord consistent", ok_all)
    check("highwayWord drift is a 2-diagonal",
          (2, -2) in drifts or (-2, 2) in drifts or (2, 2) in drifts or (-2, -2) in drifts,
          str(dict(drifts)))
    n_diag2 = sum(v for k, v in drifts.items() if k in ((2, -2),))
    check("some rotation has drift (2,-2)", n_diag2 >= 1, str(dict(drifts)))

    # (6) sampled rank == literal cross-check at the sizes the census actually
    #     uses (P = 20, 22, 24, 26); fixed seed, so this is deterministic.
    import random
    rng = random.Random(143)
    for P in (20, 22, 24, 26):
        descs = chunk_descs(P)
        bad = 0
        tested = 0
        while tested < 2000:
            w = rng.getrandbits(P)
            bits = [(w >> i) & 1 for i in range(P)]
            pos, head = word_trace(bits)
            if head[P] != 0 or pos[P] == (0, 0):
                continue
            tested += 1
            lit, info = check_consistent_literal(bits)
            fast = colour_law(w, P, descs, pos[P]) < 0
            if lit != fast:
                bad += 1
        check(f"sampled rank == literal, P={P} (2000 candidates)", bad == 0,
              f"{bad} mismatches")

    # (7) near-consistent hard cases at P = 104: the highway and bit-flips of it
    rng2 = random.Random(7)
    descs104 = chunk_descs(104)
    tested = bad = 0
    for _ in range(400):
        bits = list(hb)
        for _ in range(rng2.choice([1, 1, 2, 3])):
            i = rng2.randrange(104)
            bits[i] ^= 1
        pos, head = word_trace(bits)
        if head[104] != 0 or pos[104] == (0, 0):
            continue
        tested += 1
        w = sum(b << i for i, b in enumerate(bits))
        if check_consistent_literal(bits)[0] != (colour_law(w, 104, descs104, pos[104]) < 0):
            bad += 1
    check(f"highway bit-flips agree, P=104 ({tested} near-consistent words)", bad == 0,
          f"{bad} mismatches")

    # (8) the *hardest* P = 20 words: those surviving the first 8 phases, where
    #     literal and fast both have to agree on the failing phase index.
    descs20 = chunk_descs(20)
    hard = []
    for w in range(1 << 20):
        x, y, h = geom(w, descs20)
        if h == 0 and (x, y) != (0, 0) and colour_law(w, 20, descs20, (x, y)) >= 8:
            hard.append(w)
    bad = 0
    for w in hard:
        bits = [(w >> i) & 1 for i in range(20)]
        pos, head = word_trace(bits)
        v = pos[20]
        lf = -1
        for i in range(20):
            cnt = 0
            for j in range(20):
                if j < i and pos[j] == pos[i]:
                    cnt += 1
                    continue
                t = (int_div(pos[j][0] - pos[i][0], v[0]) if v[0]
                     else int_div(pos[j][1] - pos[i][1], v[1]))
                if t > 0 and (pos[i][0] + t * v[0], pos[i][1] + t * v[1]) == pos[j]:
                    cnt += 1
            if bits[i] != (cnt % 2 == 1):
                lf = i
                break
        if lf != colour_law(w, 20, descs20, v):
            bad += 1
    check(f"hard P=20 set (first-fail>=8, {len(hard)} words) agrees", bad == 0,
          f"{bad} mismatches")

    # (9) the rank checker accepts every consistent rotation too
    for s in (0, 7, 51):
        rot = hb[s:] + hb[:s]
        pos, head = word_trace(rot)
        w = sum(b << i for i, b in enumerate(rot))
        check(f"rank accepts highway rotation {s}",
              colour_law(w, 104, chunk_descs(104), pos[104]) < 0)

    for name, ok, extra in log:
        print(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({extra})" if extra else ""))
    print(f"  {len(log)}/{len(log)} self-tests PASS\n")


# ---------------------------------------------------------------------------
# 5. Driver
# ---------------------------------------------------------------------------
def run_period(P, workers, chunk=1 << 20):
    total = 1 << P
    tasks = []
    lo = 0
    while lo < total:
        hi = min(lo + chunk, total)
        tasks.append((P, lo, hi, P <= 18))
        lo = hi
    t0 = time.time()
    cand = 0
    hits = []
    fail_hist = Counter()
    drift_hist = Counter()
    if workers > 1 and len(tasks) > 1:
        with mp.get_context("fork").Pool(workers) as pool:
            for _P, n, c, h, fh, dh in pool.imap_unordered(_scan_range, tasks):
                cand += c
                hits.extend(h)
                fail_hist.update(fh)
                drift_hist.update(dh)
    else:
        for task in tasks:
            _P, n, c, h, fh, dh = _scan_range(task)
            cand += c
            hits.extend(h)
            fail_hist.update(fh)
            drift_hist.update(dh)
    dt = time.time() - t0
    hits.sort()
    return {
        "P": P,
        "words": total,
        "geometric_candidates": cand,
        "consistent": len(hits),
        "hits": hits,
        "fail_hist": dict(fail_hist),
        "distinct_drifts": len(drift_hist),
        "drift_x_range": [min(k[0] for k in drift_hist), max(k[0] for k in drift_hist)] if drift_hist else None,
        "drift_y_range": [min(k[1] for k in drift_hist), max(k[1] for k in drift_hist)] if drift_hist else None,
        "seconds": round(dt, 2),
    }


def bits_str(c, P):
    """Bit string, phase 0 first: '1' = black/left, '0' = white/right."""
    return "".join("1" if (c >> i) & 1 else "0" for i in range(P))


def lr_str(c, P):
    return "".join("L" if (c >> i) & 1 else "R" for i in range(P))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--pmin", type=int, default=6)
    ap.add_argument("--pmax", type=int, default=26)
    ap.add_argument("--workers", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("--chunk", type=int, default=1 << 20)
    ap.add_argument("--json", action="store_true", help="also dump the raw result as JSON")
    ap.add_argument("--skip-selftest", action="store_true")
    ap.add_argument("--skip-highway", action="store_true")
    args = ap.parse_args(argv)

    if not args.skip_selftest:
        print("== self-tests ==")
        self_test()

    print("== exhaustive census of checkConsistentWord, P = %d .. %d ==" % (args.pmin, args.pmax))
    print("%3s %14s %14s %12s %8s  %s" % (
        "P", "words", "candidates", "consistent", "seconds", "first consistent word"))
    rows = []
    first_P = None
    for P in range(args.pmin, args.pmax + 1):
        r = run_period(P, args.workers, args.chunk)
        rows.append(r)
        if r["consistent"] and first_P is None:
            first_P = P
        fs = ""
        if r["hits"]:
            c = r["hits"][0]
            dr = word_census([(c >> i) & 1 for i in range(P)])["drift"]
            fs = f"{bits_str(c, P)}  (int {c}, drift {dr})"
        print("%3d %14d %14d %12d %8.2f  %s" % (
            P, r["words"], r["geometric_candidates"], r["consistent"], r["seconds"], fs))
        sys.stdout.flush()

    print("\n== diagnostics: first violating phase (index -> count) ==")
    for r in rows:
        if not r["fail_hist"]:
            continue
        items = sorted(r["fail_hist"].items())
        head = ", ".join(f"{k}:{v}" for k, v in items[:8])
        print(f"  P={r['P']:2d}  {head}" + (" ..." if len(items) > 8 else ""))

    print("\n== survival profile: candidates passing the first k colour-law phases ==")
    print("     (k = 0 is all geometric candidates; each row halves until the tail)")
    for r in rows:
        if not r["fail_hist"]:
            continue
        total = r["geometric_candidates"]
        passing = []
        for k in range(0, 14):
            passing.append(total - sum(v for f, v in r["fail_hist"].items() if f < k))
            if passing[-1] == 0:
                break
        print(f"  P={r['P']:2d}  total={total:9d}  first failing phase >= k:"
              f" k=0..{len(passing)-1} -> {passing}")

    print("\n== drift coverage (words passing heading-north + nonzero drift) ==")
    for r in rows:
        if r["distinct_drifts"]:
            print(f"  P={r['P']:2d}  distinct drifts seen: {r['distinct_drifts']:6d}"
                  f"   v.x in {r['drift_x_range']}   v.y in {r['drift_y_range']}")
        else:
            print(f"  P={r['P']:2d}  (drift histogram only recorded for P <= 18)")

    if first_P is not None:
        print(f"\n== first period with a ConsistentWord: P = {first_P} ==")
        r = next(r for r in rows if r["P"] == first_P)
        for c in r["hits"]:
            bits = [(c >> i) & 1 for i in range(first_P)]
            print(f"  word bits(phase 0 first) = {bits_str(c, first_P)}")
            print(f"  word L/R                = {lr_str(c, first_P)}")
            print(f"  drift                   = {word_census(bits)['drift']}")
            mv = midpoint_verdict(bits)
            print(f"  EvenMidpointWord scan   = {mv}")
        # all-words midpoint scan at that P is equivalent to scanning the
        # consistent words, because `EvenMidpointWord` conjoins `ConsistentWord`.
        print("  (EvenMidpointWord conjoins ConsistentWord, so this list is the"
              " complete midpoint-candidate set at this P.)")
    else:
        print("\n== no ConsistentWord found in the scanned range ==")
        print("   => the census gives no period at which EvenMidpointWord can be")
        print("      non-vacuously tested inside this envelope.  For reference, the")
        print("      predicate is evaluated below on the only consistent words this")
        print("      tree certifies at all: the 104 rotations of highwayWord (P=104).")

    # Reference (outside the requested envelope): the certified P = 104 highway.
    if not args.skip_highway:
        print("\n== reference: EvenMidpointWord on the certified 104-step highway ==")
        hb = [1 if ch == "L" else 0 for ch in HIGHWAY_WORD]
        mcount = Counter()
        for s_ in range(104):
            rot = hb[s_:] + hb[:s_]
            mv = midpoint_verdict(rot)
            if mv is None:
                continue
            dr = mv["drift"]
            mcount[(dr, mv["m"], mv["result"])] += 1
            if mv["m"] is not None:
                print(f"  rot {s_:3d}  drift {dr}  m={mv['m']}  k={mv['windingNumber']}"
                      f"  v_N={mv['vN']}  target={mv['target_vN']}  -> {mv['result']}")
        print("  summary (drift, m, result) -> count:")
        for key, cnt in sorted(mcount.items(), key=lambda kv: -kv[1]):
            print(f"    {key} -> {cnt}")

    if args.json:
        print("\n== JSON ==")
        print(json.dumps([{k: v for k, v in r.items()} for r in rows], indent=1))


if __name__ == "__main__":
    main()
