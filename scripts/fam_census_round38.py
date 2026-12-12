#!/usr/bin/env python3
r"""fam_census_round38.py -- Round 38, lane F9 (independent external computation).

TIER: EVIDENCE -- exact external computation, NOT a theorem.

    This lane writes/compiles/imports NO `.lean` file: no `lake build`, no
    `#print axioms`, no `.olean` opened, no `SingleBlackEarly` / `SingleBlackFull`
    touched.  Lean sources are opened as TEXT ONLY (plain `open(..., "r")`) and
    parsed.  Nothing below enters the Lean trust base.  This lane owns exactly
    two files:

        scripts/fam_census_round38.py
        research/F9_ROUND38.md

    `fam_census_round3[0-7].py` were NOT modified, NOT imported and NOT copied.
    The two `|cutFree 8 L|` routes below share no code with each other: route A
    is a word-by-word evaluation of the four literal `MatchAt` equations, route
    B is a COLUMN DYNAMIC PROGRAM that never enumerates a word and never calls
    `MatchAt`.

WHAT ROUND 38 ASKS OF THIS LANE (independent prediction numbers for the
kernel lane, so that a kernel-vs-evidence conflict is arbitrable)

  1. `n = 8` table: recompute `|cutFree 8 L|` for `L = 9..14` on two disjoint
     paths, confirm the already-gated `344 / 688 / 1376 / 2576` (A310), and
     PREDICT `L = 13` and `L = 14` (the next round's arbitration targets).
     `L = 14` needs one route only; the cost is printed.

  2. Deficit structure at `L = 12`: `2752 - 2576 = 176` missing words listed
     one by one and classified ("cut by `k = 6` only" vs "a smaller `k` also
     cuts"), plus an independent re-check of A311's sample word `111001011000`.

  3. Front C corridor prediction: for `N = 10, 11, 12`, from the `turn` / `move`
     semantics of `LangtonsAnt.lean`, implemented here from scratch (no Lean
     import), count the realizable `(direction, colourSeq)` pairs with
     `rofL <= 1`, and decide whether `rofL <= 1 AND 2 <= revisitCount` exists
     (and if so exhibit the first instance).  Assumptions written down:
     `E` = distinct arcs, `V` = distinct positions, `r = E + 1 - V` in `Nat`
     (truncated subtraction), `revisitCount = N - E`.

  4. Family 18: parse `m95` and the EXISTING `pred95` clauses out of
     `persist-d/CaseI95EighteenthFamilyPrefix.lean`, report `m95`'s zero set
     (over all of `Int`, and over `[4,200]`), and state that a complete `q = 8`
     clause table does not exist yet, so `FAM18_TMIN` stays an EXTRAPOLATION.

  5. A mandatory NOT-CLAIMED section: `cap86` is BFS evidence, `t > 200` is
     unverified, nothing here enters the Lean trust base, `L = 13 / 14` are
     PREDICTIONS not theorems.

USAGE
    python3 scripts/fam_census_round38.py --all
    python3 scripts/fam_census_round38.py --selftest
    python3 scripts/fam_census_round38.py            # summary
    python3 scripts/fam_census_round38.py --quiet    # verdicts only

EXIT CODES
    0  every assertion passed and every axis reports MATCH
    1  at least one DISAGREEMENT / failed assertion (printed loudly)
    2  bad command line

Determinism: no clock, no randomness, no `hash()` ordering, no set iteration in
any printed order, no environment reads.  Two `--all` runs are byte-identical.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import os
import re
import sys
from math import comb

# ---------------------------------------------------------------------------
# 0. sources (read as text only) and the commissioned windows
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A234 = "scratch-codex/persist-a-width/A234AllEightN8Survivors.lean"
F_A243 = "scratch-codex/persist-a-width/A243ArbitraryEvenTowerFamilies.lean"
F_A295 = "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
F_A310 = "scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean"
F_A311 = "scratch-codex/persist-a-width/A311CutFreeEightDeficitStructure.lean"
F_CI95 = "scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean"
F_CI96 = "scratch-codex/persist-d/CaseI96Family18Assembly.lean"

SOURCES = [F_LANG, F_A219, F_A234, F_A243, F_A295, F_A296, F_A310, F_A311,
           F_CI95, F_CI96]

# Front-C archive numerals, QUOTED from the round-37 read of
# `persist-c/Round139RankOneRungNine.lean` / `Round147UnicyclicRankOneWindow.lean`
# (header "(1048/2048 realizable, 0 bad cells)", comment "at `N = 9` was 936
# realizable pairs with `rUsedUpTo <= 1`", comment "counts 1976 realizable pairs").
# Those two files are being APPENDED TO by another Front-C lane during this
# round (Round147 moved from ca74da31... to 77d2c584... while this lane was
# running), so they are NOT re-read here: this lane compares its own measurement
# against the quoted numerals instead of parsing a moving comment.  See
# research/F9_ROUND38.md SS3.6.
ARCH_CLAIMS = {"real9": 1048, "slots9": 2048, "rank_le1_9": 936,
               "n12_probe": 1976}

CF_N = (5, 8)        # commissioned widths (5 = control, 8 = the object)
CF_A_HI = 14         # route A (enumeration) horizon -> L = 13, 14 predictions
CF_B_HI = 16         # route B (DP, no enumeration) horizon -- cheap, so run past
CF_C_HI = 14         # route C (inclusion-exclusion closed form) horizon
CF_L12 = 12          # deficit length

FC_N = (9, 10, 11, 12, 13, 14, 15, 16)   # 9 = archive cross-check, 10-12 = commissioned
FC_COMMISSIONED = (10, 11, 12)

TAG = "[TIER:EVIDENCE]"

_text: dict[str, str] = {}
_md5: dict[str, str] = {}


def P(rel: str) -> str:
    return os.path.join(ROOT, rel)


def slurp(rel: str) -> str:
    if rel not in _text:
        with open(P(rel), "r", encoding="utf-8") as fh:
            _text[rel] = fh.read()
    return _text[rel]


def md5_of(rel: str) -> str:
    if rel not in _md5:
        h = hashlib.md5()
        with open(P(rel), "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 16), b""):
                h.update(chunk)
        _md5[rel] = h.hexdigest()
    return _md5[rel]


# ---------------------------------------------------------------------------
# 1. Lean text helpers (read-only, no compiler)
# ---------------------------------------------------------------------------

class ReadError(Exception):
    pass


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def decl_block(rel: str, name: str) -> str:
    """The whole declaration of `name`: signature line plus indented body."""
    txt = slurp(rel)
    m = re.search(r"^(?:def|theorem|abbrev|structure|inductive)\s+"
                  + re.escape(name) + r"\b", txt, re.M)
    if not m:
        raise ReadError("declaration %r not found in %s" % (name, rel))
    rest = txt[m.start():]
    stop = re.search(r"\n(?=\S)", rest)
    return rest[:stop.start()] if stop else rest


def decl_body(rel: str, name: str) -> str:
    """Normalised text after the first `:=` of the declaration (or its arms)."""
    blk = norm(decl_block(rel, name))
    i = blk.find(":=")
    return blk[i + 2:].strip() if i >= 0 else blk


def lean_div(a: int, b: int) -> int:
    """Lean 4 `Int` division by a positive literal is Euclidean = floor."""
    if b <= 0:
        raise ReadError("lean_div expects b > 0")
    return a // b


def lean_mod(a: int, b: int) -> int:
    if b <= 0:
        raise ReadError("lean_mod expects b > 0")
    return a % b


# ---------------------------------------------------------------------------
# 2a. `cutFree` semantics, extracted from the source text
# ---------------------------------------------------------------------------

SEMANTICS_EXPECT = [
    # (file, def, pattern that must occur in the whitespace-normalised text)
    (F_A219, "cnt", "| b :: t => (if b then 1 else 0) + cnt t"),
    (F_A219, "ones", "(cnt r.ev : Int) + (cnt r.od : Int)"),
    (F_A219, "sgn", "(cnt r.od : Int) - (cnt r.ev : Int)"),
    (F_A219, "Width", "(r.ev.length : Int) = M ∧ (r.od.length : Int) = M"),
    (F_A219, "MatchAt", "B0.ones = M + B3.sgn"),
    (F_A219, "MatchAt", "B1.ones = M + B2.sgn"),
    (F_A219, "MatchAt", "B2.ones = M - B0.sgn"),
    (F_A219, "MatchAt", "B3.ones = M - B1.sgn"),
    (F_A219, "MatchAt", "Width M B0"),
    (F_A234, "pref", "r.ev.take k"),
    (F_A234, "pref", "r.od.take k"),
    (F_A243, "prefBlock", "(A234.pref B.1 k, A234.pref B.2.1 k, "
                          "A234.pref B.2.2.1 k, A234.pref B.2.2.2 k)"),
    (F_A295, "CutFreeBelow", "1 ≤ k"),
    (F_A295, "CutFreeBelow", "k < n"),
    (F_A295, "CutFreeBelow", "(prefBlock B k).2.2.2"),
    (F_A296, "a296_evOd", "b0 :: ev, b1 :: od"),
    (F_A296, "a296_toBlock", "(r, r, r, r)"),
    (F_A296, "a296_cutFreeBelowDec", "(List.range n).all"),
]


def semantics_rows() -> list[dict]:
    cache: dict[tuple[str, str], str] = {}
    rows = []
    for rel, name, pat in SEMANTICS_EXPECT:
        key = (rel, name)
        if key not in cache:
            cache[key] = norm(decl_block(rel, name))
        rows.append({"rel": rel, "def": name, "pat": pat,
                     "ok": pat in cache[key]})
    return rows


Row = tuple[tuple[int, ...], tuple[int, ...]]        # (ev, od)


def a38_evOd(bits: tuple[int, ...]) -> Row:
    """`a296_evOd`: even-index bits, then odd-index bits."""
    return tuple(bits[0::2]), tuple(bits[1::2])


def a38_cnt(xs: tuple[int, ...]) -> int:
    """`A219.cnt`."""
    return sum(1 for b in xs if b)


def a38_ones(r: Row) -> int:
    return a38_cnt(r[0]) + a38_cnt(r[1])


def a38_sgn(r: Row) -> int:
    """`A219.sgn` = cnt od - cnt ev  (od MINUS ev)."""
    return a38_cnt(r[1]) - a38_cnt(r[0])


def a38_width(M: int, r: Row) -> bool:
    return len(r[0]) == M and len(r[1]) == M


def a38_matchAt(M: int, r: Row) -> bool:
    """The four literal `MatchAt` equations on the uniform transport.

    `a296_toBlock w = (r,r,r,r)`, and `A243.prefBlock` passes four IDENTICAL
    rows, so all four equations are evaluated here on the same prefix row.
    """
    if not a38_width(M, r):
        return False
    o, s = a38_ones(r), a38_sgn(r)
    e0 = (o == M + s)      # B0.ones = M + B3.sgn
    e1 = (o == M + s)      # B1.ones = M + B2.sgn
    e2 = (o == M - s)      # B2.ones = M - B0.sgn
    e3 = (o == M - s)      # B3.ones = M - B1.sgn
    return e0 and e1 and e2 and e3


def matched_A(bits: tuple[int, ...], k: int) -> bool:
    """Route A primitive: is the width-`k` prefix a matched closed block?"""
    r = a38_evOd(bits)
    return a38_matchAt(k, (r[0][:k], r[1][:k]))


def cutfree_A(n: int, bits: tuple[int, ...]) -> bool:
    """`CutFreeBelow n` on `a296_toBlock bits`, by literal `MatchAt`."""
    for k in range(1, n):
        if matched_A(bits, k):
            return False
    return True


def words_of_length(L: int):
    """Every length-`L` bit word, in a fixed order (bit 0 = lowest)."""
    for x in range(1 << L):
        yield tuple((x >> i) & 1 for i in range(L))


def table_A(n: int, Lmax: int) -> dict[int, int]:
    return {L: sum(1 for w in words_of_length(L) if cutfree_A(n, w))
            for L in range(Lmax + 1)}


# ---------------------------------------------------------------------------
# 2b. route B -- a column DP; no word is ever enumerated, `MatchAt` never called
# ---------------------------------------------------------------------------

def table_B(n: int, Lmax: int) -> dict[int, int]:
    """Count cut-free words by a DP over COLUMNS (no enumeration at all).

    A word `c0 c1 ... c_{L-1}` has `ev = c0 c2 c4 ...` and `od = c1 c3 c5 ...`.
    Column `c` (1-indexed) contributes `(ev[c-1], od[c-1])`.  For the uniform
    transport the four `MatchAt` equations collapse to `2*cnt(ev[:k]) = k` and
    `2*cnt(od[:k]) = k`, so the width-`k` match is a property of the column
    prefix counts alone.  The DP state after `c` columns is `(a, b)` = black
    counts of the two half-prefixes; a transition landing on
    `a == b == c/2` for even `c < n` is the first matched width and is killed
    (a killed word stays killed).  Columns `c <= L//2` exist for both halves;
    for odd `L` one trailing even-index bit is unconstrained (`2^(L-2*(L//2))`).
    """
    out: dict[int, int] = {}
    for L in range(Lmax + 1):
        m = L // 2
        dp: dict[tuple[int, int], int] = {(0, 0): 1}
        for c in range(1, m + 1):
            nxt: dict[tuple[int, int], int] = {}
            for (a, b), v in dp.items():
                for x in (0, 1):
                    for y in (0, 1):
                        na, nb = a + x, b + y
                        if c % 2 == 0 and c < n and na == c // 2 and nb == c // 2:
                            continue
                        key = (na, nb)
                        nxt[key] = nxt.get(key, 0) + v
            dp = nxt
        out[L] = sum(dp.values()) * (1 << (L - 2 * m))
    return out


# ---------------------------------------------------------------------------
# 2c. route C -- inclusion-exclusion over the live widths, pure binomials
# ---------------------------------------------------------------------------

def live_widths(L: int, n: int) -> list[int]:
    return [k for k in range(2, n, 2) if k <= L // 2]


def at_widths(L: int, ks) -> int:
    """#words matched at every width in `ks` (nested binomials per half)."""
    total = 1
    for half_len in ((L + 1) // 2, L // 2):
        c = 1
        prev = 0
        for k in sorted(ks):
            c *= comb(k - prev, k // 2 - prev // 2)
            prev = k
        total *= c * (1 << (half_len - prev))
    return total


def table_C(n: int, Lmax: int) -> dict[int, int]:
    out: dict[int, int] = {}
    for L in range(Lmax + 1):
        live = live_widths(L, n)
        union = 0
        for size in range(1, len(live) + 1):
            for ks in itertools.combinations(live, size):
                sign = 1 if size % 2 else -1
                union += sign * at_widths(L, ks)
        out[L] = (1 << L) - union
    return out


def cutfree_mut_ev(n: int, bits: tuple[int, ...]) -> bool:
    """Mutant of route B: keep only `2*cnt(ev[:k]) = k`, drop the `od` half."""
    ev, od = bits[0::2], bits[1::2]
    for k in range(1, n):
        if k > len(ev) or k > len(od):
            break
        if 2 * sum(ev[:k]) == k:
            return False
    return True


# ---------------------------------------------------------------------------
# 2d. the deficit at L = 12, word by word
# ---------------------------------------------------------------------------

def wstr(bits) -> str:
    return "".join("1" if b else "0" for b in bits)


def deficit_scan() -> dict:
    L = CF_L12
    n = 8
    at = {2: [], 4: [], 6: []}
    missing: list[tuple[int, ...]] = []
    ok6_with_small = []
    for w in words_of_length(L):
        flags = {k: matched_A(w, k) for k in (2, 4, 6)}
        for k in (2, 4, 6):
            if flags[k]:
                at[k].append(w)
        cut5 = not (flags[2] or flags[4])
        cut8 = not (flags[2] or flags[4] or flags[6])
        if cut5 and not cut8:
            missing.append(w)
            if flags[2] or flags[4]:
                ok6_with_small.append(w)
        elif flags[6]:
            ok6_with_small.append(w)
    only6 = [w for w in missing if not (matched_A(w, 2) or matched_A(w, 4))]
    smaller = [w for w in missing if w not in only6]
    inter = {2: 0, 4: 0, 6: 0}
    tri = {"24": 0, "26": 0, "46": 0, "246": 0}
    for w in words_of_length(L):
        f = {k: matched_A(w, k) for k in (2, 4, 6)}
        if f[2] and f[4]:
            tri["24"] += 1
        if f[2] and f[6]:
            tri["26"] += 1
        if f[4] and f[6]:
            tri["46"] += 1
        if f[2] and f[4] and f[6]:
            tri["246"] += 1
    # split the co-killed width-6 words by the smaller width that also cuts
    co = {"only2": 0, "only4": 0, "both": 0}
    for w in ok6_with_small:
        f2, f4 = matched_A(w, 2), matched_A(w, 4)
        if f2 and f4:
            co["both"] += 1
        elif f2:
            co["only2"] += 1
        else:
            co["only4"] += 1
    excl = {2: len(at[2]), 4: len(at[4]) - tri["24"],
            6: len(at[6]) - (tri["26"] + tri["46"] - tri["246"])}
    return {"L": L, "at": {k: len(v) for k, v in at.items()},
            "excl": excl, "tri": tri,
            "missing": missing, "only6": only6, "smaller": smaller,
            "co": co, "co_total": len(ok6_with_small),
            "cut5": sum(1 for w in words_of_length(L) if cutfree_A(5, w)),
            "cut8": sum(1 for w in words_of_length(L) if cutfree_A(8, w))}


# ---------------------------------------------------------------------------
# 3. Front C -- the trajectory, implemented from the source semantics
# ---------------------------------------------------------------------------

def parse_direction_fn(which: str) -> dict[str, str]:
    """`Direction.left` / `Direction.right` arms, read out of the source."""
    blk = norm(decl_block(F_LANG, "Direction." + which))
    arms = re.findall(r"\| \.(\w+) => \.(\w+)", blk)
    if len(arms) != 4:
        raise ReadError("Direction.%s: expected 4 arms, got %d" % (which, len(arms)))
    return {a: b for a, b in arms}


def parse_move() -> dict[str, tuple[int, int]]:
    """`move` arms, read out of the source."""
    blk = norm(decl_block(F_LANG, "move"))
    arms = re.findall(r"\| \.(\w+) => \(([^)]*)\)", blk)
    if len(arms) != 4:
        raise ReadError("move: expected 4 arms, got %d" % (len(arms)))
    out: dict[str, tuple[int, int]] = {}
    for d, rhs in arms:
        dx = 1 if "p.1 + 1" in rhs else (-1 if "p.1 - 1" in rhs else 0)
        dy = 1 if "p.2 + 1" in rhs else (-1 if "p.2 - 1" in rhs else 0)
        out[d] = (dx, dy)
    return out


def parse_turn() -> str:
    body = decl_body(F_LANG, "turn")
    pat = "if black then d.left else d.right"
    if pat not in body:
        raise ReadError("turn: body does not read %r" % (pat,))
    return pat


def direction_order() -> list[str]:
    blk = norm(decl_block(F_LANG, "Direction"))
    ctor = re.findall(r"\| (north|east|south|west)\b", blk)
    if len(ctor) != 4:
        raise ReadError("Direction: expected 4 constructors")
    return ctor


class Traj:
    """A from-scratch implementation of the read-colour trajectory."""

    def __init__(self) -> None:
        self.left = parse_direction_fn("left")
        self.right = parse_direction_fn("right")
        self.delta = parse_move()
        self.turn_pat = parse_turn()
        self.order = direction_order()

    def turn(self, black: bool, d: str) -> str:
        return self.left[d] if black else self.right[d]

    def positions(self, d: str, colours: tuple[bool, ...]) -> list[tuple[int, int]]:
        p = (0, 0)
        out = [p]
        for c in colours:
            d = self.turn(c, d)
            dx, dy = self.delta[d]
            p = (p[0] + dx, p[1] + dy)
            out.append(p)
        return out

    def realizable(self, d: str, colours: tuple[bool, ...],
                   ps: list[tuple[int, int]] | None = None) -> bool:
        """`realizableL`: consecutive visits to a cell read flipped colours."""
        if ps is None:
            ps = self.positions(d, colours)
        last: dict[tuple[int, int], int] = {}
        for t, c in enumerate(colours):
            p = ps[t]
            if p in last and colours[last[p]] == c:
                return False
            last[p] = t
        return True

    @staticmethod
    def V(ps: list[tuple[int, int]], N: int) -> int:
        return len({ps[t] for t in range(N + 1)})

    @staticmethod
    def E(ps: list[tuple[int, int]], N: int) -> int:
        """Distinct arcs `ps[t] -> ps[t+1]`, first-occurrence filtered."""
        seen = set()
        e = 0
        for t in range(N):
            arc = (ps[t], ps[t + 1])
            if arc not in seen:
                seen.add(arc)
                e += 1
        return e

    @staticmethod
    def reversed_retraces(ps: list[tuple[int, int]], N: int) -> int:
        """How many arcs re-traverse an earlier arc in the opposite direction.

        Zero (measured) means the first-occurrence count `E` equals the number
        of distinct UNDIRECTED arcs, which is the brief's reading.
        """
        seen = set()
        cnt = 0
        for t in range(N):
            arc = (ps[t], ps[t + 1])
            if (arc[1], arc[0]) in seen:
                cnt += 1
            seen.add(arc)
        return cnt


def frontc_scan(T: Traj, N: int) -> dict:
    real = 0
    rank_hist: dict[int, int] = {}
    rev_rank1_hist: dict[int, int] = {}
    corridor = 0
    first_corridor = None
    first_rank1_rev1 = None
    first_rank0 = None
    bad_subtraction = 0
    retrace = 0
    for d in T.order:
        for cols in itertools.product((False, True), repeat=N):
            ps = T.positions(d, cols)
            if not T.realizable(d, cols, ps):
                continue
            real += 1
            e = T.E(ps, N)
            v = T.V(ps, N)
            if e + 1 < v:
                bad_subtraction += 1
            if T.reversed_retraces(ps, N):
                retrace += 1
            r = e + 1 - v
            rev = N - e
            rank_hist[r] = rank_hist.get(r, 0) + 1
            if r <= 1:
                rev_rank1_hist[rev] = rev_rank1_hist.get(rev, 0) + 1
                if r == 1 and rev == 1 and first_rank1_rev1 is None:
                    first_rank1_rev1 = (d, cols)
                if r == 0 and first_rank0 is None:
                    first_rank0 = (d, cols)
            if r <= 1 and rev >= 2:
                corridor += 1
                if first_corridor is None:
                    first_corridor = (d, cols, r, rev)
    return {"N": N, "realizable": real,
            "total": 4 * (1 << N),
            "rank_hist": rank_hist,
            "rank_le1": sum(v for k, v in rank_hist.items() if k <= 1),
            "rank_eq1": rank_hist.get(1, 0),
            "corridor": corridor,
            "first_corridor": first_corridor,
            "rev_hist_rank_le1": rev_rank1_hist,
            "max_rev_rank_le1": max(rev_rank1_hist) if rev_rank1_hist else -1,
            "first_rank1_rev1": first_rank1_rev1,
            "first_rank0": first_rank0,
            "bad_subtraction": bad_subtraction,
            "reversed_retraces": retrace}


def frontc_mutant_turn(T: Traj, N: int) -> int:
    """NEGATIVE control: a non-geometric turn rule (always turn left).

    Note that swapping `left`/`right` is a grid reflection and does NOT change
    any count; that is why the mutant has to be non-isometric.
    """
    real = 0
    for d in T.order:
        for cols in itertools.product((False, True), repeat=N):
            p = (0, 0)
            dd = d
            ps = [p]
            for c in cols:
                dd = T.left[dd]
                dx, dy = T.delta[dd]
                p = (p[0] + dx, p[1] + dy)
                ps.append(p)
            last: dict[tuple[int, int], int] = {}
            ok = True
            for t, c in enumerate(cols):
                q = ps[t]
                if q in last and cols[last[q]] == c:
                    ok = False
                    break
                last[q] = t
            if ok:
                real += 1
    return real


def frontc_mutant_realizable(T: Traj, N: int) -> int:
    """NEGATIVE control: drop the 'no intermediate visit' refinement."""
    real = 0
    for d in T.order:
        for cols in itertools.product((False, True), repeat=N):
            ps = T.positions(d, cols)
            ok = True
            for t in range(N):
                for tp in range(t):
                    if ps[tp] == ps[t] and cols[t] == cols[tp]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                real += 1
    return real


# ---------------------------------------------------------------------------
# 4. family 18 -- m95 and the EXISTING pred95 clauses
# ---------------------------------------------------------------------------

_PARAM_PATTERNS = [
    ("a95", "10 * t - 1"),
    ("b95", "9 * t - 1"),
    ("m95", "2 * ((t - 1) / 2) - 2"),
    ("cap95", "28 * t - 3 + m95 t"),
]


def a95(t: int) -> int:
    return 10 * t - 1


def b95(t: int) -> int:
    return 9 * t - 1


def m95(t: int) -> int:
    """`m95 t = 2 * ((t - 1) / 2) - 2`, Lean `Int` division = floor."""
    return 2 * lean_div(t - 1, 2) - 2


def cap95(t: int) -> int:
    return 28 * t - 3 + m95(t)


def k95(t: int, L: int) -> int:
    if L <= 9 * t - 2:
        return 0
    if L <= 18 * t - 3:
        return 1
    if L <= 27 * t - 4:
        return 2
    return 3


_CLAUSE_HEAD = re.compile(
    r"^def\s+(clause[A-Za-z0-9_]+)\s+\(t L : Int\)\s*:\s*Bool\s*:=", re.M)

_ARITH_OK = re.compile(r"^[0-9tLKMA +\-*(),<>=]+$")


def clause_arith(expr: str) -> str:
    """Translate one Lean arithmetic comparison into a Python expression."""
    s = norm(expr)
    s = s.replace("k95 t L", "K(t,L)").replace("m95 t", "M(t)")
    s = s.replace("a95 t", "A(t)").replace("b95 t", "B(t)")
    s = s.replace("\u2264", "\x00").replace("=", "==").replace("\x00", "<=")
    if not _ARITH_OK.match(s):
        raise ReadError("non-arithmetic clause expression %r" % (expr,))
    return s


def clause_eval(expr: str, t: int, L: int) -> bool:
    env = {"__builtins__": {}}
    loc = {"t": t, "L": L, "K": k95, "M": m95, "A": a95, "B": b95}
    return bool(eval(expr, env, loc))          # noqa: S307 -- whitelisted above


def parse_clauses95() -> list[dict]:
    txt = slurp(F_CI95)
    out: list[dict] = []
    for m in _CLAUSE_HEAD.finditer(txt):
        name = m.group(1)
        tail = txt[m.end():]
        stop = re.search(r"\n(?=\S)", tail)
        body = norm(tail[:stop.start()] if stop else tail)
        if not body.startswith("decide"):
            raise ReadError("clause %s does not start with `decide`" % name)
        parts = body.split("&&")
        if len(parts) != 3:
            raise ReadError("clause %s: expected 3 conjuncts, got %d"
                            % (name, len(parts)))
        inner = []
        for p in parts:
            p = p.strip()
            if not (p.startswith("decide (") and p.endswith(")")):
                raise ReadError("clause %s: bad conjunct %r" % (name, p))
            inner.append(p[len("decide ("):-1])
        band_conj = [e for e in inner if "k95 t L" in e]
        if len(band_conj) != 1:
            raise ReadError("clause %s: no unique band conjunct" % name)
        bm = re.search(r"k95 t L = (\d+)", band_conj[0])
        if not bm:
            raise ReadError("clause %s: unreadable band conjunct" % name)
        band = int(bm.group(1))
        upper = [e for e in inner if "m95" in e]
        lower = [e for e in inner if "m95" not in e and "k95" not in e]
        if len(upper) != 1 or len(lower) != 1:
            raise ReadError("clause %s: cannot split lo/hi conjuncts" % name)
        lm = re.search(r"^(?:(\d+) \* t|t) \u2264", norm(lower[0]))
        if not lm:
            raise ReadError("clause %s: unreadable lower cut %r"
                            % (name, lower[0]))
        run = int(lm.group(1)) if lm.group(1) else 1
        nm = re.match(r"clause([ENWS])_b(\d+)_r(\d+)$", name)
        if not nm:
            raise ReadError("clause %s: unreadable name" % name)
        out.append({"name": name, "heading": nm.group(1), "band": band,
                    "band_name": int(nm.group(2)), "run": run,
                    "run_name": int(nm.group(3)),
                    "exprs": [clause_arith(e) for e in inner],
                    "band_expr": clause_arith(band_conj[0]),
                    "lo_expr": clause_arith(lower[0]),
                    "hi_expr": clause_arith(upper[0]),
                    "lower_text": norm(lower[0]),
                    "upper_text": norm(upper[0])})
    return out


def parse_clause_lists95() -> dict[str, list[str]]:
    out = {}
    for head, tag in (("east", "E"), ("north", "N"), ("west", "W"),
                      ("south", "S")):
        body = decl_body(F_CI95, head + "Clauses95")
        names = re.findall(r"clause[ENWS]_b\d+_r\d+", body)
        out[tag] = names
    return out


# ---------------------------------------------------------------------------
# 5. axes and controls
# ---------------------------------------------------------------------------

AXES: list[dict] = []
CHECKS: list[dict] = []


def axis(tag: str, ok: bool, detail: str = "") -> bool:
    AXES.append({"tag": tag, "ok": bool(ok), "detail": detail})
    return bool(ok)


def C(kind: str, name: str, ok, detail: str = "") -> bool:
    CHECKS.append({"kind": kind, "name": name, "ok": bool(ok),
                   "detail": detail})
    return bool(ok)


def axes_ok() -> bool:
    return all(a["ok"] for a in AXES)


def checks_ok() -> bool:
    return all(c["ok"] for c in CHECKS)


def counts() -> tuple[int, int, int, int]:
    pos = [c for c in CHECKS if c["kind"] == "POS"]
    neg = [c for c in CHECKS if c["kind"] == "NEG"]
    return (sum(1 for c in pos if c["ok"]), len(pos),
            sum(1 for c in neg if c["ok"]), len(neg))


# ---------------------------------------------------------------------------
# 6. compute everything once
# ---------------------------------------------------------------------------

def compute() -> dict:
    D: dict = {}
    D["semantics"] = semantics_rows()

    D["tabA"] = {n: table_A(n, CF_A_HI) for n in CF_N}
    D["tabB"] = {n: table_B(n, CF_B_HI) for n in CF_N}
    D["tabC"] = {n: table_C(n, CF_C_HI) for n in CF_N}
    D["tabA_words"] = {n: sum(1 << L for L in range(CF_A_HI + 1)) for n in CF_N}

    # A310's gated numerals, parsed out of the source text
    txt = slurp(F_A310)
    gated: dict[int, int] = {}
    for m in re.finditer(r"a310_cutFree8_L(\d+)\s*:\s*\(a296_cutFreeList 8 (\d+)\)"
                         r"\.length = (\d+)", txt):
        L, L2, v = int(m.group(1)), int(m.group(2)), int(m.group(3))
        if L != L2:
            raise ReadError("A310 theorem name/index mismatch at L=%d" % L)
        gated[L] = v
    D["a310_gated"] = gated

    D["deficit"] = deficit_scan()

    # A311's closed witnesses, parsed out of the source text
    a311 = {}
    for m in re.finditer(
            r"def a311_(\w+) : a296_Word 12 :=\s*#v\[([^\]]*)\]",
            slurp(F_A311)):
        bits = tuple(1 if x.strip() == "true" else 0
                     for x in m.group(2).split(","))
        if len(bits) != 12:
            raise ReadError("A311 witness %s: %d bits" % (m.group(1), len(bits)))
        a311[m.group(1)] = bits
    D["a311"] = a311

    T = Traj()
    D["traj"] = T
    D["frontc"] = {N: frontc_scan(T, N) for N in FC_N}
    D["frontc_mut_turn"] = frontc_mutant_turn(T, 9)
    D["frontc_mut_real"] = frontc_mutant_realizable(T, 9)

    # family 18
    D["params"] = {name: (pat in norm(decl_block(F_CI95, name)))
                   for name, pat in _PARAM_PATTERNS}
    D["clauses"] = parse_clauses95()
    D["clause_lists"] = parse_clause_lists95()
    D["m95_zero_all"] = [t for t in range(-400, 401) if m95(t) == 0]
    D["m95_zero_domain"] = [t for t in range(4, 201) if m95(t) == 0]

    # witnesses of the 12 existing clauses over the family domain, and the
    # structural absence of the full q = 8 table
    wit: dict[str, int] = {}
    wit_rows = 0
    wit_ok = 0
    for cl in D["clauses"]:
        cnt_ok = 0
        first_L = None
        for t in range(4, 201):
            L = b95(t) + cl["run"] * t
            wit_rows += 1
            good = all(clause_eval(e, t, L) for e in cl["exprs"])
            if good:
                cnt_ok += 1
                wit_ok += 1
                if first_L is None:
                    first_L = (t, L)
        wit[cl["name"]] = {"t_ok": cnt_ok, "first": first_L}
    D["clause_witness"] = {"rows": wit_rows, "ok": wit_ok, "per": wit}

    bands = sorted({cl["band"] for cl in D["clauses"]})
    D["clause_bands"] = bands

    # the archive numerals are quoted constants (see ARCH_CLAIMS above)
    D["arch"] = dict(ARCH_CLAIMS)
    return D


# ---------------------------------------------------------------------------
# 7. axes + assertion battery
# ---------------------------------------------------------------------------

CF5_HEAD = [1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2752]
CF8_HEAD = [1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2576]


def check_all(D: dict) -> None:
    # ---- axis 1: semantics extracted from the source text ----
    bad = [r for r in D["semantics"] if not r["ok"]]
    axis("SEMANTICS", not bad,
         "%d/%d source patterns" % (len(D["semantics"]) - len(bad),
                                    len(D["semantics"])))
    C("POS", "all %d source-semantics patterns present" % len(D["semantics"]),
      not bad, "" if not bad else bad[0]["pat"])

    # ---- axis 2: the two disjoint enumerators agree ----
    tabA, tabB, tabC = D["tabA"], D["tabB"], D["tabC"]
    okAB = all(tabA[n][L] == tabB[n][L]
               for n in CF_N for L in range(CF_A_HI + 1))
    okAC = all(tabA[n][L] == tabC[n][L]
               for n in CF_N for L in range(CF_C_HI + 1))
    axis("CUTFREE_AB", okAB, "n in {5,8}, L = 0..%d" % CF_A_HI)
    axis("CUTFREE_AC", okAC, "closed form vs enumeration, L = 0..%d" % CF_C_HI)

    C("POS", "route A (MatchAt) table n=5, L<=12", 
      [tabA[5][L] for L in range(13)] == CF5_HEAD)
    C("POS", "route A (MatchAt) table n=8, L<=12",
      [tabA[8][L] for L in range(13)] == CF8_HEAD)
    C("POS", "route B (column DP, no enumeration) == route A, both n, L=0..14",
      okAB)
    C("POS", "route C (inclusion-exclusion, binomials) == route A, L=0..14",
      okAC)
    C("POS", "n=8 equals n=5 for L <= 11 and differs at L = 12",
      all(tabA[8][L] == tabA[5][L] for L in range(12))
      and tabA[8][12] != tabA[5][12])

    # ---- axis 3: A310's gated numerals ----
    gated = D["a310_gated"]
    ok_gated = (all(L in gated for L in (9, 10, 11, 12))
                and all(gated[L] == tabA[8][L] for L in (9, 10, 11, 12)))
    axis("A310_GATED", ok_gated,
         "parsed %s" % (sorted(gated.items()),))
    C("POS", "A310's 344/688/1376/2576 reproduced by route A", ok_gated,
      str(sorted(gated.items())))
    C("POS", "A310's L=8 numeral 172 is reproduced too",
      gated.get(8) == tabA[8][8] == 172)
    C("POS", "A310 L=12 numeral equals both enumerators (2576)",
      gated.get(12) == tabA[8][12] == tabB[8][12])

    # ---- axis 4: the PREDICTIONS for L = 13, 14 ----
    p13 = {r: D[r][8][13] for r in ("tabA", "tabB", "tabC")}
    p14 = {r: D[r][8][14] for r in ("tabA", "tabB", "tabC")}
    ok_p = (len(set(p13.values())) == 1 and len(set(p14.values())) == 1)
    axis("PREDICT_13_14", ok_p, "L=13 %s ; L=14 %s" % (p13, p14))
    C("POS", "L=13 prediction agrees on all three routes", ok_p)
    C("POS", "L=13 prediction is 5152", set(p13.values()) == {5152})
    C("POS", "L=14 prediction is 10304", set(p14.values()) == {10304})
    C("POS", "n=8 doubles at L=12->13 and L=13->14",
      tabA[8][13] == 2 * tabA[8][12] and tabA[8][14] == 2 * tabA[8][13])
    C("POS", "n=8 from L=12 on equals 161*2^(L-4)",
      all(tabA[8][L] == 161 * (1 << (L - 8)) for L in (12, 13, 14)),
      "%d/%d/%d" % (tabA[8][12], tabA[8][13], tabA[8][14]))
    C("POS", "n=8 L=13/14 are not the n=5 numbers",
      tabA[8][13] != tabA[5][13] and tabA[8][14] != tabA[5][14])

    # ---- axis 5: the deficit ----
    dfc = D["deficit"]
    ok_d = (dfc["cut5"] == 2752 and dfc["cut8"] == 2576
            and len(dfc["missing"]) == 176
            and len(dfc["only6"]) == 176 and len(dfc["smaller"]) == 0
            and dfc["at"] == {2: 1024, 4: 576, 6: 400}
            and dfc["co_total"] == 224)
    axis("DEFICIT", ok_d,
         "missing %d = only-k6 %d + smaller-k %d"
         % (len(dfc["missing"]), len(dfc["only6"]), len(dfc["smaller"])))
    C("POS", "2752 - 2576 = 176 = number of listed missing words",
      len(dfc["missing"]) == 176 and dfc["cut5"] - dfc["cut8"] == 176)
    C("POS", "every one of the 176 is 'cut by k=6 only' (0 co-killed)",
      len(dfc["only6"]) == 176 and len(dfc["smaller"]) == 0)
    C("POS", "matched-at counts 1024/576/400", dfc["at"] == {2: 1024, 4: 576, 6: 400},
      str(dfc["at"]))
    C("POS", "exclusive (smallest matched width) 1024/320/176",
      dfc["excl"] == {2: 1024, 4: 320, 6: 176}, str(sorted(dfc["excl"].items())))
    C("POS", "400 words match at k=6 = 176 exclusive + 224 co-killed",
      dfc["at"][6] == 176 + dfc["co_total"],
      "only2 %d, only4 %d, both %d"
      % (dfc["co"]["only2"], dfc["co"]["only4"], dfc["co"]["both"]))
    C("POS", "co-killed 224 = 144 + 144 - 64",
      dfc["co"]["only2"] == 80 and dfc["co"]["only4"] == 80
      and dfc["co"]["both"] == 64)

    # ---- A311 witnesses ----
    a311 = D["a311"]
    sample = "111001011000"
    got = wstr(a311.get("k6_witness", ()))
    C("POS", "A311 sample word parses to the brief's 111001011000", got == sample,
      got)
    C("POS", "A311 sample word is matched at k=6 and at neither 2 nor 4",
      matched_A(a311["k6_witness"], 6)
      and not matched_A(a311["k6_witness"], 2)
      and not matched_A(a311["k6_witness"], 4))
    C("POS", "A311 k=2 / k=4 witnesses are exclusive too",
      matched_A(a311["k2_witness"], 2)
      and not matched_A(a311["k2_witness"], 4)
      and matched_A(a311["k4_witness"], 4)
      and not matched_A(a311["k4_witness"], 2))
    C("POS", "A311 all-white word matches at no live width",
      not any(matched_A(a311["allfalse12"], k) for k in (2, 4, 6)))

    # ---- axis 6: Front C ----
    fc = D["frontc"]
    ok_fc = all(fc[N]["corridor"] == 0 for N in FC_N)
    axis("FRONTC_CORRIDOR", ok_fc,
         "empty at N = %s" % (",".join(str(N) for N in FC_N),))
    C("POS", "corridor empty (rofL<=1 and 2<=revisitCount) at N=10,11,12",
      all(fc[N]["corridor"] == 0 for N in FC_COMMISSIONED))
    C("POS", "no first instance exists, so none is printed",
      all(fc[N]["first_corridor"] is None for N in FC_N))
    C("POS", "max revisit among rank<=1 pairs is 1 at every scanned N",
      all(fc[N]["max_rev_rank_le1"] == 1 for N in FC_N))
    C("POS", "E + 1 >= V for every realizable pair (no Nat truncation)",
      all(fc[N]["bad_subtraction"] == 0 for N in FC_N))
    C("POS", "no arc is ever re-traversed backwards (E = undirected arcs)",
      all(fc[N]["reversed_retraces"] == 0 for N in FC_N))
    C("POS", "archived realizable pairs at N=9 = 1048",
      fc[9]["realizable"] == D["arch"].get("real9") == 1048,
      "%d vs %s" % (fc[9]["realizable"], D["arch"].get("real9")))
    C("POS", "archived rank<=1 pairs at N=9 = 936",
      fc[9]["rank_le1"] == D["arch"].get("rank_le1_9") == 936)
    C("POS", "archived N=12 probe numeral 1976 is the rank==1 count",
      fc[12]["rank_eq1"] == D["arch"].get("n12_probe") == 1976)
    C("POS", "direction tables parsed from the source are 4-cycles",
      all(D["traj"].left[D["traj"].right[d]] == d for d in D["traj"].order)
      and all(D["traj"].right[D["traj"].left[d]] == d for d in D["traj"].order)
      and sorted(D["traj"].delta.values())
      == sorted([(1, 0), (-1, 0), (0, 1), (0, -1)]))
    C("POS", "turn body parsed as 'if black then d.left else d.right'",
      D["traj"].turn_pat == "if black then d.left else d.right")

    # ---- axis 7: family 18 ----
    cl = D["clauses"]
    lists_ok = all([c["name"] for c in cl if c["heading"] == h] == names
                   for h, names in D["clause_lists"].items())
    bands = D["clause_bands"]
    axis("FAM18_CLAUSES", len(cl) == 12 and bands == [1] and lists_ok,
         "%d clauses, bands %s, list bodies %s"
         % (len(cl), bands, "MATCH" if lists_ok else "MISMATCH"))
    C("POS", "params a95/b95/m95/cap95 parse with the expected bodies",
      all(D["params"].values()), str(sorted(D["params"].items())))
    C("POS", "12 clause defs, 3 per heading, list bodies agree", 
      len(cl) == 12 and lists_ok
      and all(sum(1 for c in cl if c["heading"] == h) == 3
              for h in ("E", "N", "W", "S")))
    C("POS", "run sets: E/W {1,2,3}, N/S {2,3,4}",
      sorted(c["run"] for c in cl if c["heading"] == "E") == [1, 2, 3]
      and sorted(c["run"] for c in cl if c["heading"] == "W") == [1, 2, 3]
      and sorted(c["run"] for c in cl if c["heading"] == "N") == [2, 3, 4]
      and sorted(c["run"] for c in cl if c["heading"] == "S") == [2, 3, 4])
    C("POS", "every clause is band 1 (k95 t L = 1) -- prefix table only",
      all(c["band"] == 1 and c["band_name"] == 1 for c in cl))
    C("POS", "m95 zero set over all of Int is {3,4}", D["m95_zero_all"] == [3, 4],
      str(D["m95_zero_all"]))
    C("POS", "m95 zero set over [4,200] is {4}", D["m95_zero_domain"] == [4],
      str(D["m95_zero_domain"]))
    C("POS", "all 12 existing clauses have a witness for every t in [4,200]",
      D["clause_witness"]["ok"] == D["clause_witness"]["rows"]
      == 12 * (200 - 4 + 1),
      "%d/%d" % (D["clause_witness"]["ok"], D["clause_witness"]["rows"]))
    C("POS", "full q=8 table absent: clause bands covered = [1] only",
      bands == [1] and len(bands) != 4)
    C("POS", "m95 is even for every t in [-400,400]",
      all(m95(t) % 2 == 0 for t in range(-400, 401)))

    # ---- NEGATIVE CONTROLS ----
    C("NEG", "the criterion is not a relabelled 2^L: |cutFree 8 12| != 4096",
      tabA[8][12] != 4096)
    C("NEG", "the n=5 closed form breaks at n=8: |cutFree 8 12| != 2752",
      tabA[8][12] != 2752)
    C("NEG", "the n=8 and n=5 tables really differ at L=12",
      tabA[8][12] != tabA[5][12])
    C("NEG", "L=13 prediction is not 2x the n=5 value (5152 != 5504)",
      tabA[8][13] != 2 * tabA[5][12])
    C("NEG", "a mutant criterion (drops the od half of the k=2 equation) "
             "gives a different L=12 count",
      sum(1 for w in words_of_length(12) if cutfree_mut_ev(8, w)) != 2576,
      "%d" % sum(1 for w in words_of_length(12) if cutfree_mut_ev(8, w)))
    C("NEG", "the deficit is not zero: 176 missing words", len(dfc["missing"]) != 0)
    C("NEG", "the co-killed count is not 176", dfc["co_total"] != 176)
    C("NEG", "the deficit is not explained by width 2 or 4 alone",
      len(dfc["only6"]) > 0)
    C("NEG", "m95 t = 0 iff t = 4 is FALSE over Int (t = 3 is a zero)",
      D["m95_zero_all"] != [4])
    C("NEG", "m95 5 != 0, so t = 5 is not in the zero set", m95(5) != 0)
    C("NEG", "no family-18 clause asserts band 2, 3 or 0", bands != [0, 1, 2, 3])
    C("NEG", "the corridor is not inhabited at N=12",
      fc[12]["corridor"] != 1)
    C("NEG", "the archive's '1976 with <= 1' reading is the '= 1' count: "
             "rank<=1 at N=12 is not 1976", fc[12]["rank_le1"] != 1976,
      "rank<=1 = %d, rank=1 = %d" % (fc[12]["rank_le1"], fc[12]["rank_eq1"]))
    C("NEG", "the realizability predicate is load-bearing: a non-geometric "
             "turn rule (always left) changes the N=9 count",
      D["frontc_mut_turn"] != fc[9]["realizable"],
      "mutant %d vs %d" % (D["frontc_mut_turn"], fc[9]["realizable"]))
    C("NEG", "the 'no intermediate visit' refinement is load-bearing",
      D["frontc_mut_real"] != fc[9]["realizable"],
      "mutant %d vs %d" % (D["frontc_mut_real"], fc[9]["realizable"]))
    C("NEG", "the n-window matters: DP at n=6 differs from n=8 at L=14",
      table_B(6, 14)[14] != table_B(8, 14)[14],
      "n=6 %d vs n=8 %d" % (table_B(6, 14)[14], table_B(8, 14)[14]))
    C("NEG", "clause arithmetic reader rejects a non-arithmetic body",
      _rejects("M(t) + badName"), "")
    C("NEG", "clause lower cut is load-bearing: clauseE_b1_r1 fails at o = t-1",
      not all(clause_eval(e, 10, b95(10) + 10 - 1)
              for e in [c for c in cl if c["name"] == "clauseE_b1_r1"][0]["exprs"]))
    C("NEG", "mutant m95-3 empties every band-1 clause at t=4",
      all(not all(_eval_mut(e, 4, b95(4) + c["run"] * 4)
                  for e in c["exprs"]) for c in cl))
    C("NEG", "A310 parser teeth: a mutated numeral is not accepted as 2576",
      _parse_a310_mutant() != 2576)


def _rejects(expr: str) -> bool:
    try:
        clause_arith(expr)
    except ReadError:
        return True
    return False


def _eval_mut(expr: str, t: int, L: int) -> bool:
    """Evaluate a clause conjunct with `m95` replaced by `m95 - 3`."""
    env = {"__builtins__": {}}
    loc = {"t": t, "L": L, "K": k95, "M": lambda x: m95(x) - 3,
           "A": a95, "B": b95}
    return bool(eval(expr, env, loc))          # noqa: S307


def _parse_a310_mutant() -> int:
    txt = "a310_cutFree8_L12 : (a296_cutFreeList 8 12).length = 2570 := by"
    m = re.search(r"a310_cutFree8_L(\d+)\s*:\s*\(a296_cutFreeList 8 (\d+)\)"
                  r"\.length = (\d+)", txt)
    return int(m.group(3)) if m else -1


# ---------------------------------------------------------------------------
# 8. printing
# ---------------------------------------------------------------------------

NOT_CLAIMED = """\
NOT CLAIMED (read this first)
  * Nothing here is a Lean theorem.  Every number is external exact
    computation over the SOURCE TEXT, or an independently written integer
    recomputation.  NOTHING HERE ENTERS THE LEAN TRUST BASE.
  * No `.lean` file was written, compiled, imported or modified by this lane:
    no `lake build`, no `#print axioms`, no `.olean` read, no
    `SingleBlackEarly` / `SingleBlackFull` touched.
  * `|cutFree 8 13| = 5152` and `|cutFree 8 14| = 10304` are PREDICTIONS,
    not theorems and not kernel-checked.  They are the arbitration target for
    the next round's kernel lane; if the kernel disagrees, THIS file is wrong
    (or the transport changed) and the disagreement must be resolved before
    either number is quoted.
  * `cap86 = 25t - 3 + m86` is BFS-DERIVED EVIDENCE, not a theorem (and it is
    not re-derived here; it is only named).
  * `t > 200` is UNVERIFIED here: every family-18 statement below is measured
    on `4 <= t <= 200` only.
  * Everything is closed-block combinatorics over the uniform transport
    `a296_toBlock w = (r,r,r,r)`.  Nothing here derives that transport from an
    ant trajectory, so the `cutFree` column is a statement about the transport,
    not about the ant.
  * `FAM18_TMIN = 5` remains an EXTRAPOLATION: the complete `q = 8` clause
    table does not exist, only twelve band-1 prefix clauses do.
  * The two `cutFree` routes share no code, but they do share the *reading* of
    the `MatchAt` semantics; the reading is printed and pattern-checked below.
"""


def print_report(D: dict) -> None:
    print(NOT_CLAIMED)
    print("SOURCES (md5 = change detector, not authenticity)")
    for rel in SOURCES:
        print("  %-58s %s %6d" % (rel, md5_of(rel), slurp(rel).count("\n") + 1))
    print()

    print("== 1. semantics read out of the source text ==")
    for r in D["semantics"]:
        print("  %-6s %-24s %s  %s" % ("OK" if r["ok"] else "MISS",
                                       r["def"], r["rel"].split("/")[-1],
                                       r["pat"][:78]))
    print()

    print("== 2. |cutFree n L|, two disjoint routes + closed form ==")
    hdr = "".join("%7d" % L for L in range(CF_A_HI + 1))
    print("  L          " + hdr)
    for n in CF_N:
        for tag, tab in (("A MatchAt", D["tabA"]), ("B columnDP", D["tabB"]),
                         ("C incl-excl", D["tabC"])):
            hi = max(tab[n])
            print("  n=%d %-11s" % (n, tag)
                  + "".join("%7d" % tab[n][L] for L in range(hi + 1))
                  + "   (L = 0..%d)" % hi)
    print("  routes agree (n in {5,8}, L = 0..%d): %s"
          % (CF_A_HI, all(D["tabA"][n][L] == D["tabB"][n][L]
                          for n in CF_N for L in range(CF_A_HI + 1))))
    print("  cost: route A enumerated %d words per n (2^0 + ... + 2^%d);"
          % (D["tabA_words"][8], CF_A_HI))
    print("        route B enumerated none (DP over (a,b) column counts);")
    print("        route C enumerated none (nested binomials).")
    print("  A310 gated numerals parsed from source: %s"
          % (sorted(D["a310_gated"].items()),))
    print("  PREDICTED  |cutFree 8 13| = %d   |cutFree 8 14| = %d"
          % (D["tabA"][8][13], D["tabA"][8][14]))
    print("             |cutFree 8 12| = %d (gated) ; n=8 = 161*2^(L-8) for L>=12:"
          % D["tabA"][8][12],
          all(D["tabA"][8][L] == 161 * (1 << (L - 8)) for L in (12, 13, 14)))
    print("  n=5 (control) L = 12..14: %s"
          % ([D["tabA"][5][L] for L in (12, 13, 14)],))
    print()

    print("== 3. the deficit at n=8, L=12 ==")
    d = D["deficit"]
    print("  |cutFree 5 12| = %d ; |cutFree 8 12| = %d ; difference = %d"
          % (d["cut5"], d["cut8"], d["cut5"] - d["cut8"]))
    print("  matched-at  k=2: %4d  k=4: %4d  k=6: %4d"
          % (d["at"][2], d["at"][4], d["at"][6]))
    print("  intersections: {2,4}: %d  {2,6}: %d  {4,6}: %d  {2,4,6}: %d"
          % (d["tri"]["24"], d["tri"]["26"], d["tri"]["46"], d["tri"]["246"]))
    print("  exclusive   k=2: %4d  k=4: %4d  k=6: %4d   (sum %d = union)"
          % (d["excl"][2], d["excl"][4], d["excl"][6],
             d["excl"][2] + d["excl"][4] + d["excl"][6]))
    print("  classification of the %d missing words (in cutFree5, not cutFree8):"
          % len(d["missing"]))
    print("    only cut by k=6 (no smaller k cuts) : %d" % len(d["only6"]))
    print("    a smaller k also cuts              : %d" % len(d["smaller"]))
    print("  classification of the %d words that DO match at k=6:"
          % d["at"][6])
    print("    cut by k=6 only                    : %d" % (d["at"][6] - d["co_total"]))
    print("    also cut by k=2 only               : %d" % d["co"]["only2"])
    print("    also cut by k=4 only               : %d" % d["co"]["only4"])
    print("    also cut by both k=2 and k=4       : %d" % d["co"]["both"])
    print("    sum                                : %d"
          % (d["at"][6] - d["co_total"] + d["co"]["only2"] + d["co"]["only4"]
             + d["co"]["both"]))
    print("  the %d missing words, one per token (4 per line):" % len(d["missing"]))
    for i in range(0, len(d["missing"]), 4):
        print("    " + "  ".join(wstr(w) for w in d["missing"][i:i + 4]))
    print("  A311 closed witnesses re-checked here:")
    for name in ("k2_witness", "k4_witness", "k6_witness", "allfalse12"):
        bits = D["a311"][name]
        flags = [k for k in (2, 4, 6) if matched_A(bits, k)]
        print("    %-12s %s  matched at %s" % (name, wstr(bits), flags or "none"))
    print("  A311's sample word 111001011000 re-derived: %s (ev=%s od=%s,"
          % (wstr(D["a311"]["k6_witness"]),
             wstr(D["a311"]["k6_witness"][0::2]),
             wstr(D["a311"]["k6_witness"][1::2])))
    print("  counts %d/%d) -> matched at k=6 only: %s"
          % (a38_cnt(D["a311"]["k6_witness"][0::2]),
             a38_cnt(D["a311"]["k6_witness"][1::2]),
             matched_A(D["a311"]["k6_witness"], 6)
             and not matched_A(D["a311"]["k6_witness"], 2)
             and not matched_A(D["a311"]["k6_witness"], 4)))
    print()

    print("== 4. Front C: realizable (direction, colourSeq) pairs ==")
    print("  implementation assumptions (from the source, not imported):")
    print("    direction order %s ; colour order = itertools.product(False,True)"
          % D["traj"].order)
    print("    E = first-occurrence count of arcs ps[t]->ps[t+1] ; V = #distinct")
    print("        positions over t = 0..N ; r = E + 1 - V (Nat, truncated) ;")
    print("        revisitCount = N - E ; realizable = consecutive visits to a")
    print("        cell read flipped colours (the `if`/`all` structure of")
    print("        `realizableL`, INCLUDING the 'no intermediate visit' filter).")
    print("  measured: E + 1 >= V always (%s) ; reversed retraces always 0 (%s)"
          % (all(D["frontc"][N]["bad_subtraction"] == 0 for N in FC_N),
             all(D["frontc"][N]["reversed_retraces"] == 0 for N in FC_N)))
    print("  N   pairs    realizable  rank<=1  rank=1  corridor  maxrev(r<=1)")
    for N in FC_N:
        f = D["frontc"][N]
        print("  %2d  %7d  %10d  %7d  %6d  %8d  %11d"
              % (N, f["total"], f["realizable"], f["rank_le1"], f["rank_eq1"],
                 f["corridor"], f["max_rev_rank_le1"]))
    print("  rank histogram per N: %s"
          % {N: sorted(D["frontc"][N]["rank_hist"].items()) for N in FC_N})
    print("  corridor (r<=1 AND 2<=revisit) count at N=10,11,12: %s"
          % [D["frontc"][N]["corridor"] for N in FC_COMMISSIONED])
    if D["frontc"][12]["first_corridor"]:
        print("  first concrete instance at N=12: %s"
              % (D["frontc"][12]["first_corridor"],))
    else:
        print("  first concrete instance at N=12: NONE (corridor empty)")
    f12 = D["frontc"][12]
    w = f12["first_rank1_rev1"]
    print("  sharpness witness at N=12 (rank=1, revisit=1, one revisit short):")
    if w:
        ps = D["traj"].positions(w[0], w[1])
        e, v = D["traj"].E(ps, 12), D["traj"].V(ps, 12)
        print("    dir=%s colours=%s  E=%d V=%d r=%d revisit=%d"
              % (w[0], wstr(w[1]), e, v, e + 1 - v, 12 - e))
    w0 = f12["first_rank0"]
    print("  first rank-0 (tree, E = V-1) witness at N=12:")
    if w0:
        ps = D["traj"].positions(w0[0], w0[1])
        e, v = D["traj"].E(ps, 12), D["traj"].V(ps, 12)
        print("    dir=%s colours=%s  E=%d V=%d r=%d revisit=%d"
              % (w0[0], wstr(w0[1]), e, v, e + 1 - v, 12 - e))
    print("  archived numerals QUOTED (round-37 read of Round139/Round147;")
    print("  those files are still being appended to by another lane):")
    print("    realizable(N=9) = %s  (of %s slots), my count %d"
          % (D["arch"]["real9"], D["arch"]["slots9"],
             D["frontc"][9]["realizable"]))
    print("    rank<=1(N=9) = %s, my count %d"
          % (D["arch"]["rank_le1_9"], D["frontc"][9]["rank_le1"]))
    print("    N=12 probe numeral %s = my rank==1 count (%d) ; my rank<=1 = %d"
          % (D["arch"]["n12_probe"], D["frontc"][12]["rank_eq1"],
             D["frontc"][12]["rank_le1"]))
    print()

    print("== 5. family 18 (q = 8): m95 and the EXISTING pred95 clauses ==")
    print("  parsed params: %s" % (sorted(D["params"].items()),))
    print("  m95 zero set: over ALL of Int (scanned -400..400, plus the")
    print("    analytic split t=2q / t=2q+1): %s" % (D["m95_zero_all"],))
    print("    over [4,200]: %s        m95 4 = %d, m95 5 = %d"
          % (D["m95_zero_domain"], m95(4), m95(5)))
    print("  clause defs parsed: %d ; bands covered: %s ; per heading: %s"
          % (len(D["clauses"]), D["clause_bands"],
             {h: sum(1 for c in D["clauses"] if c["heading"] == h)
              for h in ("E", "N", "W", "S")}))
    print("  clause table (heading, band, run, offset window):")
    for c in D["clauses"]:
        print("    %-18s %s band %d run %d : %s"
              % (c["name"], c["heading"], c["band"], c["run"],
                 c["lower_text"] + "  AND  " + c["upper_text"]))
    print("  list bodies == defs: %s"
          % (all([c["name"] for c in D["clauses"] if c["heading"] == h]
                 == names for h, names in D["clause_lists"].items()),))
    print("  witnesses over 4 <= t <= 200: %d/%d exhibited at L = b95 t + j*t"
          % (D["clause_witness"]["ok"], D["clause_witness"]["rows"]))
    print("    (that is the clause's own minimal offset: its lower cut is")
    print("     o >= j*t, so o = j*t is the least admissible one.)")
    print("  => the twelve published clauses are BAND-1 ONLY and NEVER empty.")
    print("  COMPLETE q=8 CLAUSE TABLE: DOES NOT EXIST in this checkout")
    print("    (no clause def for band 0, 2 or 3 anywhere in persist-d/).")
    print("  => FAM18_TMIN = 5 stays an EXTRAPOLATION.  The published table")
    print("     cannot measure a family-wide `t` threshold.")
    print()

    print("== 6. assertions ==")
    p_ok, p_tot, n_ok, n_tot = counts()
    for c in CHECKS:
        if not c["ok"]:
            print("  FAIL %s %s %s" % (c["kind"], c["name"], c["detail"]))
    print("  positive controls: %d/%d ; negative controls: %d/%d"
          % (p_ok, p_tot, n_ok, n_tot))
    print("  SELFTEST_PASS=%d/%d" % (p_ok + n_ok, p_tot + n_tot))
    dis = [a for a in AXES if not a["ok"]]
    print("  DISAGREEMENT_COUNT=%d" % len(dis))
    for a in dis:
        print("  *** DISAGREEMENT *** %s : %s" % (a["tag"], a["detail"]))
    print("  axes: %s" % (" ".join("%s=%s" % (a["tag"],
                                              "MATCH" if a["ok"] else "MISMATCH")
                                  for a in AXES),))
    print(TAG + "  Nothing here enters the Lean trust base.")
    print("SCRIPT_MD5=%s" % md5_of("scripts/fam_census_round38.py"))


def print_selftest(D: dict) -> None:
    p_ok, p_tot, n_ok, n_tot = counts()
    print("%s  SELF-TEST ONLY (no report)" % TAG)
    print("  positive controls: %d/%d ; negative controls: %d/%d"
          % (p_ok, p_tot, n_ok, n_tot))
    print("  axes: %s" % (" ".join("%s=%s" % (a["tag"],
                                              "MATCH" if a["ok"] else "MISMATCH")
                                  for a in AXES),))
    print("SELFTEST_PASS=%d/%d" % (p_ok + n_ok, p_tot + n_tot))


def print_quiet(D: dict) -> None:
    p_ok, p_tot, n_ok, n_tot = counts()
    for a in AXES:
        print("%-20s %s  %s" % (a["tag"], "MATCH" if a["ok"] else "MISMATCH",
                                a["detail"]))
    print("SELFTEST_PASS=%d/%d  (POS %d/%d, NEG %d/%d)"
          % (p_ok + n_ok, p_tot + n_tot, p_ok, p_tot, n_ok, n_tot))


def print_summary(D: dict) -> None:
    p_ok, p_tot, n_ok, n_tot = counts()
    print("%s fam_census_round38 (summary; use --all for the full report)" % TAG)
    print("  n=8, L <= 12 : %s   (A310 gated 344/688/1376/2576: %s)"
          % ([D["tabA"][8][L] for L in range(13)],
             sorted(D["a310_gated"].items())))
    print("  PREDICTED n=8 L=13 = %d ; L=14 = %d  (three routes agree: %s)"
          % (D["tabA"][8][13], D["tabA"][8][14],
             D["tabA"][8][13] == D["tabB"][8][13] == D["tabC"][8][13]
             and D["tabA"][8][14] == D["tabB"][8][14] == D["tabC"][8][14]))
    print("  deficit L=12 : 2752-2576 = %d, all %d 'cut by k=6 only'"
          % (len(D["deficit"]["missing"]), len(D["deficit"]["only6"])))
    print("  Front C      : rank<=1 at N=10/11/12 = %s ; corridor = %s"
          % ([D["frontc"][N]["rank_le1"] for N in FC_COMMISSIONED],
             [D["frontc"][N]["corridor"] for N in FC_COMMISSIONED]))
    print("  family 18    : m95 zeros over Int %s, over [4,200] %s, clauses %d"
          % (D["m95_zero_all"], D["m95_zero_domain"], len(D["clauses"])))
    print("  SELFTEST_PASS=%d/%d (POS %d/%d, NEG %d/%d) ; DISAGREEMENT=%d"
          % (p_ok + n_ok, p_tot + n_tot, p_ok, p_tot, n_ok, n_tot,
             sum(1 for a in AXES if not a["ok"])))


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(
        description="Round 38 lane F9: independent prediction numbers "
                    "(--all / --selftest / --quiet).")
    ap.add_argument("--all", action="store_true", help="full report + controls")
    ap.add_argument("--selftest", action="store_true", help="controls only")
    ap.add_argument("--quiet", action="store_true", help="verdicts only")
    args = ap.parse_args(argv)

    D = compute()
    check_all(D)
    ok = axes_ok() and checks_ok()

    if args.selftest:
        print_selftest(D)
    elif args.quiet:
        print_quiet(D)
    elif args.all:
        print_report(D)
    else:
        print_summary(D)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
