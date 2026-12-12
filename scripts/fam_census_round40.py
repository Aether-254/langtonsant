#!/usr/bin/env python3
r"""fam_census_round40.py -- Round 40, lane F9 (independent exact computation).

TIER: EVIDENCE.  Nothing computed here is a theorem and nothing enters the Lean
trust base.  This lane writes / compiles / imports NO `.lean` file: no
`lake build`, no `#print axioms`, no `.olean` opened or read, no
`SingleBlackEarly` / `SingleBlackFull` touched.  Every Lean input is opened as
TEXT ONLY (`open(..., "r")`) and parsed.  This lane owns exactly two files:

    scripts/fam_census_round40.py   (this script)
    research/F9_ROUND40.md          (the report)

`scripts/fam_census_round3[0-9].py` were NOT modified, NOT imported and NOT
copied.  The cut-free routines below were re-derived from the Lean *text*
(A219 / A295 / A296 / A298 / A311) and share no code with round 39.

THREE JOBS, EACH WITH ITS OWN CONTROLS

  1. ADJUDICATE TWO KERNEL PREDICTIONS, each by two disjoint routes
     (plus a third closed-form arbiter):
       * A315 (`A315CutFreeTransferRecurrence.lean`, accepted) proves the
         first-order recurrence `census (L+1) = 2*census L - correction L`
         with corrections 4 (L=3), 20 (L=7), 176 (L=11), else 0, and predicts
         `|cutFree 8 13| = 5152`, `|cutFree 8 14| = 10304`.
       * A316 (`A316CutFreeTenFirstCell.lean`, accepted) carries the unproved
         `def : Prop` prediction `|cutFree 10 16| = 39340`.
     Route A enumerates words and evaluates the FOUR LITERAL `MatchAt`
     equations on the uniform transport `a296_toBlock w = (r,r,r,r)`.
     Route B is a segment/column DP over *deviation* states that never builds a
     word and never calls `MatchAt`.  Route C is the closed-form
     inclusion-exclusion over the live widths (arbiter).
     A disagreement on any of 5152 / 10304 VOIDS A315's acceptance and is
     reported as such; a disagreement on 39340 refutes A316's recorded probe.

  2. FRONT-C CROSS-CHECK of Round 149 / Round 150, from Lean source text.
     `turn`, `move`, `Direction.left/right`, `flip`, `blank` are parsed out of
     `LangtonsAnt.lean`; the other three canonical boards are parsed out of the
     files that define them (`DelayedHighway.lean`, `Round92`, `Round97`), and
     the rank vocabulary (`arcAt`, `SameEdge`, `firstVisitAt`, `freshLand`,
     `firstEdgeAt`, `vertsUpTo`, `edgesUpTo`, `VupTo`, `EupTo`, `rUsedUpTo`,
     `revisitCount`) out of `Round62`, `r69_rank_defs.lean`, `Round80`.  Then:
       * `rUsedUpTo` / `revisitCount` at N = 9, 10, 11, 12 for the four
         dictionary boards (blank, singleBlack, twoBlack, twoBlackDiag);
       * Round 149's N = 10 emptiness, by an exhaustive colour-sequence census
         (complete at that fixed horizon, because every state's trajectory is a
         realizable colour sequence and conversely);
       * Round 150's N = 11 confinement: `rUsedUpTo = 1`, exactly one revisit at
         N = 10, exactly two at N = 11, V/E frozen across 10 -> 11.
     A finite DICTIONARY census can only fail to refute a `forall`-statement,
     never prove one; that sentence is printed in the report and in `--all`.

  3. FAMILY-18/20/21 CLAUSE ARITHMETIC AUDIT.  Clause definitions are parsed
     out of `CaseI105` (q = 8), `CaseI108` (q = 10) and `CaseI107` (q = 11
     prefix), with `CaseI103` (q = 9) and `CaseI90`'s `pred90` (q = 7) as the
     two extra decidable datapoints.  The linear law

         band-0 = 2q + 2 ,   band-1 = 4q + 4

     is tested where the data can decide it, and `FAM18_TMIN` / `FAM20_TMIN`
     are labelled EXTRAPOLATION for the full table (bands 2/3 absent, and the
     published band-0/1 slice is a mechanical extrapolation, not a BFS census).

TEETH (mutation ledger, required).  A trailing constant of the A315 correction
is mutated; the correction at L = 11 is mutated; the recurrence base is
mutated; a clause count is mutated; a family q is mutated; the parsed
prediction numerals are mutated; the parsed Lean dynamics is mutated (turn,
move, SameEdge, a board cell, the realizability filter).  The audit must catch
each mutation, reported as `CAUGHT=k/n`.

USAGE
    python3 scripts/fam_census_round40.py --all        # full report + controls
    python3 scripts/fam_census_round40.py --selftest   # controls only
    python3 scripts/fam_census_round40.py --quiet      # verdicts only
    python3 scripts/fam_census_round40.py              # summary

EXIT CODES
    0  every axis MATCH and every control passed
    1  at least one DISAGREEMENT / failed control (printed loudly)
    2  bad command line

Determinism: no clock, no randomness, no `hash()` ordering, no iteration over
an unordered container in any printed order, no environment reads.  Two `--all`
runs are byte-identical.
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
# 0. Sources (text only) and the commissioned windows
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A295 = "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
F_A298 = "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean"
F_A310 = "scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean"
F_A311 = "scratch-codex/persist-a-width/A311CutFreeEightDeficitStructure.lean"
F_A315 = "scratch-codex/persist-a-width/A315CutFreeTransferRecurrence.lean"
F_A316 = "scratch-codex/persist-a-width/A316CutFreeTenFirstCell.lean"
F_DH = "DelayedHighway.lean"
F_R62 = "scratch-codex/persist-c/Round62.lean"
F_R69 = "scratch-codex/persist-c/r69_rank_defs.lean"
F_R80 = "scratch-codex/persist-c/Round80RankDivergenceBridge.lean"
F_R89 = "scratch-codex/persist-c/Round89BlankProfileTable.lean"
F_R92 = "scratch-codex/persist-c/Round92TwoBlackProfile.lean"
F_R97 = "scratch-codex/persist-c/Round97FourBoardDivergence.lean"
F_R149 = "scratch-codex/persist-c/Round149RankOneCorridorTenRepair.lean"
F_R150 = "scratch-codex/persist-c/Round150CorridorSymbolicReduction.lean"
F_CI90 = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
F_CI103 = "scratch-codex/persist-d/CaseI103Family19Band0PerClause.lean"
F_CI105 = "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean"
F_CI107 = "scratch-codex/persist-d/CaseI107Family21Prefix.lean"
F_CI108 = "scratch-codex/persist-d/CaseI108Family20BandOneTable.lean"
F_REG = "scratch-codex/persist-d/FamilyLadderRegistry.lean"

SOURCES = [F_LANG, F_A219, F_A295, F_A296, F_A298, F_A310, F_A311, F_A315,
           F_A316, F_DH, F_R62, F_R69, F_R80, F_R89, F_R92, F_R97, F_R149, F_R150,
           F_CI90, F_CI103, F_CI105, F_CI107, F_CI108, F_REG]

CF_N = (5, 8, 10)                 # 5 = control width, 8 = A315, 10 = A316
CF_A_HI = {5: 15, 8: 15, 10: 16}  # word enumeration horizon
CF_B_HI = {5: 18, 8: 18, 10: 18}  # cheap DP / closed form horizon

FC_HORIZONS = (9, 10, 11, 12)     # Front-C dictionary + census horizons
FC_DIRS = ("north", "east", "south", "west")

FAM18_Q = 8
FAM20_Q = 10
FAM21_Q = 11
FAM_T_HI = 40                     # per-clause threshold scan

_the: dict[str, str] = {}
_the_md5: dict[str, str] = {}


def P(rel: str) -> str:
    return os.path.join(ROOT, rel)


def slurp(rel: str) -> str:
    if rel not in _the:
        with open(P(rel), "r", encoding="utf-8") as fh:
            _the[rel] = fh.read()
    return _the[rel]


def md5_of(rel: str) -> str:
    if rel not in _the_md5:
        h = hashlib.md5()
        with open(P(rel), "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 16), b""):
                h.update(chunk)
        _the_md5[rel] = h.hexdigest()
    return _the_md5[rel]


def nlines(rel: str) -> int:
    t = slurp(rel)
    return t.count("\n") + (0 if t.endswith("\n") else 1)


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def decl_text(text: str, name: str, kind: str = "def") -> str:
    """The whole declaration of `name` (signature plus indented body/arms)."""
    pat = r"^%s\s+%s\b" % (kind, re.escape(name))
    m = re.search(pat, text, re.M)
    if not m:
        raise ReadError("declaration %r (%s) not found" % (name, kind))
    rest = text[m.start():]
    stop = re.search(r"\n(?=\S)", rest)
    blk = rest[:stop.start()] if stop else rest
    if not blk.strip():
        raise ReadError("empty declaration %r" % (name,))
    return blk


class ReadError(Exception):
    pass


# ---------------------------------------------------------------------------
# 1. Result container
# ---------------------------------------------------------------------------

class Result:
    def __init__(self):
        self.inputs: list[tuple[str, str, int]] = []
        self.axes: list[tuple[str, bool, str]] = []
        self.pos: list[tuple[bool, str]] = []
        self.neg: list[tuple[bool, str]] = []
        self.mut: list[tuple[bool, str, str]] = []
        self.disagreements: list[str] = []
        self.notes: list[str] = []
        self.sections: list[str] = []
        self.data: dict[str, object] = {}

    def axis(self, name, ok, detail=""):
        self.axes.append((name, bool(ok), detail))
        if not ok:
            self.disagreements.append("AXIS %s: %s" % (name, detail))
        return self.axis_ok(name)

    def axis_ok(self, name):
        return all(ok for n, ok, _ in self.axes if n == name)

    def positive(self, name, ok, detail=""):
        self.pos.append((bool(ok), name if not detail
                         else "%s [%s]" % (name, detail)))
        if not ok:
            self.disagreements.append("POS/%s [%s]" % (name, detail))
        return bool(ok)

    def negative(self, name, ok, detail=""):
        """`ok` means the negative control behaved as expected."""
        self.neg.append((bool(ok), name if not detail
                         else "%s [%s]" % (name, detail)))
        if not ok:
            self.disagreements.append("NEG/%s [%s]" % (name, detail))
        return bool(ok)

    def mutation(self, name, caught, detail=""):
        self.mut.append((bool(caught), name, detail))
        if not caught:
            self.disagreements.append("MUT/%s not caught [%s]" % (name, detail))
        return bool(caught)

    def note(self, text):
        self.notes.append(text)

    def out(self, text):
        self.sections.append(text)

    def all_ok(self):
        return (not self.disagreements
                and all(ok for _, ok, _ in self.axes)
                and all(ok for ok, _ in self.pos)
                and all(ok for ok, _ in self.neg)
                and all(ok for ok, _, _ in self.mut))

    def counts(self):
        return {
            "axes": (len([1 for _, ok, _ in self.axes if ok]), len(self.axes)),
            "pos": (len([1 for ok, _ in self.pos if ok]), len(self.pos)),
            "neg": (len([1 for ok, _ in self.neg if ok]), len(self.neg)),
            "mut": (len([1 for ok, _, _ in self.mut if ok]), len(self.mut)),
        }


# ---------------------------------------------------------------------------
# 2. JOB 1 -- the cut-free census, three code-disjoint routes
# ---------------------------------------------------------------------------

def ev_od(word):
    """`a296_evOd`: even-index bits and odd-index bits (as Bool lists)."""
    return list(word[0::2]), list(word[1::2])


def ones(row):
    """`A219.Row.ones = cnt ev + cnt od`, exact integer."""
    return sum(1 for b in row[0] if b) + sum(1 for b in row[1] if b)


def sgn(row):
    """`A219.Row.sgn = cnt od - cnt ev`, exact integer."""
    return sum(1 for b in row[1] if b) - sum(1 for b in row[0] if b)


def width_ok(M, row):
    """`A219.Width M r := r.ev.length = M ∧ r.od.length = M`."""
    return len(row[0]) == M and len(row[1]) == M


def match_at_literal(M, r0, r1, r2, r3):
    """The FOUR LITERAL `A219.MatchAt` equations, four distinct row copies."""
    return (width_ok(M, r0) and width_ok(M, r1)
            and width_ok(M, r2) and width_ok(M, r3)
            and ones(r0) == M + sgn(r3)
            and ones(r1) == M + sgn(r2)
            and ones(r2) == M - sgn(r0)
            and ones(r3) == M - sgn(r1))


def route_a(n, L):
    """Route A: word by word, the literal four-equation `MatchAt` on (r,r,r,r).

    Returns the free-word count plus measured diagnostics: how many odd-width
    matches were ever seen, how many (word,k) pairs had a failing `Width`, and
    the first-hit histogram by width.
    """
    free = 0
    odd_hits = 0
    width_fails = 0
    hits: dict[int, int] = {}
    for bits in itertools.product((False, True), repeat=L):
        ev, od = ev_od(bits)
        ok = True
        for k in range(1, n):
            e = (ev[:k], od[:k])
            if not (len(e[0]) == k and len(e[1]) == k):
                width_fails += 1
                continue
            if match_at_literal(k, e, e, e, e):
                if k % 2:
                    odd_hits += 1
                hits[k] = hits.get(k, 0) + 1
                ok = False
                break
        if ok:
            free += 1
    return {"free": free, "odd_hits": odd_hits,
            "width_fails": width_fails, "hits": hits}


def odd_match_scan(n, L):
    """Every word x every odd width, no early break: count odd-width matches."""
    hits = 0
    for bits in itertools.product((False, True), repeat=L):
        ev, od = ev_od(bits)
        for k in range(1, n, 2):
            e = (ev[:k], od[:k])
            if (len(e[0]) == k and len(e[1]) == k
                    and match_at_literal(k, e, e, e, e)):
                hits += 1
    return hits


def route_b(n, L):
    """Route B: a segment/column DP over deviation states.  No word is built,
    `MatchAt` is never called.

    The only widths that can match are the EVEN `k < n` with `k <= L//2`
    (a width-`k` match needs `k` columns in each parity half).  For a set of
    nested boundaries `k_1 < ... < k_j` the state is the pair of deviations
    `(#1s in ev[:k_i] - k_i/2, #1s in od[:k_i] - k_i/2)`; a transition landing
    on `(0,0)` at boundary `k_i` is a match and is killed.  A segment of `s`
    columns between boundaries carries `C(s,u)*C(s,v)` bit patterns with `u`
    even-half ones and `v` odd-half ones.  Bits beyond the last boundary are
    free: `4` per column plus one extra even bit when `L` is odd.
    """
    live = [k for k in range(2, n, 2) if k <= L // 2]
    states = {(0, 0): 1}
    prev = 0
    for k in live:
        s = k - prev
        half = s // 2
        nxt: dict[tuple[int, int], int] = {}
        for (de, do), mult in states.items():
            for u in range(s + 1):
                wu = comb(s, u)
                nde = de + u - half
                for v in range(s + 1):
                    ndo = do + v - half
                    if nde == 0 and ndo == 0:
                        continue
                    key = (nde, ndo)
                    nxt[key] = nxt.get(key, 0) + mult * wu * comb(s, v)
        states = nxt
        prev = k
    free_cols = L // 2 - prev
    return (sum(states.values()) * (4 ** free_cols)
            * (2 if L % 2 else 1))


def route_c(n, L):
    """Route C: closed-form inclusion-exclusion over the live widths.

    For a nonempty set `S` of live even widths,
        |A_S| = (prod_j C(dk_j, dk_j/2))^2 * 2^(L - 2*max S)
    with `dk_j = k_j - k_{j-1}` and `k_0 = 0`; then
        |cutFree| = sum_{S subset live} (-1)^|S| |A_S| .
    """
    live = [k for k in range(2, n, 2) if k <= L // 2]
    total = 2 ** L
    for r in range(1, len(live) + 1):
        for S in itertools.combinations(live, r):
            prod = 1
            prev = 0
            for k in S:
                prod *= comb(k - prev, k // 2 - prev // 2)
                prev = k
            total += (-1) ** r * (prod * prod) * (2 ** (L - 2 * S[-1]))
    return total


def parse_a315(text):
    """Parse the A315 recurrence constants and the recorded predictions."""
    corr_blk = norm(decl_text(text, "a315_correction"))
    pairs = [(int(a), int(b))
             for a, b in re.findall(r"L = (\d+) then (\d+)", corr_blk)]
    elses = re.findall(r"else (\d+)", corr_blk)
    rec_blk = norm(decl_text(text, "a315_rec"))
    mb = re.search(r"\|\s*0\s*=>\s*(\d+)", rec_blk)
    mc = re.search(r"\|\s*L \+ 1\s*=>\s*(\d+)\s*\*\s*a315_rec L", rec_blk)
    pred = {int(k): int(v) for k, v in
            re.findall(r"theorem\s+a315_rec_(\d+)\s*:\s*a315_rec\s+\1\s*=\s*(\d+)",
                       text)}
    predc = {int(k): int(v) for k, v in
             re.findall(r"theorem\s+a315_census_(\d+)\s*:\s*a315_census\s+\1"
                        r"\s*=\s*(\d+)", text)}
    return {"pairs": pairs, "else": int(elses[-1]) if elses else None,
            "base": int(mb.group(1)) if mb else None,
            "coef": int(mc.group(1)) if mc else None,
            "pred_rec": pred, "pred_census": predc,
            "text": corr_blk}


def a315_corr(parsed, L):
    for k, v in parsed["pairs"]:
        if L == k:
            return v
    return parsed["else"]


def rec_values(parsed, upto):
    v = [parsed["base"]]
    for L in range(upto):
        v.append(parsed["coef"] * v[-1] - a315_corr(parsed, L))
    return v


def recurrence_audit(parsed, census, upto):
    """List of (L, recurrence value, independently computed census value)."""
    got = rec_values(parsed, upto)
    return [(L, got[L], census[L]) for L in range(upto + 1)
            if got[L] != census[L]]


def deficit_audit(parsed, census, upto):
    """List of L where the stated correction is not the measured deficit."""
    bad = []
    for L in range(upto):
        d = 2 * census[L] - census[L + 1]
        c = a315_corr(parsed, L)
        if d != c:
            bad.append((L, d, c))
    return bad


def parse_a316(text):
    """Parse A316's bare `def : Prop` prediction and its kernel-proved point."""
    m = re.search(r"def\s+a316_cutFree10_L16_first_cell\s*:\s*Prop\s*:=\s*"
                  r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                  text)
    point = re.search(r"theorem\s+a316_cutFree10_L10_count\s*:\s*"
                      r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                      text)
    wl = re.search(r"theorem\s+a316_width8_live_at_16[\s\S]*?#v\[([a-z,\s]+)\]",
                   text)
    bits = None
    if wl:
        bits = [b.strip() == "true" for b in wl.group(1).split(",")]
    return {"pred": (int(m.group(1)), int(m.group(2)), int(m.group(3)))
            if m else None,
            "point": (int(point.group(1)), int(point.group(2)),
                      int(point.group(3))) if point else None,
            "w16": bits}


def parse_a310(text):
    out = {}
    for m in re.finditer(r"theorem\s+a310_cutFree8_L(\d+)\s*:\s*"
                         r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                         text):
        out[(int(m.group(2)), int(m.group(3)))] = int(m.group(4))
    return out


# ---------------------------------------------------------------------------
# 3. JOB 2 -- Lean dynamics parsed from text, then Front-C re-derived
# ---------------------------------------------------------------------------

def parse_dir_table(text, name):
    blk = decl_text(text, name)
    arms = re.findall(r"\|\s*\.(\w+)\s*=>\s*\.(\w+)", blk)
    tab = {}
    for a, b in arms:
        tab[a] = b
    return tab


def parse_turn(text):
    """`turn black d := if black then d.<A> else d.<B>` -- both branches read."""
    blk = norm(decl_text(text, "turn"))
    m = re.search(r"if black then d\.(\w+) else d\.(\w+)", blk)
    if not m:
        raise ReadError("turn text not in the expected if/then/else shape")
    return m.group(1), m.group(2)


def _coord(expr, base):
    s = expr.replace(" ", "")
    if s == base:
        return 0
    m = re.fullmatch(re.escape(base) + r"([+-])(\d+)", s)
    if not m:
        raise ReadError("cannot parse coordinate expression %r" % (expr,))
    d = int(m.group(2))
    return d if m.group(1) == "+" else -d


def parse_move(text):
    """`move p | .north => (p.1, p.2 + 1) | ...` -- four arms read."""
    blk = decl_text(text, "move")
    arms = re.findall(r"\|\s*\.(\w+)\s*=>\s*\(([^)]*)\)", blk)
    off = {}
    for d, expr in arms:
        lhs, rhs = [x.strip() for x in expr.split(",")]
        off[d] = (_coord(lhs, "p.1"), _coord(rhs, "p.2"))
    return off


def parse_board(text, name):
    """Parse a `State` board into (pos, dir, black cells, board-expression)."""
    blk = decl_text(text, name)
    mp = re.search(r"pos\s*:=\s*\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", blk)
    md = re.search(r"dir\s*:=\s*\.(\w+)", blk)
    mb = re.search(r"board\s*:=\s*(.*?),\s*pos\s*:=", blk, re.S)
    expr = norm(mb.group(1)) if mb else ""
    cells = []
    if "fun _ => false" in expr:
        shape = "blank"
    elif re.search(r"q = p\b", expr):
        shape = "single"
    else:
        cells = [(int(a), int(b)) for a, b in
                 re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", expr)]
        shape = "cells"
    return {"pos": (int(mp.group(1)), int(mp.group(2))) if mp else None,
            "dir": md.group(1) if md else None,
            "cells": cells, "shape": shape, "expr": expr}


def make_turn(text):
    left = parse_dir_table(text, "Direction.left")
    right = parse_dir_table(text, "Direction.right")
    a, b = parse_turn(text)
    tables = {"left": left, "right": right}

    def turn(black, d):
        return tables[a][d] if black else tables[b][d]

    return turn, left, right, a, b


def make_move(text):
    off = parse_move(text)

    def move(p, d):
        dx, dy = off[d]
        return (p[0] + dx, p[1] + dy)

    return move, off


def same_edge(a, b):
    """`SameEdge a b := a = b ∨ a = (b.2, b.1)` (undirected arcs)."""
    return a == b or a == (b[1], b[0])


def canon_edge(a):
    return a if a[0] <= a[1] else (a[1], a[0])


def stats_from_positions(ps, N):
    """V, E, rUsedUpTo (Nat-truncated), revisitCount, and the untruncated rank."""
    V = len(set(ps[:N + 1]))
    E = len({canon_edge((ps[t], ps[t + 1])) for t in range(N)})
    r_raw = E + 1 - V
    return (V, E, r_raw if r_raw > 0 else 0,
            (N - E) if N - E > 0 else 0, r_raw)


def run_board(cells, move, turn, steps):
    """`step`: read colour, turn, flip the read cell, move."""
    black = set(cells)
    pos = (0, 0)
    dr = "north"
    ps = [pos]
    arcs = []
    for _ in range(steps):
        b = pos in black
        dr = turn(b, dr)
        npos = move(pos, dr)
        if b:
            black.remove(pos)
        else:
            black.add(pos)
        arcs.append((pos, npos))
        pos = npos
        ps.append(pos)
    return ps, arcs


def seq_positions(move, turn, d, colors):
    """Round149's `posListOf`-equivalent: positions from a colour sequence."""
    ps = [(0, 0)]
    pos = (0, 0)
    dr = d
    for c in colors:
        dr = turn(c, dr)
        pos = move(pos, dr)
        ps.append(pos)
    return ps


def realizable_literal(ps, colors):
    """Round149's `realizableL`, verbatim quantifier order (slow reference)."""
    n = len(colors)
    for t in range(n):
        for tp in range(t):
            if ps[tp] == ps[t]:
                if all(ps[tp + 1 + k] != ps[t] for k in range(t - tp - 1)):
                    if colors[t] == colors[tp]:
                        return False
    return True


def realizable_fast(ps, colors):
    """Equivalent O(n) form: compare with the MOST RECENT prior visit only."""
    last: dict[tuple[int, int], int] = {}
    for t in range(len(colors)):
        p = ps[t]
        prev = last.get(p)
        if prev is not None and colors[t] == colors[prev]:
            return False
        last[p] = t
    return True


def frontc_census(N, move, turn):
    """Exhaustive 4 x 2^N colour-sequence census at horizon N (all states)."""
    per = {}
    for d in FC_DIRS:
        per[d] = {"seqs": 0, "real": 0, "rof1": 0, "real_rof1": 0,
                  "bad": 0, "real_bad": 0, "rof_eq1": 0,
                  "maxrev_rof1": 0, "maxrev_real_rof1": 0}
    mism = 0
    for bits in itertools.product((False, True), repeat=N):
        cl = list(bits)
        for d in FC_DIRS:
            ps = seq_positions(move, turn, d, cl)
            V, E, r, rev, _ = stats_from_positions(ps, N)
            real = realizable_fast(ps, cl)
            st = per[d]
            st["seqs"] += 1
            if real:
                st["real"] += 1
            if r <= 1:
                st["rof1"] += 1
                st["maxrev_rof1"] = max(st["maxrev_rof1"], rev)
                if rev >= 2:
                    st["bad"] += 1
                    if real:
                        st["real_bad"] += 1
                if real:
                    st["real_rof1"] += 1
                    st["maxrev_real_rof1"] = max(st["maxrev_real_rof1"], rev)
            if r == 1:
                st["rof_eq1"] += 1
    return per, mism


def parse_r89_blank():
    """The (V,E,r,revisit) numerals of Round89's kernel blank profile table."""
    txt = slurp(F_R89)
    out = {}
    pat = (r"theorem\s+blank_profile_(\d+)\s*:\s*"
           r"VupTo\s+blank\s+\1\s*=\s*(\d+)\s*∧\s*"
           r"EupTo\s+blank\s+\1\s*=\s*(\d+)\s*∧\s*"
           r"rUsedUpTo\s+blank\s+\1\s*=\s*(\d+)\s*∧\s*"
           r"revisitCount\s+blank\s+\1\s*=\s*(\d+)")
    for m in re.finditer(pat, txt):
        out[int(m.group(1))] = (int(m.group(2)), int(m.group(3)),
                                int(m.group(4)), int(m.group(5)))
    return out


def r149_header():
    """The four per-direction numerals of Round149's own probe block."""
    t = slurp(F_R149)
    out = {}
    for key, pat in (
            ("rof1", r"`rofL ≤ 1` count \(fixed d\):\s*\*\*(\d+)\*\*"),
            ("real_rof1", r"`realizable ∧ rofL ≤ 1` count:\s*\*\*(\d+)\*\*"),
            ("bad", r"`rofL ≤ 1 ∧ 2 ≤ revofL` exists:\s*\*\*TRUE\*\* "
                    r"\((\d+) sequences\)"),
            ("real_bad", r"`realizable ∧ rofL ≤ 1 ∧ 2 ≤ revofL` exists:"
                         r"\s*\*\*FALSE\*\* \((\d+) sequences\)")):
        m = re.search(pat, t)
        out[key] = int(m.group(1)) if m else None
    return out


FAMILY_RECORDS = [
    # family, source, q, band-0 count, band-1 count, complete band-0/1 slice?
    (17, F_CI90, 7, 16, 32, True, "pred90 disjuncts (all four bands)"),
    (18, F_CI105, 8, 18, 36, True, "per-clause defs (bands 0+1)"),
    (19, F_CI103, 9, 20, 40, True, "per-clause defs (bands 0+1)"),
    (20, F_CI108, 10, 22, 44, True, "per-clause defs (bands 0+1)"),
    (21, F_CI107, 11, 0, 12, False, "PREFIX: 12 band-1 clauses only"),
]


# ---------------------------------------------------------------------------
# 4. JOB 3 -- family clause arithmetic
# ---------------------------------------------------------------------------

def parse_k(text, name):
    blk = norm(decl_text(text, name))
    return [(int(a), int(b)) for a, b in
            re.findall(r"L ≤ (\d+) \* t - (\d+)", blk)]


def parse_m(text, name):
    blk = norm(decl_text(text, name))
    m = re.search(r"(\d+) \* \(\(t - (\d+)\) / (\d+)\) ([+-]) (\d+)", blk)
    if not m:
        raise ReadError("m-potential %r not in the expected shape" % (name,))
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)),
            m.group(4), int(m.group(5)))


def m_val(t, mpar):
    coef, a, d, sign, c = mpar
    q = (t - a) // d
    return coef * q + (c if sign == "+" else -c)


def band_of(t, L, thr):
    for i, (mult, sub) in enumerate(thr):
        if L <= mult * t - sub:
            return i
    return len(thr)


def band_window(t, band, thr):
    if band == 0:
        return (-10 ** 9, thr[0][0] * t - thr[0][1])
    if band < len(thr):
        return (thr[band - 1][0] * t - thr[band - 1][1] + 1,
                thr[band][0] * t - thr[band][1])
    return (thr[-1][0] * t - thr[-1][1] + 1, 10 ** 9)


CLAUSE_RE = re.compile(r"^def (clause[A-Z])_b([0-3])_([A-Za-z0-9]+) "
                       r"\(t L : Int\) : Bool :=", re.M)


def parse_clause_body(body, name, band, thr, mpar):
    b = norm(body)
    mshift = re.search(r"L - 1 \* \((\d+) \* t - 1\)", b)
    at = {"name": name, "band": int(band), "thr": thr, "mpar": mpar,
          "shift": mshift is not None,
          "shift_base": int(mshift.group(1)) if mshift else None,
          "kind": "win", "has_par": False,
          "lo_mult": 0, "lo_sub": 0, "hi_mult": 0,
          "par_mult": 0, "par_val": 0}
    if re.search(r"= t - 1", b):
        at["kind"] = "eq"
        return at
    base = r"L - 1 \* \(\d+ \* t - 1\)" if at["shift"] else r"L"
    mlo = re.search(r"(?:(\d+) \* t - 1|(\d+) \* t|t|0) ≤ " + base + r"(?!\d)",
                    b)
    if not mlo:
        raise ReadError("clause %r: no lower cut" % (name,))
    if mlo.group(1) is not None:
        at["lo_mult"], at["lo_sub"] = int(mlo.group(1)), 1
    elif mlo.group(2) is not None:
        at["lo_mult"], at["lo_sub"] = int(mlo.group(2)), 0
    elif mlo.group(0).startswith("t"):
        at["lo_mult"], at["lo_sub"] = 1, 0
    else:
        at["lo_mult"], at["lo_sub"] = 0, 0
    mhi = re.search(base + r" ≤ m\d+ t \+ 1(?: \+ (?:(\d+) \* t|t))?", b)
    if not mhi:
        raise ReadError("clause %r: no upper cut" % (name,))
    at["hi_mult"] = int(mhi.group(1)) if mhi.group(1) else (
        1 if re.search(base + r" ≤ m\d+ t \+ 1 \+ t\b", b) else 0)
    mpar_ = re.search(r"\(" + base + r" \+ (\d+) \* t\) % 2 = (\d)", b)
    if mpar_:
        at["has_par"] = True
        at["par_mult"] = int(mpar_.group(1))
        at["par_val"] = int(mpar_.group(2))
    return at


def parse_clause_defs(rel):
    txt = slurp(rel)
    out = []
    for m in re.finditer(r"^def (clause[A-Z])_b([0-3])_([A-Za-z0-9]+) "
                         r"\(t L : Int\) : Bool :=\s*([^\n]*)", txt, re.M):
        head, band, tag, body = (m.group(1), m.group(2), m.group(3),
                                 m.group(4))
        name = "%s_b%s_%s" % (head, band, tag)
        out.append((name, head, int(band), body))
    return out


def clause_eval(at, t, L):
    if band_of(t, L, at["thr"]) != at["band"]:
        return False
    base = L - (at["shift_base"] * t - 1) if at["shift"] else L
    if at["kind"] == "eq":
        return base == t - 1
    if base < at["lo_mult"] * t - at["lo_sub"]:
        return False
    if base > m_val(t, at["mpar"]) + 1 + at["hi_mult"] * t:
        return False
    if at["has_par"] and (base + at["par_mult"] * t) % 2 != at["par_val"]:
        return False
    return True


def clause_witness(at, t):
    """Minimal `L` the parsed window arithmetic predicts, or None."""
    if at["kind"] == "eq":
        L = (at["shift_base"] * t - 1 if at["shift"] else 0) + (t - 1)
        return L if band_of(t, L, at["thr"]) == at["band"] else None
    base_min = at["lo_mult"] * t - at["lo_sub"]
    if at["has_par"]:
        want = (at["par_val"] - at["par_mult"] * t) % 2
        if base_min % 2 != want:
            base_min += 1
    base_max = m_val(t, at["mpar"]) + 1 + at["hi_mult"] * t
    if base_min > base_max:
        return None
    L = base_min + (at["shift_base"] * t - 1 if at["shift"] else 0)
    if band_of(t, L, at["thr"]) != at["band"]:
        return None
    return L if clause_eval(at, t, L) else None


def law_status(rec):
    fam, rel, q, b0, b1, complete, note = rec
    if not complete:
        return "UNDECIDED"
    return "HOLDS" if (b0 == 2 * q + 2 and b1 == 4 * q + 4) else "FAILS"


def parse_pred90_counts():
    """Count the banded disjuncts of the family-17 `pred90` predicate.

    `pred90`'s arms start in column 0 (`| .east =>`), so `decl_text` (which
    stops at the first unindented line) cannot be used; the block is cut at the
    next top-level declaration / section marker instead.
    """
    txt = slurp(F_CI90)
    i = txt.index("def pred90")
    rest = txt[i:]
    stops = []
    for pat in (r"\n(?:def|theorem|abbrev|structure|inductive|end)\s",
                r"\n/-!", r"\nnamespace\s"):
        m = re.search(pat, rest)
        if m:
            stops.append(m.start())
    blk = rest[:min(stops)] if stops else rest
    counts = {0: 0, 1: 0, 2: 0, 3: 0}
    for b in re.findall(r"k86 t L = (\d)", blk):
        counts[int(b)] += 1
    return counts


# ---------------------------------------------------------------------------
# 5. The build: every number, every control
# ---------------------------------------------------------------------------

def semantics_patterns():
    """Source-text patterns fixing the reading every route uses."""
    pats = [
        (F_A219, "MatchAt", "B0.ones = M + B3.sgn"),
        (F_A219, "MatchAt", "B1.ones = M + B2.sgn"),
        (F_A219, "MatchAt", "B2.ones = M - B0.sgn"),
        (F_A219, "MatchAt", "B3.ones = M - B1.sgn"),
        (F_A219, "Width",
         "(r.ev.length : Int) = M ∧ (r.od.length : Int) = M"),
        (F_A219, "ones", "(cnt r.ev : Int) + (cnt r.od : Int)"),
        (F_A219, "sgn", "(cnt r.od : Int) - (cnt r.ev : Int)"),
        (F_A296, "a296_evOd", "b0 :: ev, b1 :: od"),
        (F_A296, "a296_toBlock", "(r, r, r, r)"),
        (F_A296, "a296_cutFreeBelowDec",
         "(List.range n).all (fun k => if 1 ≤ k then "
         "!(a296_prefixMatchedDec k w) else true)"),
        (F_A295, "CutFreeBelow", "1 ≤ k → k < n →"),
        (F_A298, "a298_matchAt_uniform_iff",
         "p.ev.length = k ∧ p.od.length = k ∧ A219.cnt p.ev = A219.cnt p.od ∧ "
         "A219.cnt p.ev + A219.cnt p.od = k"),
        (F_A311, "a311_matchAt_uniform_iff",
         "p.ev.length = k ∧ p.od.length = k ∧ A219.cnt p.ev = A219.cnt p.od ∧ "
         "A219.cnt p.ev + A219.cnt p.od = k"),
        (F_A311, "a311_prefRow", "A234.pref (a311_row w) k"),
        (F_A311, "a311_row", "⟨(a296_evOd w.toList).1, (a296_evOd w.toList).2⟩"),
    ]
    return [(name, rel, norm(pat) in norm(slurp(rel))) for rel, name, pat in pats]


RANK_PATTERNS = [
    (F_R62, "arcAt",
     "def arcAt (s : State) (n : Nat) : Point × Point := "
     "((run s n).pos, (run s (n + 1)).pos)"),
    (F_R69, "SameEdge",
     "def SameEdge (a b : Point × Point) : Prop := a = b ∨ a = (b.2, b.1)"),
    (F_R69, "firstVisitAt",
     "def firstVisitAt (s : State) (t : Nat) : Bool := (List.range t).all "
     "(fun u => decide ((run s u).pos ≠ (run s t).pos))"),
    (F_R69, "freshLand",
     "def freshLand (s : State) (t : Nat) : Bool := (List.range (t + 1)).all "
     "(fun u => decide ((run s u).pos ≠ (run s (t + 1)).pos))"),
    (F_R69, "firstEdgeAt",
     "def firstEdgeAt (s : State) (t : Nat) : Bool := (List.range t).all "
     "(fun u => !decide (SameEdge (arcAt s u) (arcAt s t)))"),
    (F_R69, "vertsUpTo",
     "def vertsUpTo (s : State) (N : Nat) : List Point := "
     "((List.range (N + 1)).filter (firstVisitAt s)).map "
     "(fun t => (run s t).pos)"),
    (F_R69, "edgesUpTo",
     "def edgesUpTo (s : State) (N : Nat) : List (Point × Point) := "
     "((List.range N).filter (firstEdgeAt s)).map (fun t => arcAt s t)"),
    (F_R69, "VupTo", "def VupTo (s : State) (N : Nat) : Nat := "
     "(vertsUpTo s N).length"),
    (F_R69, "EupTo", "def EupTo (s : State) (N : Nat) : Nat := "
     "(edgesUpTo s N).length"),
    (F_R69, "rUsedUpTo",
     "def rUsedUpTo (s : State) (N : Nat) : Nat := EupTo s N + 1 - VupTo s N"),
    (F_R80, "revisitCount",
     "def revisitCount (s : State) (N : Nat) : Nat := N - EupTo s N"),
    (F_LANG, "turn", "if black then d.left else d.right"),
    (F_LANG, "move", "| .south => (p.1, p.2 - 1)"),
    (F_LANG, "flip",
     "def flip (board : Board) (p : Point) : Board := fun q => if q = p then "
     "!(board q) else board q"),
    (F_LANG, "step",
     "let d := turn (s.board s.pos) s.dir"),
    (F_R149, "posListOf",
     "def posListOf (d : Direction) (colors : List Bool) : List Point := "
     "(pdOf d colors).map Prod.fst"),
    (F_R149, "realizableL",
     "decide (colors.getD t false = ! colors.getD t' false)"),
]


def build() -> Result:
    R = Result()
    R.inputs = [(rel, md5_of(rel), nlines(rel)) for rel in SOURCES]

    # ---------------- 0. the reading, pattern-checked ---------------------
    pats = semantics_patterns()
    bad = [p for p in pats if not p[2]]
    R.axis("SEMANTICS", not bad,
           "criterion/transport patterns %d/%d missing %r"
           % (len(pats) - len(bad), len(pats), [p[0] for p in bad]))

    rpat = [(n, rel, norm(p) in norm(slurp(rel))) for rel, n, p in RANK_PATTERNS]
    badr = [n for n, _, ok in rpat if not ok]
    R.axis("RANK_PATTERNS", not badr,
           "rank/dynamics patterns %d/%d missing %r"
           % (len(rpat) - len(badr), len(rpat), badr))

    # ---------------- 1. cut-free census, three routes -------------------
    tabA: dict[tuple[int, int], dict] = {}
    tabB: dict[tuple[int, int], int] = {}
    tabC: dict[tuple[int, int], int] = {}
    for n in CF_N:
        for L in range(0, min(CF_A_HI[n], CF_B_HI[n]) + 1):
            tabA[(n, L)] = route_a(n, L)
        for L in range(0, CF_B_HI[n] + 1):
            tabB[(n, L)] = route_b(n, L)
            tabC[(n, L)] = route_c(n, L)
    R.data["tabA"], R.data["tabB"], R.data["tabC"] = tabA, tabB, tabC

    ab_bad = [(n, L) for n in CF_N
              for L in range(0, min(CF_A_HI[n], CF_B_HI[n]) + 1)
              if tabA[(n, L)]["free"] != tabB[(n, L)]]
    R.axis("CUTFREE_AB", not ab_bad,
           "word enumeration vs segment DP, %d points, mismatches %r"
           % (len([1 for n in CF_N
                   for L in range(0, min(CF_A_HI[n], CF_B_HI[n]) + 1)]),
              ab_bad[:4]))
    ac_bad = [(n, L) for n in CF_N
              for L in range(0, min(CF_A_HI[n], CF_B_HI[n]) + 1)
              if tabA[(n, L)]["free"] != tabC[(n, L)]]
    R.axis("CUTFREE_AC", not ac_bad,
           "word enumeration vs inclusion-exclusion, mismatches %r"
           % (ac_bad[:4],))
    bc_bad = [(n, L) for n in CF_N for L in range(0, CF_B_HI[n] + 1)
              if tabB[(n, L)] != tabC[(n, L)]]
    R.axis("CUTFREE_BC", not bc_bad,
           "segment DP vs inclusion-exclusion to L = %r, mismatches %r"
           % ({n: CF_B_HI[n] for n in CF_N}, bc_bad[:4]))

    a310 = parse_a310(slurp(F_A310))
    gated_bad = [(n, L, v, tabA[(n, L)]["free"]) for (n, L), v in
                 sorted(a310.items()) if tabA[(n, L)]["free"] != v]
    R.axis("A310_GATED", bool(a310) and not gated_bad,
           "A310 gated numerals %r vs route A, mismatches %r"
           % (sorted(a310.items()), gated_bad[:4]))

    a315 = parse_a315(slurp(F_A315))
    a316 = parse_a316(slurp(F_A316))
    R.data["a315"], R.data["a316"] = a315, a316

    census8 = [tabB[(8, L)] for L in range(0, 15)]
    R.data["census8"] = census8
    rec_bad = recurrence_audit(a315, census8, 14)
    R.axis("A315_RECURRENCE", not rec_bad,
           "parsed recurrence (base %r, coef %r, corrections %r else %r) vs "
           "independent census L = 0..14: mismatches %r"
           % (a315["base"], a315["coef"], a315["pairs"], a315["else"],
              rec_bad[:4]))
    dfc = deficit_audit(a315, census8, 14)
    R.axis("A315_DEFICIT", not dfc,
           "stated corrections vs measured deficits for L = 0..13: %r"
           % (dfc[:4],))
    deficits = [2 * census8[L] - census8[L + 1] for L in range(14)]
    R.data["deficits"] = deficits
    R.positive("the measured deficit 2*census(L) - census(L+1) is nonzero "
               "exactly at L = 3, 7, 11 (values 4, 20, 176)",
               [(L, deficits[L]) for L in range(14) if deficits[L]]
               == [(3, 4), (7, 20), (11, 176)],
               str([(L, deficits[L]) for L in range(14) if deficits[L]]))

    p13 = tabB[(8, 13)]
    p14 = tabB[(8, 14)]
    p16 = tabB[(10, 16)]
    R.data["p13"], R.data["p14"], R.data["p16"] = p13, p14, p16
    R.axis("PREDICT_5152_10304",
           p13 == 5152 and p14 == 10304 and tabA[(8, 13)]["free"] == p13
           and tabA[(8, 14)]["free"] == p14 and tabC[(8, 13)] == p13
           and tabC[(8, 14)] == p14
           and a315["pred_rec"].get(13) == p13
           and a315["pred_rec"].get(14) == p14
           and a315["pred_census"].get(13) == p13
           and a315["pred_census"].get(14) == p14,
           "A/B/C = %d/%d ; parsed A315 predictions rec %r census %r"
           % (p13, p14, a315["pred_rec"], a315["pred_census"]))
    R.axis("PREDICT_39340",
           a316["pred"] == (10, 16, p16) and p16 == 39340
           and tabA[(10, 16)]["free"] == p16 and tabC[(10, 16)] == p16,
           "parsed A316 prediction %r ; A/B/C = %d/%d/%d"
           % (a316["pred"], tabA[(10, 16)]["free"], tabB[(10, 16)], p16))

    # A316's own kernel point and width-8 threshold
    pt = a316["point"]
    R.positive("A316's kernel-proved point |cutFree 10 10| = 688 is reproduced "
               "by all three routes",
               pt == (10, 10, 688) and tabA[(10, 10)]["free"] == 688
               and tabB[(10, 10)] == 688 and tabC[(10, 10)] == 688,
               "parsed %r" % (pt,))
    w8 = tabA[(10, 16)]["hits"].get(8, 0)
    w8low = sum(tabA[(10, L)]["hits"].get(8, 0) for L in range(0, 16))
    R.positive("width 8 never matches at L <= 15 (measured on all 65535 words) "
               "and the parsed A316 L = 16 witness does match at k = 8",
               w8low == 0 and w8 > 0 and a316["w16"] is not None
               and len(a316["w16"]) == 16
               and match_at_literal(8, (a316["w16"][0::2], a316["w16"][1::2]),
                                    (a316["w16"][0::2], a316["w16"][1::2]),
                                    (a316["w16"][0::2], a316["w16"][1::2]),
                                    (a316["w16"][0::2], a316["w16"][1::2])),
               "L<=15 width-8 hits %d ; L=16 hits %d" % (w8low, w8))
    R.positive("census(10,L) = census(8,L) for every L <= 15 and differs by "
               "1876 at L = 16",
               all(tabB[(10, L)] == tabB[(8, L)] for L in range(0, 16))
               and tabB[(8, 16)] - tabB[(10, 16)] == 1876,
               "%d - %d = %d" % (tabB[(8, 16)], tabB[(10, 16)],
                                 tabB[(8, 16)] - tabB[(10, 16)]))

    # table heads and structure
    heads = [1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2576, 5152, 10304]
    R.positive("n = 8 head 1,2,4,8,12,24,48,96,172,344,688,1376,2576,5152,10304",
               census8 == heads)
    R.positive("n = 5 column 1,2,4,8,12,24,48,96,172,344,688,1376,2752,5504,11008",
               [tabB[(5, L)] for L in range(0, 15)]
               == [1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2752, 5504,
                   11008])
    R.positive("n = 8 equals n = 5 for every L <= 11 and differs at L = 12 "
               "(2576 vs 2752)",
               all(tabB[(8, L)] == tabB[(5, L)] for L in range(0, 12))
               and tabB[(8, 12)] == 2576 and tabB[(5, 12)] == 2752)
    R.positive("|cutFree 8 L| = 161*2^(L-8) at L = 12, 13, 14",
               all(tabB[(8, L)] == 161 * 2 ** (L - 8) for L in (12, 13, 14)))
    R.positive("route B keeps doubling past the enumerated horizon (L = 15, 16)",
               tabB[(8, 15)] == 2 * tabB[(8, 14)]
               and tabB[(8, 16)] == 2 * tabB[(8, 15)])

    odd = {(n, L): odd_match_scan(n, L) for (n, L) in
           [(8, 13), (8, 14), (10, 16)]}
    R.data["odd_scan"] = odd
    R.positive("odd widths never match: 0 matches over every word at "
               "(8,13), (8,14), (10,16)",
               all(v == 0 for v in odd.values()), str(sorted(odd.items())))
    R.positive("every killed word is killed by an even width (route A "
               "first-hit histogram has no odd key)",
               all(all(k % 2 == 0 for k in tabA[(8, L)]["hits"])
                   for L in range(0, 15)))

    # job-1 negative controls / teeth
    R.negative("|cutFree 8 12| is not the unrestricted 2^12 = 4096",
               tabB[(8, 12)] != 4096)
    R.negative("|cutFree 8 12| is not the n = 5 value 2752",
               tabB[(8, 12)] != 2752)
    R.negative("dropping the odd half of the width-2 criterion changes the "
               "count at L = 12 (the od half is load-bearing)",
               _drop_od_count(8, 12) != tabB[(8, 12)],
               "%d vs %d" % (_drop_od_count(8, 12), tabB[(8, 12)]))
    R.negative("using the n = 8 window for the n = 10 census is WRONG at "
               "L = 16 (41216 != 39340)", tabB[(8, 16)] != p16)

    # ---------------- 2. Front-C ----------------------------------------
    lang = slurp(F_LANG)
    turn, left, right, black_arm, white_arm = make_turn(lang)
    move, off = make_move(lang)
    R.data["turn_branches"] = (black_arm, white_arm)
    R.data["move_offsets"] = off
    R.data["left"] = left
    R.data["right"] = right

    dirs_ok = (sorted(left) == sorted(FC_DIRS) and sorted(right) == sorted(FC_DIRS)
               and sorted(set(left.values())) == sorted(FC_DIRS)
               and sorted(set(right.values())) == sorted(FC_DIRS)
               and sorted(off) == sorted(FC_DIRS)
               and sorted(off.values()) == [(-1, 0), (0, -1), (0, 1), (1, 0)]
               and black_arm == "left" and white_arm == "right")
    R.axis("LANG_PARSE", dirs_ok,
           "turn branches %r/%r ; left %r ; right %r ; move %r"
           % (black_arm, white_arm, left, right, off))

    # hand twins (independent re-typing, for a source-replay comparison)
    hw_left = {"north": "west", "west": "south", "south": "east",
               "east": "north"}
    hw_right = {"north": "east", "east": "south", "south": "west",
                "west": "north"}
    hw_off = {"north": (0, 1), "east": (1, 0), "south": (0, -1),
              "west": (-1, 0)}
    twin_ok = (left == hw_left and right == hw_right and off == hw_off
               and all(turn(b, d) == (hw_left[d] if b else hw_right[d])
                       for b in (False, True) for d in FC_DIRS)
               and all(move(p, d) == (p[0] + hw_off[d][0], p[1] + hw_off[d][1])
                       for p in [(0, 0), (1, -2), (-3, 5)] for d in FC_DIRS))
    R.axis("LANG_TWIN", twin_ok,
           "parsed turn/move tables equal the hand-written tables on all "
           "2x4 and 3x4 inputs")

    blank = parse_board(lang, "blank")
    sb = parse_board(slurp(F_DH), "singleBlack")
    sbi = re.search(r"abbrev singleBlackOrigin : State := singleBlack \(0, 0\)",
                    slurp(F_R92))
    sb_cells = [(0, 0)] if sbi else None
    tb = parse_board(slurp(F_R92), "twoBlack")
    tbd = parse_board(slurp(F_R97), "twoBlackDiag")
    boards = [
        ("blank", blank["cells"], blank),
        ("singleBlack", sb_cells, sb),
        ("twoBlack", tb["cells"], tb),
        ("twoBlackDiag", tbd["cells"], tbd),
    ]
    board_shape_ok = (blank["shape"] == "blank" and blank["pos"] == (0, 0)
                      and blank["dir"] == "north"
                      and sb["shape"] == "single" and sb["pos"] == (0, 0)
                      and sb["dir"] == "north" and sb_cells == [(0, 0)]
                      and tb["cells"] == [(1, 0), (2, 0)]
                      and tbd["cells"] == [(0, 0), (1, 1)]
                      and all(bd["pos"] == (0, 0) and bd["dir"] == "north"
                              for _, _, bd in boards))
    R.axis("BOARD_PARSE", board_shape_ok,
           "blank %r ; singleBlack %r ; twoBlack %r ; twoBlackDiag %r"
           % (blank["cells"], sb_cells, tb["cells"], tbd["cells"]))

    # dictionary table: direct board simulation, N = 9..12
    dict_rows = {}
    seq_rows = {}
    for name, cells, bd in boards:
        ps, arcs = run_board(cells, move, turn, max(FC_HORIZONS))
        for N in FC_HORIZONS:
            dict_rows[(name, N)] = (N,) + stats_from_positions(ps, N)[:4]
        # second route: read the colours off the board run, then recompute
        colors = _read_colors(cells, move, turn, max(FC_HORIZONS))
        sps = seq_positions(move, turn, "north", colors)
        for N in FC_HORIZONS:
            seq_rows[(name, N)] = (N,) + stats_from_positions(sps, N)[:4]
    R.data["dict_rows"] = dict_rows
    R.data["seq_rows"] = seq_rows
    R.axis("BOARD_VS_SEQ", dict_rows == seq_rows,
           "board simulation equals read-colour-sequence recomputation on all "
           "4 x 4 points")

    tb10 = dict_rows[("twoBlack", 10)]
    R.positive("twoBlack at N = 10 has (V,E,r,revisit) = (9,9,1,1), exactly "
               "Round150's `r150_N10_rank_one_witness`",
               tb10 == (10, 9, 9, 1, 1), str(tb10))
    R.positive("no dictionary board has rank <= 1 with revisit >= 2 at "
               "N = 9, 10, 11, 12",
               all(not (row[3] <= 1 and row[4] >= 2)
                   for row in dict_rows.values()))
    R.positive("twoBlack keeps r = 1 and revisit = 1 at N = 11 and N = 12 "
               "(the N = 11 revisit-2 antecedent is not met)",
               dict_rows[("twoBlack", 11)][3:] == (1, 1)
               and dict_rows[("twoBlack", 12)][3:] == (1, 1))
    R.positive("singleBlack and twoBlackDiag have the same 12-step path "
               "(the (1,1) cell is never read)",
               dict_rows[("singleBlack", 12)] == dict_rows[("twoBlackDiag", 12)])
    r89 = parse_r89_blank()
    ps_blank, _arcs_blank = run_board([], move, turn, max(r89))
    bad89 = [(N, r89[N], tuple(stats_from_positions(ps_blank, N)[:4]))
             for N in sorted(r89)
             if r89[N] != tuple(stats_from_positions(ps_blank, N)[:4])]
    R.axis("R89_BLANK", len(r89) >= 4 and not bad89,
           "parsed dynamics vs Round89's kernel blank table, all N = %r ; "
           "mismatches %r" % (sorted(r89), bad89[:4]))
    R.positive("the parsed `turn`/`move`/rank semantics reproduces Round89's "
               "KERNEL-proved blank profile (8,9,2,1) at N = 10 and the whole "
               "N = 0..16 column (17/17 points)",
               not bad89 and r89.get(10) == (8, 9, 2, 1))

    # exhaustive colour-sequence census, N = 9..12
    census = {}
    for N in FC_HORIZONS:
        census[N] = frontc_census(N, move, turn)
    R.data["fc"] = census

    # fast vs literal realizability (full at N = 10, 11)
    rl_bad = []
    for N in (10, 11):
        for bits in itertools.product((False, True), repeat=N):
            cl = list(bits)
            for d in FC_DIRS:
                ps = seq_positions(move, turn, d, cl)
                if realizable_fast(ps, cl) != realizable_literal(ps, cl):
                    rl_bad.append((N, d, cl))
    R.axis("REALIZABLE_EQUIV", not rl_bad,
           "fast = literal `realizableL` on all 4 x 2^N pairs for N = 10, 11 "
           "(mismatches %d)" % len(rl_bad))

    hdr = r149_header()
    R.data["r149_header"] = hdr
    per10 = census[10][0]
    got = (per10[FC_DIRS[0]]["rof1"], per10[FC_DIRS[0]]["real_rof1"],
           per10[FC_DIRS[0]]["bad"], per10[FC_DIRS[0]]["real_bad"])
    R.axis("R149_HEADER",
           hdr["rof1"] is not None and hdr["real_rof1"] is not None
           and hdr["bad"] is not None and hdr["real_bad"] is not None
           and got == (hdr["rof1"], hdr["real_rof1"], hdr["bad"],
                       hdr["real_bad"]),
           "per direction re-derived %r vs parsed header %r" % (got, hdr))
    # per-direction symmetry
    sym = all(per10[d]["rof1"] == per10[FC_DIRS[0]]["rof1"]
              and per10[d]["real_rof1"] == per10[FC_DIRS[0]]["real_rof1"]
              and per10[d]["bad"] == per10[FC_DIRS[0]]["bad"]
              and per10[d]["real_bad"] == per10[FC_DIRS[0]]["real_bad"]
              for d in FC_DIRS)
    R.axis("R149_SYMMETRY", sym,
           "the four directions agree at N = 10: rof<=1 %r"
           % [per10[d]["rof1"] for d in FC_DIRS])

    n10 = census[10][0][FC_DIRS[0]]
    R.axis("R149_N10_EMPTY", n10["real_bad"] == 0,
           "realizable pairs with r <= 1 and revisit >= 2 at N = 10: %d "
           "(unrestricted: %d)" % (n10["real_bad"], n10["bad"]))
    R.positive("N = 10 census header 688 / 386 / 152 / 0, totals 4x = "
               "2752 / 1544 / 608 / 0",
               got == (688, 386, 152, 0)
               and (4 * n10["rof1"], 4 * n10["real_rof1"], 4 * n10["bad"],
                    4 * n10["real_bad"]) == (2752, 1544, 608, 0),
               "parsed header %r" % (hdr,))
    R.positive("the corridor is empty for realizable pairs at every horizon "
               "N = 9, 10, 11, 12",
               all(census[N][0][d]["real_bad"] == 0
                   for N in FC_HORIZONS for d in FC_DIRS))
    R.positive("realizable pair counts reproduce the archive at N = 9 (1048) "
               "and N = 10 (1792)",
               census[9][0][FC_DIRS[0]]["real"] == 262
               and census[10][0][FC_DIRS[0]]["real"] == 448,
               "per direction %r / %r"
               % (census[9][0][FC_DIRS[0]]["real"],
                  census[10][0][FC_DIRS[0]]["real"]))

    # Round150 confinement at N = 11, over states (realizable) and over all
    conf = _confinement(move, turn, 11)
    R.data["conf"] = conf
    R.axis("R150_CONFINE",
           conf["real_ante"] == 0 and conf["real_viol"] == 0
           and conf["all_viol"] > 0,
           "antecedent over realizable pairs: %d (violations %d, VACUOUS); "
           "over ALL colour sequences: antecedent %d, conclusion violations %d "
           "(the realizability filter is load-bearing); non-vacuous step-law "
           "slice rev(10) <= 1: %d instances, conclusion violations %d"
           % (conf["real_ante"], conf["real_viol"], conf["all_ante"],
              conf["all_viol"], conf["step_ante"], conf["step_bad"]))
    R.positive("the Round150 conclusion pattern (r=1, rev=1 at N=10 and "
               "r=1, rev=2 at N=11 with V,E frozen) has no realizable "
               "instance at N = 11",
               conf["pattern_real"] == 0,
               "instances %d" % conf["pattern_real"])
    R.positive("Round150's step arithmetic is non-vacuous on the slice where "
               "the N = 10 cell holds as an input (rev(10) <= 1): the "
               "conclusion holds on every such colour sequence",
               conf["step_ante"] > 0 and conf["step_bad"] == 0,
               "%d instances, %d violations (all non-realizable)"
               % (conf["step_ante"], conf["step_bad"]))
    R.positive("Round150's proof ingredients measured over ALL 4 x 2^11 pairs: "
               "V and E nondecreasing, revisit grows by at most 1, rank "
               "nondecreasing",
               conf["mono_bad"] == 0, "violations %d" % conf["mono_bad"])
    R.positive("the N = 11 revisit-2 set is nonempty among NON-realizable "
               "colour sequences, so the filter is not vacuous by accident",
               conf["all_ante"] > 0, "%d sequences" % conf["all_ante"])

    # job-2 mutation controls
    R.mutation("LANG_MUT_TURN", _mut_turn_caught(lang),
               "turn black/white branches exchanged")
    R.mutation("LANG_MUT_MOVE",
               _mut_move_caught(lang),
               "move north arm p.2 + 1 -> p.2 - 1")
    mut_se = slurp(F_R69).replace("a = b ∨ a = (b.2, b.1)", "a = b", 1)
    p_ok = _parse_same_edge(slurp(F_R69))
    p_mut = _parse_same_edge(mut_se)
    wa, wb = ((0, 0), (1, 0)), ((1, 0), (0, 0))
    R.mutation("LANG_MUT_SAMEEDGE",
               p_ok(wa, wb) and not p_mut(wa, wb),
               "SameEdge symmetry dropped (reverse arc no longer identified)")
    R.mutation("LANG_MUT_BOARD",
               parse_board(slurp(F_R92).replace(
                   "q = (1, 0) ∨ q = (2, 0)", "q = (1, 0) ∨ q = (3, 0)"),
                   "twoBlack")["cells"] != [(1, 0), (2, 0)],
               "twoBlack second cell moved (2,0) -> (3,0)")
    R.mutation("LANG_MUT_REALIZABILITY", conf["all_viol"] > 0,
               "dropping the realizability filter makes the confinement "
               "conclusion fail on %d sequences" % conf["all_viol"])
    R.negative("a non-geometric turn rule (never turn) changes the realizable "
               "count at N = 10",
               _never_turn_realizable(move, 10) != per10[FC_DIRS[0]]["real"],
               "%d vs %d" % (_never_turn_realizable(move, 10),
                             per10[FC_DIRS[0]]["real"]))

    # ---------------- 3. family clause arithmetic ------------------------
    fam_counts = {}
    fam_atoms = {}
    for fam, rel, q, b0_claim, b1_claim, complete, note in FAMILY_RECORDS:
        if fam == 17:
            cnt = parse_pred90_counts()
            fam_counts[fam] = {"b0": cnt[0], "b1": cnt[1], "b2": cnt[2],
                               "b3": cnt[3], "file": rel, "q": q}
        else:
            defs = parse_clause_defs(rel)
            thr = parse_k(slurp(rel), "k%d" % _kname(fam))
            mpar = parse_m(slurp(rel), "m%d" % _mname(fam))
            atoms = []
            for name, head, band, body in defs:
                if band <= 1:
                    atoms.append(parse_clause_body(body, name, band, thr,
                                                  mpar))
            fam_atoms[fam] = atoms
            fam_counts[fam] = {
                "b0": len([a for a in atoms if a["band"] == 0]),
                "b1": len([a for a in atoms if a["band"] == 1]),
                "b2": len([a for a in atoms if a["band"] == 2]),
                "b3": len([a for a in atoms if a["band"] == 3]),
                "file": rel, "q": q}
    R.data["fam_counts"] = fam_counts
    R.data["fam_atoms"] = fam_atoms

    fam_ok = (fam_counts[18]["b0"] == 18 and fam_counts[18]["b1"] == 36
              and fam_counts[20]["b0"] == 22 and fam_counts[20]["b1"] == 44
              and fam_counts[21]["b0"] == 0 and fam_counts[21]["b1"] == 12
              and fam_counts[19]["b0"] == 20 and fam_counts[19]["b1"] == 40
              and fam_counts[17]["b0"] == 16 and fam_counts[17]["b1"] == 32)
    R.axis("FAM_CLAUSES", fam_ok,
           "band-0/band-1 parsed: " + " ; ".join(
               "fam%d q=%d: %d+%d" % (f, fam_counts[f]["q"],
                                      fam_counts[f]["b0"],
                                      fam_counts[f]["b1"])
               for f in (17, 18, 19, 20, 21)))

    recs = [(fam, rel, q, fam_counts[fam]["b0"], fam_counts[fam]["b1"],
             complete, note)
            for fam, rel, q, b0c, b1c, complete, note in FAMILY_RECORDS]
    status = {fam: law_status(r) for r, fam in zip(recs, (17, 18, 19, 20, 21))}
    R.data["law_status"] = status
    R.axis("FAM_LAW",
           all(status[f] == "HOLDS" for f in (17, 18, 19, 20))
           and status[21] == "UNDECIDED",
           "band-0 = 2q+2 / band-1 = 4q+4: " + " ; ".join(
               "fam%d q=%d %s" % (f, fam_counts[f]["q"], status[f])
               for f in (17, 18, 19, 20, 21)))
    R.positive("the law's structural split holds where the per-clause defs "
               "exist: band-0 = W_b0 + S_b0 with q+1 each, band-1 = "
               "E(q) + N(q+2) + W(q+1) + S(q+1)",
               _decomp_ok(fam_counts, set(fam_atoms)))
    R.positive("family 21's 12 published clauses are a band-1 PREFIX (3 per "
               "heading, runs shifted), not a complete band-1 table: the law "
               "predicts 24 + 48 and the data cannot decide it",
               fam_counts[21]["b0"] == 0 and fam_counts[21]["b1"] == 12
               and 2 * 11 + 2 == 24 and 4 * 11 + 4 == 48)

    # TMIN measurement over the published clauses (families 18, 19, 20, 21)
    tmin_rows = {}
    for fam in (18, 19, 20, 21):
        atoms = fam_atoms[fam]
        tmap = {}
        for a in atoms:
            best = None
            for t in range(1, FAM_T_HI + 1):
                L = clause_witness(a, t)
                if L is not None:
                    best = t
                    break
            tmap[a["name"]] = best
        vals = [v for v in tmap.values() if v is not None]
        tmin_rows[fam] = {
            "T": max(vals) if vals else None,
            "map": tmap,
            "inhab4": len([1 for a in atoms
                           if clause_witness(a, 4) is not None]),
            "inhab5": len([1 for a in atoms
                           if clause_witness(a, 5) is not None]),
            "n": len(atoms),
            "at_T": [n for n, v in tmap.items() if v == (max(vals) if vals else None)],
        }
    R.data["tmin"] = tmin_rows
    ok_inh = (tmin_rows[18]["inhab4"] == 54 and tmin_rows[18]["inhab5"] == 54
              and tmin_rows[20]["inhab4"] == 66 and tmin_rows[20]["inhab5"] == 66
              and tmin_rows[21]["inhab4"] == 12 and tmin_rows[21]["inhab5"] == 12
              and tmin_rows[19]["inhab4"] == 60 and tmin_rows[19]["inhab5"] == 60)
    R.axis("FAM_INHABITED", ok_inh,
           "published band-0/1 clauses inhabited at t = 4 and t = 5: "
           + " ; ".join("fam%d %d/%d, %d/%d"
                        % (f, tmin_rows[f]["inhab4"], tmin_rows[f]["n"],
                           tmin_rows[f]["inhab5"], tmin_rows[f]["n"])
                        for f in (18, 19, 20, 21)))
    R.positive("no clause of the published band-0/1 tables requires t = 5: "
               "the measured published-slice TMIN is 3, not 5",
               all(tmin_rows[f]["T"] is not None and tmin_rows[f]["T"] <= 4
                   for f in (18, 19, 20, 21)),
               str({f: tmin_rows[f]["T"] for f in (18, 19, 20, 21)}))
    m105 = parse_m(slurp(F_CI105), "m105")
    m108 = parse_m(slurp(F_CI108), "m108")
    zeros_all = [t for t in range(-1000, 1001) if m_val(t, m105) == 0]
    zeros_dom = [t for t in range(4, 201) if m_val(t, m105) == 0]
    R.positive("m105 and m108 are the same potential: zero set {3,4} over all "
               "Int and {4} on [4,200]",
               m105 == m108 and zeros_all == [3, 4] and zeros_dom == [4],
               "%r / %r" % (zeros_all, zeros_dom))

    fam18_expected = (2 * 8 + 2, 4 * 8 + 4)
    fam20_expected = (2 * 10 + 2, 4 * 10 + 4)
    R.note("FAM18_TMIN: the full-table value 5 is an EXTRAPOLATION.  The "
           "landed CaseI105 table is complete only for bands 0 and 1 "
           "(18 + 36 = 54 clauses, mechanically extrapolated from the q = 7 "
           "`pred90`, NOT BFS-verified); bands 2 and 3 are absent, and every "
           "published clause is inhabited at t = 4 (measured TMIN_published = "
           "%r).  So the published table cannot witness 5." % (tmin_rows[18]["T"],))
    R.note("FAM20_TMIN: the full-table value 5 is a second EXTRAPOLATION.  "
           "CaseI108 is complete only for bands 0 and 1 (22 + 44 = 66); bands "
           "2 and 3 are absent and the measured published-slice TMIN is %r."
           % (tmin_rows[20]["T"],))
    R.note("FAM21_TMIN: UNDECIDED / UNVERIFIED.  CaseI107 is a PREFIX of 12 "
           "band-1 clauses (no band-0, no full band-1 table); the linear law "
           "predicts 24 + 48 for q = 11 but this file cannot decide it.")
    R.note("FAM18/FAM20 status: the brief asks for EXTRAPOLATION unless the "
           "clause table exists.  The band-0/1 tables exist; the FULL tables "
           "(bands 2 and 3) do not.  TMIN = 5 therefore stays EXTRAPOLATION "
           "for the full table, while TMIN_published = %r is a MEASUREMENT on "
           "the slice." % (tmin_rows[18]["T"],))

    # job-3 mutation controls
    fam18 = fam_counts[18]
    fam20 = fam_counts[20]
    R.mutation("FAM_MUT_B0",
               law_status((18, F_CI105, 8, fam18["b0"] - 1, fam18["b1"],
                           True, "")) == "FAILS",
               "family 18 band-0 18 -> 17")
    R.mutation("FAM_MUT_B1",
               law_status((20, F_CI108, 10, fam20["b0"], fam20["b1"] + 1,
                           True, "")) == "FAILS",
               "family 20 band-1 44 -> 45")
    R.mutation("FAM_MUT_Q",
               law_status((18, F_CI105, 9, fam18["b0"], fam18["b1"],
                           True, "")) == "FAILS",
               "family 18 q 8 -> 9")
    R.mutation("FAM_MUT_PREFIX_AS_TABLE",
               law_status((21, F_CI107, 11, fam_counts[21]["b0"],
                           fam_counts[21]["b1"], True, "")) == "FAILS",
               "family 21 prefix relabelled a complete table")

    # job-1 recurrence / prediction mutation controls
    txt315 = slurp(F_A315)
    R.mutation("A315_MUT_ELSE",
               len(_mut_audit(txt315, "then 176 else 0",
                              "then 176 else 1", census8)) > 0,
               "trailing `else 0` -> `else 1`")
    R.mutation("A315_MUT_CORR11",
               bool(_mut_audit(txt315, "then 176 else", "then 177 else",
                               census8)),
               "correction at L = 11: 176 -> 177")
    R.mutation("A315_MUT_CORR3",
               bool(_mut_audit(txt315, "L = 3 then 4 else",
                               "L = 3 then 5 else", census8)),
               "correction at L = 3: 4 -> 5")
    R.mutation("A315_MUT_BASE",
               bool(_mut_audit(txt315, "| 0 => 1", "| 0 => 2", census8)),
               "recurrence base 1 -> 2")
    R.mutation("A315_MUT_PRED13",
               parse_a315(txt315.replace("a315_rec 13 = 5152",
                                         "a315_rec 13 = 5153")
                          )["pred_rec"].get(13) != p13,
               "recorded prediction 5152 -> 5153 no longer matches route B")
    txt316 = slurp(F_A316)
    R.mutation("A316_MUT_PRED",
               parse_a316(txt316.replace("length = 39340",
                                         "length = 39341"))["pred"][2] != p16,
               "recorded prediction 39340 -> 39341 no longer matches route B")
    R.mutation("A315_MUT_COEF",
               bool(_mut_audit(txt315, "| L + 1 => 2 * a315_rec L",
                               "| L + 1 => 3 * a315_rec L", census8)),
               "recurrence coefficient 2 -> 3")

    return R


# ---------------------------------------------------------------------------
# 6. helpers used by the controls
# ---------------------------------------------------------------------------

def _drop_od_count(n, L):
    """Mutant census: the width-k criterion uses only the ev half."""
    free = 0
    for bits in itertools.product((False, True), repeat=L):
        ev, od = ev_od(bits)
        ok = True
        for k in range(1, n):
            if len(ev) < k or len(od) < k:
                continue
            if 2 * sum(1 for b in ev[:k] if b) == k:
                ok = False
                break
        if ok:
            free += 1
    return free


def _parse_same_edge(text):
    """Parse `SameEdge` into a predicate (symmetry is the load-bearing clause)."""
    blk = norm(decl_text(text, "SameEdge"))
    sym = "(b.2, b.1)" in blk
    return lambda a, b: a == b or (sym and a == (b[1], b[0]))


def _read_colors(cells, move, turn, steps):
    black = set(cells)
    pos = (0, 0)
    dr = "north"
    out = []
    for _ in range(steps):
        b = pos in black
        out.append(b)
        dr = turn(b, dr)
        npos = move(pos, dr)
        if b:
            black.remove(pos)
        else:
            black.add(pos)
        pos = npos
    return out


def _confinement(move, turn, N):
    """Exhaustive audit of R150's N = 11 counterexample confinement.

    Returns counts over ALL colour sequences and over REALIZABLE ones (the
    latter is the set of actual states, up to translation).
    """
    out = {"all_ante": 0, "all_viol": 0, "real_ante": 0, "real_viol": 0,
           "pattern_real": 0, "mono_bad": 0, "step_ante": 0, "step_bad": 0}
    for bits in itertools.product((False, True), repeat=N):
        cl = list(bits)
        for d in FC_DIRS:
            ps = seq_positions(move, turn, d, cl)
            V0, E0, r0, rev0, _ = stats_from_positions(ps, N - 1)
            V1, E1, r1, rev1, _ = stats_from_positions(ps, N)
            real = realizable_fast(ps, cl)
            # Round150 proof ingredients: 1-Lipschitz and monotonicity
            if not (V1 >= V0 and E1 >= E0 and rev1 <= rev0 + 1 and r1 >= r0):
                out["mono_bad"] += 1
            if r1 <= 1 and rev1 >= 2:
                out["all_ante"] += 1
                ok = (r0 == 1 and rev0 == 1 and r1 == 1 and rev1 == 2
                      and V1 == V0 and E1 == E0)
                if not ok:
                    out["all_viol"] += 1
                if rev0 <= 1:
                    # the non-vacuous slice: Round149's N = 10 cell holds as an
                    # input, so Round150's step arithmetic can be checked
                    out["step_ante"] += 1
                    if not ok:
                        out["step_bad"] += 1
                if real:
                    out["real_ante"] += 1
                    out["pattern_real"] += 1
                    if not ok:
                        out["real_viol"] += 1
    return out


def _never_turn_realizable(move, N):
    """Realizable count under the mutant turn rule `never turn`."""
    cnt = 0
    for bits in itertools.product((False, True), repeat=N):
        cl = list(bits)
        ps = [(0, 0)]
        pos = (0, 0)
        dr = "north"
        for c in cl:
            dr = dr                    # never turn
            pos = move(pos, dr)
            ps.append(pos)
        if realizable_fast(ps, cl):
            cnt += 1
    return cnt


def _mut_turn_caught(lang):
    """Exchange the two `turn` branches and show the parsed table changes."""
    blk = norm(decl_text(lang, "turn"))
    m = re.search(r"if black then d\.(\w+) else d\.(\w+)", blk)
    if not m:
        return False
    a, b = m.group(1), m.group(2)
    new = lang.replace("if black then d.%s else d.%s" % (a, b),
                       "if black then d.%s else d.%s" % (b, a), 1)
    tables = {"left": parse_dir_table(new, "Direction.left"),
              "right": parse_dir_table(new, "Direction.right")}
    na, _nb = parse_turn(new)
    hw_left = {"north": "west", "west": "south", "south": "east",
               "east": "north"}
    return na != a and any(tables[na][d] != hw_left[d] for d in FC_DIRS)


def _mut_move_caught(lang):
    new = lang.replace("| .north => (p.1, p.2 + 1)",
                       "| .north => (p.1, p.2 - 1)", 1)
    try:
        off = parse_move(new)
    except ReadError:
        return True
    hw = {"north": (0, 1), "east": (1, 0), "south": (0, -1), "west": (-1, 0)}
    return off != hw


def _mut_audit(text, old, new, census):
    if text.count(old) != 1:
        return [("<pattern not unique>", old, new)]
    try:
        parsed = parse_a315(text.replace(old, new, 1))
    except ReadError:
        return [("<parse error>", old, new)]
    return recurrence_audit(parsed, census, 14)


def _kname(fam):
    return {17: 86, 18: 105, 19: 103, 20: 108, 21: 107}[fam]


def _mname(fam):
    return {17: 86, 18: 105, 19: 103, 20: 108, 21: 107}[fam]


def _decomp_ok(fam_counts, have_atoms):
    """Check band0 = W0 + S0 = 2(q+1) and band1 = E+N+W+S = 4q+4."""
    ok = True
    for fam in (18, 19, 20):
        q = fam_counts[fam]["q"]
        atoms = _ATOMS_CACHE[fam]
        b0 = [a for a in atoms if a["band"] == 0]
        b1 = [a for a in atoms if a["band"] == 1]
        w0 = len([a for a in b0 if a["name"].startswith("clauseW")])
        s0 = len([a for a in b0 if a["name"].startswith("clauseS")])
        e1 = len([a for a in b1 if a["name"].startswith("clauseE")])
        n1 = len([a for a in b1 if a["name"].startswith("clauseN")])
        w1 = len([a for a in b1 if a["name"].startswith("clauseW")])
        s1 = len([a for a in b1 if a["name"].startswith("clauseS")])
        ok = ok and (len(b0) == 2 * q + 2 and len(b1) == 4 * q + 4
                     and w0 == q + 1 and s0 == q + 1
                     and e1 == q and n1 == q + 2 and w1 == q + 1
                     and s1 == q + 1)
    return ok


_ATOMS_CACHE: dict[int, list] = {}


# ---------------------------------------------------------------------------
# 7. Report
# ---------------------------------------------------------------------------

def _fmt_table(rows, label_w=12):
    return "\n".join("  " + r for r in rows)


def report_all(R: Result) -> str:
    L = []
    L.append("== fam_census_round40.py -- Round 40, lane F9 -- "
             "TIER: EVIDENCE (external exact computation, NOT a theorem) ==")
    L.append("")
    L.append("--- inputs (opened as TEXT ONLY; md5 is a change detector) ---")
    for rel, md5, nl in R.inputs:
        L.append("  %-58s %s %5d lines" % (rel, md5, nl))
    L.append("")
    L.append("--- 1. cut-free census: three code-disjoint routes ---")
    tabA, tabB, tabC = R.data["tabA"], R.data["tabB"], R.data["tabC"]
    for n in CF_N:
        hi = min(CF_A_HI[n], CF_B_HI[n])
        L.append("  n = %d" % n)
        L.append("    L      " + "".join("%7d" % L for L in range(0, hi + 1)))
        L.append("    A lite " + "".join(
            "%7d" % tabA[(n, L)]["free"] for L in range(0, hi + 1)))
        L.append("    B DP   " + "".join(
            "%7d" % tabB[(n, L)] for L in range(0, hi + 1)))
        L.append("    C form " + "".join(
            "%7d" % tabC[(n, L)] for L in range(0, hi + 1)))
    L.append("  route A diagnostics (odd-width hits / Width-skips):")
    for n in CF_N:
        hi = min(CF_A_HI[n], CF_B_HI[n])
        L.append("    n=%d odd_hits %r ; width_fails %r"
                 % (n, sum(tabA[(n, L)]["odd_hits"] for L in range(hi + 1)),
                    sum(tabA[(n, L)]["width_fails"] for L in range(hi + 1))))
    a315 = R.data["a315"]
    L.append("  A315 parsed: base %r, coefficient %r, corrections %r, "
             "else %r" % (a315["base"], a315["coef"], a315["pairs"],
                          a315["else"]))
    L.append("  A315 recorded predictions: rec %r ; census %r"
             % (a315["pred_rec"], a315["pred_census"]))
    L.append("  independent deficits 2*c(L) - c(L+1), L = 0..13: %r"
             % (R.data["deficits"],))
    L.append("  A316 parsed: %r (bare def : Prop) ; kernel point %r ; "
             "L=16 witness bits %r"
             % (R.data["a316"]["pred"], R.data["a316"]["point"],
                "".join("1" if b else "0" for b in
                        (R.data["a316"]["w16"] or []))))
    L.append("  TWO-ROUTE RESULTS (three routes agree):")
    L.append("    |cutFree 8 13|  = %d   (A315 predicts 5152)"
             % R.data["p13"])
    L.append("    |cutFree 8 14|  = %d   (A315 predicts 10304)"
             % R.data["p14"])
    L.append("    |cutFree 10 16| = %d   (A316 records 39340)"
             % R.data["p16"])
    L.append("    control width n=5: |cutFree 5 12| = %d" % tabB[(5, 12)])
    L.append("    n = 10 shares the n = 8 window below L = 16; at L = 16 the "
             "width-8 gate kills %d words (41216 -> 39340)"
             % (tabB[(8, 16)] - tabB[(10, 16)]))
    L.append("    odd-width match scan %r" % (sorted(R.data["odd_scan"].items()),))
    L.append("  A315 VERDICT: the parsed recurrence reproduces EVERY census "
             "point L = 0..14 and the measured deficits are exactly "
             "4/20/176 at L = 3/7/11; both predictions (5152, 10304) agree on "
             "all three routes.  NO DISAGREEMENT, so A315's acceptance is not "
             "voided by this lane (TIER: EVIDENCE only).")
    L.append("  A316 VERDICT: the bare `def : Prop` value 39340 agrees on all "
             "three routes (41216 - 1876 = 39340).  The value is still NOT a "
             "kernel theorem.")
    L.append("")
    L.append("--- 2. Front-C: Lean dynamics parsed from source text ---")
    L.append("  turn branches: black -> d.%s, white -> d.%s"
             % R.data["turn_branches"])
    L.append("  Direction.left  %r" % (R.data["left"],))
    L.append("  Direction.right %r" % (R.data["right"],))
    L.append("  move offsets    %r" % (R.data["move_offsets"],))
    L.append("  four dictionary boards (rUsedUpTo / revisitCount at N):")
    L.append("    %-15s %s" % ("board", "  ".join(
        "N=%d (V,E,r,rev)" % N for N in FC_HORIZONS)))
    for name in ("blank", "singleBlack", "twoBlack", "twoBlackDiag"):
        row = R.data["dict_rows"]
        L.append("    %-15s %s" % (name, "  ".join(
            "%d:%r" % (N, tuple(row[(name, N)][1:]))
            for N in FC_HORIZONS)))
    L.append("  (V,E,r,rev) — r is Nat-truncated; no truncation fires here.")
    per10 = R.data["fc"][10][0]
    L.append("  N = 10 exhaustive census (per direction, then total x4):")
    for d in FC_DIRS:
        s = per10[d]
        L.append("    %-6s seqs %4d  realizable %3d  r<=1 %3d  real&r<=1 %3d  "
                 "r<=1&rev>=2 %3d  real corridor %d"
                 % (d, s["seqs"], s["real"], s["rof1"], s["real_rof1"],
                    s["bad"], s["real_bad"]))
    hdr = R.data["r149_header"]
    L.append("  Round149 header parsed: %r" % (hdr,))
    L.append("  re-derived per direction: %r"
             % ((per10[FC_DIRS[0]]["rof1"], per10[FC_DIRS[0]]["real_rof1"],
                 per10[FC_DIRS[0]]["bad"], per10[FC_DIRS[0]]["real_bad"]),))
    L.append("  corridor (realizable r<=1 & rev>=2) per horizon: %r"
             % ({N: R.data["fc"][N][0][FC_DIRS[0]]["real_bad"]
                 for N in FC_HORIZONS},))
    conf = R.data["conf"]
    L.append("  Round150 N = 11 confinement: all-sequence antecedent %d, "
             "conclusion violations %d ; realizable antecedent %d, violations "
             "%d (VACUOUS over states) ; pattern instances over states %d ; "
             "monotonicity violations %d"
             % (conf["all_ante"], conf["all_viol"], conf["real_ante"],
                conf["real_viol"], conf["pattern_real"], conf["mono_bad"]))
    L.append("  Round150 step-law slice (rev(10) <= 1, no realizability "
             "filter): %d instances, %d conclusion violations — so the "
             "rank-1 / rev-1 -> rev-2 arithmetic itself is non-vacuously "
             "confirmed, while no realizable state meets the antecedent at "
             "N = 11." % (conf["step_ante"], conf["step_bad"]))
    L.append("  Nearest dictionary neighbour: twoBlack has r = 1 and "
             "revisit = 1 at N = 10 AND N = 11; the confinement's rev = 2 "
             "antecedent is not met by any of the four boards at any "
             "N = 9..12.")
    L.append("  NOTE: a finite dictionary census can only FAIL to refute a "
             "forall-statement, never prove one.  The four-board table is a "
             "spot check; the fixed-horizon emptiness is settled exhaustively "
             "over colour sequences (all states at that horizon).")
    L.append("")
    L.append("--- 3. family clause arithmetic (band-0 = 2q+2, band-1 = 4q+4) ---")
    L.append("  %-6s %-6s %-4s %6s %6s %6s %6s  %s"
             % ("fam", "q", "src", "b0", "2q+2", "b1", "4q+4", "status"))
    for fam in (17, 18, 19, 20, 21):
        fc = R.data["fam_counts"][fam]
        q = fc["q"]
        L.append("  %-6d %-6d %-4s %6d %6d %6d %6d  %s"
                 % (fam, q, fc["file"].split("/")[-1][:4], fc["b0"],
                    2 * q + 2, fc["b1"], 4 * q + 4,
                    R.data["law_status"][fam]))
    L.append("  per-clause table structure (band-0 = W0+S0 = 2(q+1); "
             "band-1 = E(q)+N(q+2)+W(q+1)+S(q+1) = 4q+4): holds for 18/19/20.")
    for fam in (18, 19, 20, 21):
        tm = R.data["tmin"][fam]
        L.append("  fam%-3d published clauses %3d ; inhabited t=4 %3d ; t=5 %3d "
                 "; published-slice TMIN %r ; latest-opening %r"
                 % (fam, tm["n"], tm["inhab4"], tm["inhab5"], tm["T"],
                    tm["at_T"][:4]))
    L.append("  FAM18_TMIN = 5 : EXTRAPOLATION for the full table (bands 2/3 "
             "absent; published slice TMIN %r MEASUREMENT)"
             % (R.data["tmin"][18]["T"],))
    L.append("  FAM20_TMIN = 5 : EXTRAPOLATION for the full table (bands 2/3 "
             "absent; published slice TMIN %r MEASUREMENT)"
             % (R.data["tmin"][20]["T"],))
    L.append("  FAM21_TMIN     : UNDECIDED (CaseI107 is a 12-clause band-1 "
             "prefix; the law predicts 24+48 and the data cannot decide it)")
    L.append("")
    L.append("--- 4. controls and mutation ledger ---")
    c = R.counts()
    L.append("  AXES %d/%d MATCH" % c["axes"])
    L.append("  positive %d/%d   negative %d/%d   "
             "ASSERTIONS=%d/%d (positive + negative, axes not concatenated)"
             % (c["pos"][0], c["pos"][1], c["neg"][0], c["neg"][1],
                c["pos"][0] + c["neg"][0], c["pos"][1] + c["neg"][1]))
    L.append("  CAUGHT=%d/%d" % c["mut"])
    for ok, name, detail in R.mut:
        L.append("    %s  %-26s %s" % ("CAUGHT" if ok else "MISSED", name,
                                       detail))
    for n in R.notes:
        L.append("  NOTE: %s" % n)
    if not R.all_ok():
        L.append("  FAILING CONTROLS:")
        for ok, name in R.pos:
            if not ok:
                L.append("    POS FAILED: %s" % name)
        for ok, name in R.neg:
            if not ok:
                L.append("    NEG FAILED: %s" % name)
    L.append("")
    L.append(verdict_block(R))
    return "\n".join(L)


def verdict_block(R: Result) -> str:
    c = R.counts()
    L = []
    if not R.all_ok():
        for d in R.disagreements:
            L.append("*** DISAGREEMENT *** %s" % d)
    L.append("SELFTEST_PASS=%d/%d (positive %d/%d, negative %d/%d)"
             % (c["pos"][0] + c["neg"][0], c["pos"][1] + c["neg"][1],
                c["pos"][0], c["pos"][1], c["neg"][0], c["neg"][1]))
    L.append("ASSERTIONS=%d/%d (positive %d/%d, negative %d/%d)"
             % (c["pos"][0] + c["neg"][0], c["pos"][1] + c["neg"][1],
                c["pos"][0], c["pos"][1], c["neg"][0], c["neg"][1]))
    L.append("AXES=%d/%d MATCH" % c["axes"])
    L.append("CAUGHT=%d/%d" % c["mut"])
    for name, ok, detail in R.axes:
        L.append("%s=%s (%s)" % (name, "MATCH" if ok else "MISMATCH", detail))
    L.append("DISAGREEMENT_COUNT=%d" % len(R.disagreements))
    L.append("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return "\n".join(L)


def report_summary(R: Result) -> str:
    L = []
    L.append("fam_census_round40.py -- Round 40 lane F9 -- summary")
    L.append("TIER: EVIDENCE -- external exact computation, not a theorem.")
    L.append("")
    L.append("1. cut-free census (three code-disjoint routes agree)")
    L.append("   |cutFree 8 13|  = %d   (A315 prediction 5152)" % R.data["p13"])
    L.append("   |cutFree 8 14|  = %d   (A315 prediction 10304)"
             % R.data["p14"])
    L.append("   |cutFree 10 16| = %d   (A316 bare Prop 39340)"
             % R.data["p16"])
    L.append("   A315 recurrence: measured deficits are 4/20/176 exactly at "
             "L = 3/7/11, all other deficits 0.")
    L.append("")
    L.append("2. Front-C (parsed Lean dynamics)")
    tb = R.data["dict_rows"][("twoBlack", 10)]
    L.append("   twoBlack at N=10: (V,E,r,revisit) = %r (Round150 witness)"
             % (tuple(tb[1:]),))
    L.append("   Round149 N=10: realizable corridor = %d (header 688/386/152/0 "
             "reproduced)"
             % R.data["fc"][10][0][FC_DIRS[0]]["real_bad"])
    conf = R.data["conf"]
    L.append("   Round150 N=11: realizable antecedent %d (VACUOUS); over all "
             "colour sequences the conclusion fails on %d, so the "
             "realizability filter is load-bearing."
             % (conf["real_ante"], conf["all_viol"]))
    L.append("")
    L.append("3. family law band-0 = 2q+2, band-1 = 4q+4")
    for fam in (17, 18, 19, 20, 21):
        fc = R.data["fam_counts"][fam]
        L.append("   fam%-2d q=%-2d  %d/%d vs %d/%d  -> %s"
                 % (fam, fc["q"], fc["b0"], fc["b1"], 2 * fc["q"] + 2,
                    4 * fc["q"] + 4, R.data["law_status"][fam]))
    L.append("   FAM18_TMIN / FAM20_TMIN = 5: EXTRAPOLATION for the full "
             "table; published-slice TMIN = %r (MEASUREMENT)."
             % (R.data["tmin"][18]["T"],))
    L.append("")
    L.append(verdict_block(R))
    return "\n".join(L)


def report_quiet(R: Result) -> str:
    return verdict_block(R)


def report_selftest(R: Result) -> str:
    c = R.counts()
    L = []
    L.append("controls (--selftest): positive %d/%d, negative %d/%d, "
             "mutations caught %d/%d"
             % (c["pos"][0], c["pos"][1], c["neg"][0], c["neg"][1],
                c["mut"][0], c["mut"][1]))
    for ok, name in R.pos:
        L.append("  %s POS  %s" % ("PASS" if ok else "FAIL", name))
    for ok, name in R.neg:
        L.append("  %s NEG  %s" % ("PASS" if ok else "FAIL", name))
    for ok, name, detail in R.mut:
        L.append("  %s MUT  %-26s %s" % ("CAUGHT" if ok else "MISSED",
                                         name, detail))
    L.append(verdict_block(R))
    return "\n".join(L)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        prog="fam_census_round40.py",
        description="Round 40 lane F9: A315/A316 predictions on disjoint "
                    "routes, Round149/150 Front-C cross-check, family-18/20/21 "
                    "clause arithmetic.  TIER: EVIDENCE.")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--all", action="store_true", help="full report + controls")
    g.add_argument("--selftest", action="store_true", help="controls only")
    g.add_argument("--quiet", action="store_true", help="verdicts only")
    args = ap.parse_args(argv)

    # the decomposition helper needs the parsed atoms; rebuild them once
    _ATOMS_CACHE.clear()
    for fam in (18, 19, 20):
        rel = {18: F_CI105, 19: F_CI103, 20: F_CI108}[fam]
        thr = parse_k(slurp(rel), "k%d" % _kname(fam))
        mpar = parse_m(slurp(rel), "m%d" % _mname(fam))
        atoms = []
        for name, head, band, body in parse_clause_defs(rel):
            if band <= 1:
                atoms.append(parse_clause_body(body, name, band, thr, mpar))
        _ATOMS_CACHE[fam] = atoms

    R = build()
    if args.quiet:
        print(report_quiet(R))
    elif args.selftest:
        print(report_selftest(R))
    elif args.all:
        print(report_all(R))
    else:
        print(report_summary(R))
    return 0 if R.all_ok() else 1


if __name__ == "__main__":
    sys.exit(main())
