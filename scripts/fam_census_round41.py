#!/usr/bin/env python3
r"""fam_census_round41.py -- Round 41, lane F9 (independent exact computation).

TIER: EVIDENCE -- external exact computation, NOT a theorem.  Nothing below
enters the Lean trust base.  This lane writes / compiles / imports NO `.lean`
file: no `lake build`, no `#print axioms`, no `.olean` opened or read, no
`SingleBlackEarly` / `SingleBlackFull` touched.  Every Lean input is opened as
TEXT ONLY (`open(..., "r")`) and parsed.  This lane owns exactly two files:

    scripts/fam_census_round41.py   (this script)
    research/F9_ROUND41.md          (the report)

`scripts/fam_census_round40.py` was READ as text (the base) but is NOT imported,
NOT copied and NOT called: every routine below is written from scratch for this
round.  In particular the cut-free routes here are a word enumeration (A), a
per-column count DP (B), an inclusion-exclusion closed form (C) and a
parity-half profile join (D); none of them calls a round-40 function.

SIX ADJUDICATIONS (each printed as MATCH / MISMATCH / UNDECIDED)
  1. |cutFree 10 16| = 39340 (A316's bare `def : Prop`) on three code-disjoint
     routes A/B/C, plus D; A318's width-10 = width-8 collapse range `L <= 15`
     replayed and the width-8 death at `L = 16` measured (1876 words).
  2. |cutFree 8 14| = 10304 by a FOURTH route D (parity-half profile join),
     sharing no code with A/B/C or with round 40.
  3. family 18 bands 2/3: parsed out of `CaseI105` / `CaseI108`.  Neither file
     declares a single band-2/3 clause def, a band-2/3 clause list, or a
     band-2/3 count: the required token is BAND23_UNDEFINED_IN_SOURCE.  The
     sibling family-19 file `CaseI103` DOES carry 24 + 4 such clauses; that is
     reported as context, not as a rule instantiated at q = 8.
  4. Round151's `r151_tbBoard_N10_N11_witness`: recomputed (V,E,r,revisit) =
     (9,9,1,1) at N = 10 and (10,10,1,1) at N = 11, with firstEdgeAt 10 and
     freshLand 10 both true.
  5. BP154's first-passage recurrence extended to n <= 11, k <= 11 (0
     violations), and the reflection ratio n*F/(k*fiber) on the full n <= 10
     grid (every cell with nonzero product is equal; the 0 = 0 cells are
     printed separately).
  6. A314 provenance: the round-39 "kernel theorem agrees" citation is
     superseded by "independent path confirmation"; the repaired A314 md5 and
     its 26/26 gate are recorded.

USAGE
    python3 scripts/fam_census_round41.py --all        # full report
    python3 scripts/fam_census_round41.py --selftest   # controls only
    python3 scripts/fam_census_round41.py --quiet      # verdicts only
    python3 scripts/fam_census_round41.py              # summary

EXIT CODES
    0  every item MATCH/UNDECIDED, every axis and control passed
    1  at least one MISMATCH / failed control (printed loudly)
    2  bad command line

Determinism: no clock, no randomness, no `hash()` ordering, no environment
reads, no unordered container in any printed order.  Two `--all` runs are
byte-identical.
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
# 0. Sources (text only) and commissioned windows
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_A314 = "scratch-codex/persist-a-width/A314CutFreeEightThirteen.lean"
F_A315 = "scratch-codex/persist-a-width/A315CutFreeTransferRecurrence.lean"
F_A316 = "scratch-codex/persist-a-width/A316CutFreeTenFirstCell.lean"
F_A318 = "scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean"
F_R62 = "scratch-codex/persist-c/Round62.lean"
F_R69 = "scratch-codex/persist-c/r69_rank_defs.lean"
F_R80 = "scratch-codex/persist-c/Round80RankDivergenceBridge.lean"
F_R89 = "scratch-codex/persist-c/Round89BlankProfileTable.lean"
F_R92 = "scratch-codex/persist-c/Round92TwoBlackProfile.lean"
F_R120 = "scratch-codex/persist-c/Round120RankTwentyOneAndDeficitLadder.lean"
F_R151 = "scratch-codex/persist-c/Round151CorridorElevenStepLaw.lean"
F_BP143 = "scratch-codex/persist-bprime/BP143NonMonotonePortQuantity.lean"
F_BP144 = "scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean"
F_BP148 = "scratch-codex/persist-bprime/BP148PortVoltageFiberCardinality.lean"
F_BP154 = "scratch-codex/persist-bprime/BP154BallotFirstPassage.lean"
F_CI90 = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
F_CI103 = "scratch-codex/persist-d/CaseI103Family19Band0PerClause.lean"
F_CI105 = "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean"
F_CI107 = "scratch-codex/persist-d/CaseI107Family21Prefix.lean"
F_CI108 = "scratch-codex/persist-d/CaseI108Family20BandOneTable.lean"
F_A314_LOG = ("research/gate-logs-2026-12-10-round41/"
              "r41_A314CutFreeEightThirteen.lean.log")

SOURCES = [F_LANG, F_A314, F_A315, F_A316, F_A318, F_R62, F_R69, F_R80,
           F_R89, F_R92, F_R120, F_R151, F_BP143, F_BP144, F_BP148,
           F_BP154, F_CI90, F_CI103, F_CI105, F_CI107, F_CI108]

# key cut-free points: (width n, word length L)
CUT_POINTS = [(10, 16), (8, 14), (8, 13), (5, 12)]
CENSUS_HI = 18
D_K = 2  # width of the A316 target

DIRS = ("north", "east", "south", "west")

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


def md5_text(s: str) -> str:
    return hashlib.md5(s.encode("utf-8")).hexdigest()


def nlines(rel: str) -> int:
    t = slurp(rel)
    return t.count("\n") + (0 if t.endswith("\n") else 1)


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


class ReadError(Exception):
    pass


def block_after(text: str, start: int) -> str:
    rest = text[start:]
    m = re.search(r"\n(?=\S)", rest)
    return rest[:m.start()] if m else rest


def decl_block(text: str, name: str, kind: str = "def") -> str:
    """The whole declaration, signature plus indented arms/body."""
    m = re.search(r"^%s\s+%s\b" % (kind, re.escape(name)), text, re.M)
    if not m:
        raise ReadError("declaration %r (%s) not found" % (name, kind))
    blk = block_after(text, m.start())
    if not blk.strip():
        raise ReadError("empty declaration %r" % (name,))
    return blk


# ---------------------------------------------------------------------------
# 1. Result container
# ---------------------------------------------------------------------------

class Result:
    def __init__(self):
        self.inputs = []
        self.axes = []
        self.pos = []
        self.neg = []
        self.mut = []
        self.atoms = []
        self.notes = []
        self.data = {}
        self.items = []

    def axis(self, name, ok, detail=""):
        self.axes.append((name, bool(ok), detail))

    def positive(self, label, ok, detail=""):
        self.pos.append((label, bool(ok), detail))

    def negative(self, label, ok, detail=""):
        self.neg.append((label, bool(ok), detail))

    def mutation(self, name, caught, detail=""):
        self.mut.append((name, bool(caught), detail))

    def replay(self, name, ok, detail="", ncmp=1):
        self.atoms.append((name, bool(ok), detail, int(ncmp)))

    def note(self, s):
        self.notes.append(s)

    def item(self, name, verdict, detail):
        self.items.append((name, verdict, detail))

    def axes_ok(self):
        return all(ok for _, ok, _ in self.axes)

    def controls_ok(self):
        return (all(ok for _, ok, _ in self.pos)
                and all(ok for _, ok, _ in self.neg)
                and all(ok for _, ok, _ in self.mut)
                and all(ok for _, ok, _, _ in self.atoms))

    def mismatches(self):
        return [x for x in self.items if x[1] == "MISMATCH"]

    def disagreement_count(self):
        return (len(self.mismatches())
                + len([1 for _, ok, _ in self.axes if not ok])
                + len([1 for _, ok, _ in self.mut if not ok])
                + len([1 for _, ok, _, _ in self.atoms if not ok]))


# ---------------------------------------------------------------------------
# 2. Cut-free census: four code-disjoint routes
#
#    The object is the A296 census: words w of length L, transported by
#    a296_toBlock w = (r, r, r, r) with r = (w[0::2], w[1::2]); a width-k
#    match is the four literal A219.MatchAt equations on the four copies.
# ---------------------------------------------------------------------------

def ev_od(word):
    return list(word[0::2]), list(word[1::2])


def row_ones(row):
    return sum(1 for b in row[0] if b) + sum(1 for b in row[1] if b)


def row_sgn(row):
    return sum(1 for b in row[1] if b) - sum(1 for b in row[0] if b)


def match_at_literal(M, r0, r1, r2, r3):
    """The four literal A219.MatchAt equations, four distinct row copies."""
    return (len(r0[0]) == M and len(r0[1]) == M
            and len(r1[0]) == M and len(r1[1]) == M
            and len(r2[0]) == M and len(r2[1]) == M
            and len(r3[0]) == M and len(r3[1]) == M
            and row_ones(r0) == M + row_sgn(r3)
            and row_ones(r1) == M + row_sgn(r2)
            and row_ones(r2) == M - row_sgn(r0)
            and row_ones(r3) == M - row_sgn(r1))


def route_word(n, L):
    """Route A: enumerate words, evaluate the literal four-equation test."""
    free = 0
    width_fails = 0
    odd_hits = 0
    hits: dict[int, int] = {}
    for bits in itertools.product((False, True), repeat=L):
        ev, od = ev_od(bits)
        killed = False
        for k in range(1, n):
            if len(ev) < k or len(od) < k:
                width_fails += 1
                continue
            r = (ev[:k], od[:k])
            if match_at_literal(k, r, r, r, r):
                hits[k] = hits.get(k, 0) + 1
                if k % 2:
                    odd_hits += 1
                killed = True
                break
        if not killed:
            free += 1
    return {"free": free, "odd_hits": odd_hits,
            "width_fails": width_fails, "hits": hits}


def live_widths(n, L):
    return [k for k in range(2, n, 2) if k <= L // 2]


def route_col_dp(n, L):
    """Route B: per-column DP on (ones in ev prefix, ones in od prefix).

    A word of length L is L//2 columns of two bits plus, when L is odd, one
    trailing even-index bit.  At column j the two running counts are the
    prefix counts of ev[:j] and od[:j]; a live width j is killed exactly when
    both equal j/2.  No MatchAt call, no word built.
    """
    half = L // 2
    live = set(live_widths(n, L))
    states = {(0, 0): 1}
    for j in range(1, half + 1):
        nxt: dict[tuple[int, int], int] = {}
        for (ce, co), mult in states.items():
            for be in (0, 1):
                for bo in (0, 1):
                    ne, no = ce + be, co + bo
                    if j in live and 2 * ne == j and 2 * no == j:
                        continue
                    nxt[(ne, no)] = nxt.get((ne, no), 0) + mult
        states = nxt
    total = sum(states.values())
    return total * (2 if L % 2 else 1)


def route_ie(n, L):
    """Route C: inclusion-exclusion closed form over the live widths.

    For S = {k_1 < ... < k_r} the number of words matching at every k in S is
        (prod_j C(dk_j, dk_j/2))^2 * 2^(L - 2*max S),  dk_j = k_j - k_{j-1},
    because the two parity halves are independent and the bits after the last
    boundary are free.  Sum with (-1)^|S|.
    """
    live = live_widths(n, L)
    total = 1 << L
    for r in range(1, len(live) + 1):
        for S in itertools.combinations(live, r):
            prod = 1
            prev = 0
            for k in S:
                prod *= comb(k - prev, k // 2 - prev // 2)
                prev = k
            total += (-1 if r % 2 else 1) * prod * prod * (1 << (L - 2 * S[-1]))
    return total


def route_profile_join(n, L):
    """Route D: join the two parity halves by their count profiles.

    Enumerate every ev-half and every od-half separately, group each by the
    vector of cumulative ones at the live widths, then join profile pairs.  A
    pair is cut-free iff no live width has both counts equal to k/2.  No
    per-word testing and no column stepping; the free bits are inside the two
    half enumerations, so no trailing factor is applied.
    """
    live = live_widths(n, L)
    he = (L + 1) // 2
    ho = L // 2

    def profiles(h):
        out: dict[tuple[int, ...], int] = {}
        for bits in itertools.product((False, True), repeat=h):
            pref = [0]
            for b in bits:
                pref.append(pref[-1] + (1 if b else 0))
            key = tuple(pref[k] for k in live)
            out[key] = out.get(key, 0) + 1
        return out

    pe = profiles(he)
    po = profiles(ho)
    total = 0
    for a, ma in pe.items():
        for b, mb in po.items():
            ok = True
            for i, k in enumerate(live):
                if 2 * a[i] == k and 2 * b[i] == k:
                    ok = False
                    break
            if ok:
                total += ma * mb
    return total


def census_col(n, hi):
    return [route_col_dp(n, L) for L in range(hi + 1)]


def width8_scan(hi):
    """Number of (word, width-8) matches over every word of length <= hi."""
    hits = 0
    for L in range(hi + 1):
        if L < 16:
            continue
        for bits in itertools.product((False, True), repeat=L):
            ev, od = ev_od(bits)
            r = (ev[:8], od[:8])
            if match_at_literal(8, r, r, r, r):
                hits += 1
    return hits


# ---------------------------------------------------------------------------
# 3. A315 / A316 / A318 / A314 source parsing
# ---------------------------------------------------------------------------

def parse_a315(text):
    corr = norm(decl_block(text, "a315_correction"))
    pairs = [(int(a), int(b))
             for a, b in re.findall(r"L = (\d+) then (\d+)", corr)]
    elses = re.findall(r"else (\d+)", corr)
    rec = norm(decl_block(text, "a315_rec"))
    mb = re.search(r"\|\s*0\s*=>\s*(\d+)", rec)
    mc = re.search(r"\|\s*L \+ 1\s*=>\s*(\d+)\s*\*\s*a315_rec L", rec)
    pred_rec = {int(k): int(v) for k, v in
                re.findall(r"theorem\s+a315_rec_(\d+)\s*:\s*a315_rec\s+\1"
                           r"\s*=\s*(\d+)", text)}
    pred_cen = {int(k): int(v) for k, v in
                re.findall(r"theorem\s+a315_census_(\d+)\s*:\s*a315_census"
                           r"\s+\1\s*=\s*(\d+)", text)}
    return {"pairs": pairs, "else": int(elses[-1]) if elses else None,
            "base": int(mb.group(1)) if mb else None,
            "coef": int(mc.group(1)) if mc else None,
            "pred_rec": pred_rec, "pred_cen": pred_cen}


def a315_correction(parsed, L):
    for k, v in parsed["pairs"]:
        if L == k:
            return v
    return parsed["else"]


def a315_values(parsed, upto):
    vals = [parsed["base"]]
    for L in range(upto):
        vals.append(parsed["coef"] * vals[-1] - a315_correction(parsed, L))
    return vals


def parse_a316(text):
    m = re.search(r"def\s+a316_cutFree10_L16_first_cell\s*:\s*Prop\s*:=\s*"
                  r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                  text)
    pt = re.search(r"theorem\s+a316_cutFree10_L10_count\s*:\s*"
                   r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                   text)
    w = re.search(r"theorem\s+a316_width8_live_at_16[\s\S]*?#v\[([a-z,\s]+)\]",
                  text)
    bits = [b.strip() == "true" for b in w.group(1).split(",")] if w else None
    return {"pred": (int(m.group(1)), int(m.group(2)), int(m.group(3)))
            if m else None,
            "point": (int(pt.group(1)), int(pt.group(2)), int(pt.group(3)))
            if pt else None,
            "w16": bits}


def parse_a318(text):
    out = {"collapse_bound": None, "census": {}, "deficit": None,
           "prop": None}
    m = re.search(r"theorem\s+a318_cutFreeList_10_eq_8_range\s*\(L : Nat\)"
                  r"\s*\(hL : L ≤ (\d+)\)", text)
    if m:
        out["collapse_bound"] = int(m.group(1))
    for m in re.finditer(r"theorem\s+a318_census_10_(\d+)\s*:\s*"
                         r"\(a296_cutFreeList\s+10\s+\1\)\.length\s*=\s*(\d+)",
                         text):
        out["census"][int(m.group(1))] = int(m.group(2))
    m = re.search(r"theorem\s+a318_width6_deficit_176[\s\S]*?"
                  r"\(a296_cutFreeList\s+10\s+12\)\.length\s*=\s*"
                  r"2 \* \(a296_cutFreeList\s+10\s+11\)\.length - (\d+)", text)
    if m:
        out["deficit"] = int(m.group(1))
    m = re.search(r"def\s+a318_cutFree10_L16_first_cell\s*:\s*Prop\s*:=\s*"
                  r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                  text)
    if m:
        out["prop"] = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    return out


def parse_a314_provenance():
    """Parse the repaired A314 numeral and the round-41 gate log (text only)."""
    lean = slurp(F_A314)
    out = {"md5": md5_of(F_A314), "numeral": None, "gate_rows": None,
           "gate_sorry": None, "gate_reduce": None, "gate_log": F_A314_LOG}
    m = re.search(r"theorem\s+a314_cutFree8_L13\s*:\s*"
                  r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
                  lean)
    if m:
        out["numeral"] = (int(m.group(1)), int(m.group(2)), int(m.group(3)))
    try:
        log = slurp(F_A314_LOG)
    except OSError:
        return out
    rows = [ln for ln in log.splitlines()
            if re.match(r"^'LangtonsAnt\.A314\.", ln)]
    out["gate_rows"] = len(rows)
    out["gate_sorry"] = sum(1 for ln in log.splitlines() if "sorryAx" in ln)
    out["gate_reduce"] = sum(1 for ln in log.splitlines()
                             if "ofReduceBool" in ln)
    return out


# ---------------------------------------------------------------------------
# 4. Lean dynamics + rank vocabulary, parsed as text
# ---------------------------------------------------------------------------

def parse_dir(text, name):
    blk = decl_block(text, name)
    return dict(re.findall(r"\|\s*\.(\w+)\s*=>\s*\.(\w+)", blk))


def parse_turn(text):
    blk = norm(decl_block(text, "turn"))
    m = re.search(r"if black then d\.(\w+) else d\.(\w+)", blk)
    if not m:
        raise ReadError("turn text not in if/then/else shape")
    return m.group(1), m.group(2)


def parse_coord(expr, base):
    s = expr.replace(" ", "")
    if s == base:
        return 0
    m = re.fullmatch(re.escape(base) + r"([+-])(\d+)", s)
    if not m:
        raise ReadError("coordinate %r" % (expr,))
    return int(m.group(2)) * (1 if m.group(1) == "+" else -1)


def parse_move(text):
    blk = decl_block(text, "move")
    out = {}
    for d, expr in re.findall(r"\|\s*\.(\w+)\s*=>\s*\(([^)]*)\)", blk):
        lhs, rhs = [x.strip() for x in expr.split(",")]
        out[d] = (parse_coord(lhs, "p.1"), parse_coord(rhs, "p.2"))
    return out


def parse_two_black(text):
    blk = norm(decl_block(text, "twoBlack"))
    mb = re.search(r"board := (.*?), pos :=", blk)
    expr = mb.group(1) if mb else ""
    cells = [(int(a), int(b)) for a, b in
             re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", expr)]
    pos = re.search(r"pos := \(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", blk)
    dr = re.search(r"dir := \.(\w+)", blk)
    return {"cells": cells,
            "pos": (int(pos.group(1)), int(pos.group(2))) if pos else None,
            "dir": dr.group(1) if dr else None,
            "body": blk}


def parse_tb_board(text):
    blk = norm(decl_block(text, "tbBoard", "abbrev"))
    m = re.search(r":=\s*LangtonsAnt\.Round92\.twoBlack", blk)
    return {"target": "Round92.twoBlack" if m else None, "body": blk}


def same_edge(a, b):
    """`Round69.SameEdge a b := a = b ∨ a = (b.2, b.1)`."""
    return a == b or a == (b[1], b[0])


def step_run(cells, offsets, turn_tab, steps):
    black = set(cells)
    pos = (0, 0)
    dr = "north"
    positions = [pos]
    read = []
    for _ in range(steps):
        c = pos in black
        read.append(c)
        dr = turn_tab["left"][dr] if c else turn_tab["right"][dr]
        dx, dy = offsets[dr]
        pos = (pos[0] + dx, pos[1] + dy)
        if c:
            black.remove(positions[-1])
        else:
            black.add(positions[-1])
        positions.append(pos)
    return positions, read


def first_visit_at(ps, t):
    return all(ps[u] != ps[t] for u in range(t))


def fresh_land(ps, t):
    return all(ps[u] != ps[t + 1] for u in range(t + 1))


def first_edge_at(ps, t):
    a = (ps[t], ps[t + 1])
    return all(not same_edge((ps[u], ps[u + 1]), a) for u in range(t))


def V_lit(ps, N):
    return sum(1 for t in range(N + 1) if first_visit_at(ps, t))


def E_lit(ps, N):
    return sum(1 for t in range(N) if first_edge_at(ps, t))


def r_used(ps, N):
    v = E_lit(ps, N) + 1 - V_lit(ps, N)
    return v if v > 0 else 0


def revisit(ps, N):
    v = N - E_lit(ps, N)
    return v if v > 0 else 0


def V_set(ps, N):
    return len(set(ps[:N + 1]))


def E_set(ps, N):
    edges = set()
    for t in range(N):
        a, b = ps[t], ps[t + 1]
        edges.add((a, b) if a <= b else (b, a))
    return len(edges)


def rank_quad(ps, N):
    """(V, E, rUsedUpTo, revisitCount) by the literal filtered-range defs."""
    return (V_lit(ps, N), E_lit(ps, N), r_used(ps, N), revisit(ps, N))


def parse_r89_blank(text):
    out = {}
    pat = (r"theorem\s+blank_profile_(\d+)\s*:\s*"
           r"VupTo\s+blank\s+\1\s*=\s*(\d+)\s*∧\s*"
           r"EupTo\s+blank\s+\1\s*=\s*(\d+)\s*∧\s*"
           r"rUsedUpTo\s+blank\s+\1\s*=\s*(\d+)\s*∧\s*"
           r"revisitCount\s+blank\s+\1\s*=\s*(\d+)")
    for m in re.finditer(pat, text):
        out[int(m.group(1))] = tuple(int(m.group(i)) for i in range(2, 6))
    return out


def parse_r151_witness(text):
    blk = decl_block(text, "r151_tbBoard_N10_N11_witness", "theorem")
    out = {}
    for q in re.finditer(r"(rUsedUpTo|revisitCount|VupTo|EupTo)\s+tbBoard"
                         r"\s+(\d+)\s*=\s*(\d+)", blk):
        out[(q.group(1), int(q.group(2)))] = int(q.group(3))
    for q in re.finditer(r"(firstEdgeAt|freshLand)\s+tbBoard\s+(\d+)"
                         r"\s*=\s*(true|false)", blk):
        out[(q.group(1), int(q.group(2)))] = (q.group(3) == "true")
    return out


# ---------------------------------------------------------------------------
# 5. BP154 / BP148 parsing and the first-passage table
# ---------------------------------------------------------------------------

def parse_bp154(text):
    out = {}
    out["firstReach"] = norm(decl_block(text, "bp154_firstReach"))
    out["prefix"] = norm(decl_block(text, "bp154_prefixFirstPassage"))
    st = norm(decl_block(text, "bp154_prefixFirstPassage_succ", "theorem"))
    out["succ_stmt"] = st
    out["succ_ok"] = (
        "bp154_prefixFirstPassage (n + 1) (k + 1) = "
        "bp154_prefixFirstPassage n k + bp154_prefixFirstPassage n (k + 2)"
        in st)
    out["witness"] = {}
    for m in re.finditer(r"theorem\s+bp154_witness_prefix_(\d+)_(\d+)\s*:"
                         r"\s*bp154_prefixFirstPassage\s+\1\s+\2\s*=\s*(\d+)",
                         text):
        out["witness"][(int(m.group(1)), int(m.group(2)))] = int(m.group(3))
    m = re.search(r"theorem\s+bp154_witness_fiber_4_2\s*:\s*"
                  r"bp148_voltageFiber\s+4\s+\(2 : Int\)\s*=\s*(\d+)", text)
    out["fiber_witness"] = int(m.group(1)) if m else None
    return out


def parse_bp148(text):
    out = {}
    out["fiber"] = norm(decl_block(text, "bp148_voltageFiber"))
    out["words"] = norm(decl_block(text, "bp148_words"))
    return out


def q_from_word(word):
    """The ±1 walk: (n - 2*popcount) at the end, and every prefix."""
    out = [0]
    q = 0
    for b in word:
        q += -1 if b else 1
        out.append(q)
    return out


def first_passage_table(nmax, kmax):
    """F[n][k] = # length-n words first reaching +k at step n (literal)."""
    F = [[0] * (kmax + 1) for _ in range(nmax + 1)]
    fib = [[0] * (kmax + 1) for _ in range(nmax + 1)]
    for n in range(nmax + 1):
        for bits in itertools.product((False, True), repeat=n):
            qs = q_from_word(bits)
            q = qs[-1]
            if 0 <= q <= kmax:
                fib[n][q] += 1
            for k in range(0, kmax + 1):
                if q == k and all(qs[j] < k for j in range(n)):
                    F[n][k] += 1
    return F, fib


def recurrence_violations(F, nmax, kmax):
    bad = []
    for n in range(0, nmax):
        for k in range(0, kmax):
            if F[n + 1][k + 1] != F[n][k] + F[n][k + 2]:
                bad.append((n, k, F[n + 1][k + 1], F[n][k], F[n][k + 2]))
    return bad


# ---------------------------------------------------------------------------
# 6. Family clause tables (CaseI90/103/105/107/108), parsed as text
# ---------------------------------------------------------------------------

CLAUSE_DEF = re.compile(
    r"^def (clause[A-Z])_b([0-3])(?:_([A-Za-z0-9]+))?\s+"
    r"\(t L : Int\) : Bool :=", re.M)


def parse_case_tables(rel):
    txt = slurp(rel)
    out = {"clauses": [], "cuts": None, "mpar": None, "lists": {},
           "counts": {}, "band_defs": {0: 0, 1: 0, 2: 0, 3: 0},
           "b2tokens": len(re.findall(r"_b2_|_b2\b", txt)),
           "b3tokens": len(re.findall(r"_b3_|_b3\b", txt))}
    for m in CLAUSE_DEF.finditer(txt):
        head, band, tag = m.group(1), int(m.group(2)), m.group(3) or ""
        name = "%s_b%d%s" % (head, band, ("_" + tag) if tag else "")
        body = norm(block_after(txt, m.end()))
        out["clauses"].append({"name": name, "band": band, "body": body})
        out["band_defs"][band] += 1
    kname = re.search(r"^def (k\d+) \(t L : Int\) : Int :=", txt, re.M)
    mname = re.search(r"^def (m\d+) \(t : Int\) : Int :=", txt, re.M)
    if kname:
        blk = norm(decl_block(txt, kname.group(1)))
        out["cuts"] = [(int(a), int(b))
                       for a, b in re.findall(r"L ≤ (\d+) \* t - (\d+)", blk)]
    if mname:
        blk = norm(decl_block(txt, mname.group(1)))
        mm = re.search(r"(\d+) \* \(\(t - (\d+)\) / (\d+)\) ([+-]) (\d+)",
                       blk)
        if mm:
            out["mpar"] = (int(mm.group(1)), int(mm.group(2)),
                           int(mm.group(3)), mm.group(4), int(mm.group(5)))
    for lm in re.finditer(r"^def (\w+Clauses)\s+"
                          r"\(t L : Int\) : List Bool :=", txt, re.M):
        body = block_after(txt, lm.end())
        names = re.findall(r"(clause[A-Z]_b[0-3](?:_[A-Za-z0-9]+)?)", body)
        out["lists"][lm.group(1)] = names
    for cm in re.finditer(r"theorem (\w*band([0-3])_count_eq|"
                          r"caseI\d+_clause_count_eq)\s*:\s*"
                          r"(\w+)\s*=\s*(\d+)", txt):
        out["counts"][cm.group(1)] = (int(cm.group(4)), cm.group(2))
    return out


def band_eval(cuts, t, L):
    for i, (a, b) in enumerate(cuts):
        if L <= a * t - b:
            return i
    return len(cuts)


def m_value(t, mpar):
    coef, a, d, sign, c = mpar
    q = (t - a) // d
    return coef * q + (c if sign == "+" else -c)


def parse_clause_atoms(cl, cuts, mpar):
    b = cl["body"]
    at = {"name": cl["name"], "band": cl["band"], "cuts": cuts,
          "mpar": mpar, "shift": 0, "shift_b": 0, "eq": False,
          "lo_mult": 0, "lo_sub": 0,
          "hi_m": 0, "hi_c": 0, "hi_t": 0,
          "par": None, "par_mult": 0, "par_val": 0}
    ms = re.search(r"L - (\d+) \* \((\d+) \* t - (\d+)\)", b)
    if ms:
        at["shift"] = int(ms.group(1))
        at["shift_b"] = int(ms.group(2))
        at["shift_c"] = int(ms.group(3))
    base = ("L - %d * (%d * t - %d)" % (at["shift"], at["shift_b"],
                                       at["shift_c"])
            if at["shift"] else "L")
    at["base"] = base
    if re.search(re.escape(base) + r" = t - 1", b):
        at["eq"] = True
        return at
    mlo = re.search(r"(?:(\d+) \* t - 1|(\d+) \* t|t|0) ≤ "
                    + re.escape(base), b)
    if not mlo:
        raise ReadError("clause %r: no lower cut" % (cl["name"],))
    if mlo.group(1) is not None:
        at["lo_mult"], at["lo_sub"] = int(mlo.group(1)), 1
    elif mlo.group(2) is not None:
        at["lo_mult"], at["lo_sub"] = int(mlo.group(2)), 0
    elif mlo.group(0).startswith("t"):
        at["lo_mult"], at["lo_sub"] = 1, 0
    mhi = re.search(re.escape(base) + r" ≤ (.*?)(?= ∧ |$)", b)
    if not mhi:
        raise ReadError("clause %r: no upper cut" % (cl["name"],))
    hi = mhi.group(1).strip()
    m = re.fullmatch(r"m\d+ t \+ 1(?: \+ (\d+) \* t)?", hi)
    if m:
        at["hi_m"], at["hi_c"] = 1, 1
        at["hi_t"] = int(m.group(1)) if m.group(1) else 0
    elif re.fullmatch(r"m\d+ t - 1", hi):
        at["hi_m"], at["hi_c"], at["hi_t"] = 1, -1, 0
    elif re.fullmatch(r"t \+ m\d+ t", hi):
        at["hi_m"], at["hi_c"], at["hi_t"] = 1, 0, 1
    else:
        raise ReadError("clause %r: upper cut %r" % (cl["name"], hi))
    mp = re.search(r"\(" + re.escape(base) + r" \+ (\d+) \* t\) % 2 = (\d)",
                   b)
    if mp:
        at["par"] = True
        at["par_mult"], at["par_val"] = int(mp.group(1)), int(mp.group(2))
    return at


def clause_pred(at, t, L):
    if band_eval(at["cuts"], t, L) != at["band"]:
        return False
    base = L - at["shift"] * (at["shift_b"] * t - at["shift_c"]) \
        if at["shift"] else L
    if at["eq"]:
        return base == t - 1
    if base < at["lo_mult"] * t - at["lo_sub"]:
        return False
    if base > at["hi_m"] * m_value(t, at["mpar"]) + at["hi_c"] \
            + at["hi_t"] * t:
        return False
    if at["par"] and (base + at["par_mult"] * t) % 2 != at["par_val"]:
        return False
    return True


def clause_direct(body, t, L, kname, mname, cuts, mpar):
    """Evaluate the literal `decide (...)` body after substituting k/m."""
    s = norm(body)
    s = s.replace(kname + " t L", str(band_eval(cuts, t, L)))
    s = s.replace(mname + " t", str(m_value(t, mpar)))
    s = s.replace("decide (", "(")
    s = re.sub(r"\bL\b", "(%d)" % L, s)
    s = re.sub(r"\bt\b", "(%d)" % t, s)
    s = s.replace(" ∧ ", " and ").replace("≤", "<=")
    s = re.sub(r"(?<![<>!=])=(?!=)", "==", s)
    return bool(eval(s, {"__builtins__": {}}, {}))


def parse_pred90_counts():
    txt = slurp(F_CI90)
    i = txt.index("def pred90")
    rest = txt[i:]
    stop = re.search(r"\n(?:def|theorem|abbrev|structure|inductive|end)\s",
                     rest)
    blk = rest[:stop.start()] if stop else rest
    counts = {0: 0, 1: 0, 2: 0, 3: 0}
    for b in re.findall(r"k86 t L = (\d)", blk):
        counts[int(b)] += 1
    return counts


def law_status(q, b0, b1, complete):
    if not complete:
        return "UNDECIDED"
    return "HOLDS" if (b0 == 2 * q + 2 and b1 == 4 * q + 4) else "FAILS"


# ---------------------------------------------------------------------------
# 7. Build: every number, every control
# ---------------------------------------------------------------------------

def build() -> Result:
    R = Result()
    R.inputs = [(rel, md5_of(rel), nlines(rel)) for rel in SOURCES]

    # ---------------- 0. cut-free four routes ----------------------------
    cut = {}
    for n, L in CUT_POINTS:
        a = route_word(n, L)
        cut[(n, L)] = {"A": a["free"], "B": route_col_dp(n, L),
                       "C": route_ie(n, L), "D": route_profile_join(n, L),
                       "diag": a}
    R.data["cut"] = cut
    R.data["census"] = {n: census_col(n, CENSUS_HI) for n in (5, 8, 10)}
    census = R.data["census"]

    ab = [p for p in CUT_POINTS if cut[p]["A"] != cut[p]["B"]]
    ac = [p for p in CUT_POINTS if cut[p]["A"] != cut[p]["C"]]
    ad = [p for p in CUT_POINTS if cut[p]["A"] != cut[p]["D"]]
    R.axis("CUTFREE_A_B", not ab, "word enum vs column DP, mismatches %r"
           % (ab,))
    R.axis("CUTFREE_A_C", not ac, "word enum vs inclusion-exclusion, "
           "mismatches %r" % (ac,))
    R.axis("CUTFREE_A_D", not ad, "word enum vs profile join, mismatches %r"
           % (ad,))
    bc = [(n, L) for n in (5, 8, 10) for L in range(CENSUS_HI + 1)
          if census[n][L] != route_ie(n, L)]
    R.axis("CUTFREE_B_C_RANGE", not bc,
           "column DP vs closed form on n in (5,8,10), L = 0..%d: "
           "mismatches %r" % (CENSUS_HI, bc[:4]))
    R.axis("CUTFREE_ABC_10_16",
           cut[(10, 16)]["A"] == cut[(10, 16)]["B"] == cut[(10, 16)]["C"]
           == 39340,
           "A/B/C = %d/%d/%d" % (cut[(10, 16)]["A"], cut[(10, 16)]["B"],
                                 cut[(10, 16)]["C"]))
    R.axis("CUTFREE_ABCD_8_14",
           cut[(8, 14)]["A"] == cut[(8, 14)]["B"] == cut[(8, 14)]["C"]
           == cut[(8, 14)]["D"] == 10304,
           "A/B/C/D = %d/%d/%d/%d"
           % (cut[(8, 14)]["A"], cut[(8, 14)]["B"], cut[(8, 14)]["C"],
              cut[(8, 14)]["D"]))

    # ---------------- 1. A315 recurrence, A316 / A318 predictions -------
    a315 = parse_a315(slurp(F_A315))
    a316 = parse_a316(slurp(F_A316))
    a318 = parse_a318(slurp(F_A318))
    R.data["a315"], R.data["a316"], R.data["a318"] = a315, a316, a318

    rec = a315_values(a315, 14)
    rec_bad = [(L, rec[L], census[8][L]) for L in range(15)
               if rec[L] != census[8][L]]
    deficits = [2 * census[8][L] - census[8][L + 1] for L in range(14)]
    deficit_bad = [(L, deficits[L], a315_correction(a315, L))
                   for L in range(14)
                   if deficits[L] != a315_correction(a315, L)]
    R.replay("A315.a315_correction + a315_rec",
             a315["pairs"] == [(3, 4), (7, 20), (11, 176)]
             and a315["else"] == 0 and a315["base"] == 1
             and a315["coef"] == 2 and not rec_bad and not deficit_bad,
             "corrections %r else %r base %d coef %d; L=0..14 mismatches %r"
             % (a315["pairs"], a315["else"], a315["base"], a315["coef"],
                rec_bad[:3]), ncmp=15)
    R.replay("A315.a315_rec_13/14 + a315_census_13/14",
             a315["pred_rec"].get(13) == 5152
             and a315["pred_rec"].get(14) == 10304
             and a315["pred_cen"].get(13) == 5152
             and a315["pred_cen"].get(14) == 10304,
             "rec 13/14 = %r/%r ; census 13/14 = %r/%r"
             % (a315["pred_rec"].get(13), a315["pred_rec"].get(14),
                a315["pred_cen"].get(13), a315["pred_cen"].get(14)),
             ncmp=4)
    R.axis("A315_RECURRENCE", not rec_bad and not deficit_bad,
           "parsed recurrence vs independent n=8 census L=0..14: %r ; "
           "deficits %r" % (rec_bad[:3], deficit_bad[:3]))

    R.replay("A316.a316_cutFree10_L16_first_cell",
             a316["pred"] == (10, 16, cut[(10, 16)]["A"]),
             "parsed %r vs route A %d"
             % (a316["pred"], cut[(10, 16)]["A"]))
    R.replay("A316.a316_cutFree10_L10_count",
             a316["point"] == (10, 10, census[10][10]),
             "parsed %r vs census %d"
             % (a316["point"], census[10][10]))
    w16 = a316["w16"]
    w16_ok = bool(w16) and len(w16) == 16 and match_at_literal(
        8, (w16[0::2], w16[1::2]), (w16[0::2], w16[1::2]),
        (w16[0::2], w16[1::2]), (w16[0::2], w16[1::2]))
    R.replay("A316.a316_width8_live_at_16", w16_ok,
             "parsed 16-bit witness matches at k=8")
    R.replay("A318.a318_cutFreeList_10_eq_8_range",
             a318["collapse_bound"] == 15
             and all(census[10][L] == census[8][L] for L in range(16))
             and census[10][16] != census[8][16],
             "bound %r; equality L=0..15 measured; L=16 differs (%d vs %d)"
             % (a318["collapse_bound"], census[10][16], census[8][16]),
             ncmp=17)
    R.replay("A318.a318_census_double_ge16",
             all(census[10][L + 1] == 2 * census[10][L]
                 for L in range(16, 18)),
             "doubling measured at L=16,17", ncmp=2)
    R.replay("A318.a318_census_10_11..15",
             a318["census"] == {11: 1376, 12: 2576, 13: 5152,
                                14: 10304, 15: 20608},
             "parsed %r" % (sorted(a318["census"].items()),), ncmp=5)
    R.replay("A318.a318_width6_deficit_176",
             a318["deficit"] == 176
             and census[10][12] == 2 * census[10][11] - 176,
             "parsed deficit %r; measured %d = 2*%d - 176"
             % (a318["deficit"], census[10][12], census[10][11]), ncmp=2)
    R.replay("A318.a318_cutFree10_L16_first_cell",
             a318["prop"] == (10, 16, cut[(10, 16)]["A"]),
             "parsed %r vs route A" % (a318["prop"],))

    hits16 = cut[(10, 16)]["diag"]["hits"]
    w8_raw = 0
    w8_first = 0
    for bits in itertools.product((False, True), repeat=16):
        ev, od = ev_od(bits)
        r8 = (ev[:8], od[:8])
        if not match_at_literal(8, r8, r8, r8, r8):
            continue
        w8_raw += 1
        low = [(ev[:k], od[:k]) for k in (2, 4, 6)]
        if not any(match_at_literal(k, r, r, r, r) for k, r in zip((2, 4, 6), low)):
            w8_first += 1
    R.data["w8_16"] = w8_first
    R.data["w8_raw"] = w8_raw
    R.axis("WIDTH8_AT_16", w8_first == hits16.get(8, 0) == 1876,
           "width-8 matches at L=16: %d raw, %d first-hit after widths "
           "2/4/6 (route A histogram %d); census 8->10 difference %d"
           % (w8_raw, w8_first, hits16.get(8, 0),
              census[8][16] - census[10][16]))

    # ---------------- 2. ITEM verdicts 1 and 2 --------------------------
    R.item("ITEM1", "MATCH" if
           cut[(10, 16)]["A"] == cut[(10, 16)]["B"] == cut[(10, 16)]["C"]
           == cut[(10, 16)]["D"] == 39340
           and a316["pred"] == (10, 16, 39340)
           and a318["prop"] == (10, 16, 39340) else "MISMATCH",
           "|cutFree 10 16| = A/%d B/%d C/%d D/%d ; A316 %r ; A318 %r"
           % (cut[(10, 16)]["A"], cut[(10, 16)]["B"],
              cut[(10, 16)]["C"], cut[(10, 16)]["D"], a316["pred"],
              a318["prop"]))
    R.item("ITEM2", "MATCH" if
           cut[(8, 14)]["D"] == 10304
           and cut[(8, 14)]["A"] == cut[(8, 14)]["B"]
           == cut[(8, 14)]["C"] == 10304
           and a315["pred_rec"].get(14) == 10304 else "MISMATCH",
           "fourth route D = %d ; A/B/C = %d/%d/%d ; A315 predicts %r"
           % (cut[(8, 14)]["D"], cut[(8, 14)]["A"], cut[(8, 14)]["B"],
              cut[(8, 14)]["C"], a315["pred_rec"].get(14)))

    # ---------------- 3. family tables ----------------------------------
    ci105 = parse_case_tables(F_CI105)
    ci108 = parse_case_tables(F_CI108)
    ci103 = parse_case_tables(F_CI103)
    ci107 = parse_case_tables(F_CI107)
    pred90 = parse_pred90_counts()
    R.data["fam"] = {"105": ci105, "108": ci108, "103": ci103,
                     "107": ci107, "pred90": pred90}

    R.replay("CaseI105.k105 + clause defs",
             ci105["cuts"] == [(9, 2), (18, 3), (27, 4)]
             and ci105["band_defs"] == {0: 18, 1: 36, 2: 0, 3: 0}
             and ci105["counts"].get("ci105_band0_count_eq", (None,))[0] == 18
             and ci105["counts"].get("ci105_band1_count_eq", (None,))[0] == 36
             and ci105["counts"].get("caseI105_clause_count_eq",
                                     (None,))[0] == 54,
             "cuts %r defs %r" % (ci105["cuts"], ci105["band_defs"]),
             ncmp=6)
    R.replay("CaseI108.k108 + clause defs",
             ci108["cuts"] == [(11, 2), (22, 3), (33, 4)]
             and ci108["band_defs"] == {0: 22, 1: 44, 2: 0, 3: 0}
             and ci108["counts"].get("ci108_band0_count_eq", (None,))[0] == 22
             and ci108["counts"].get("ci108_band1_count_eq", (None,))[0] == 44
             and ci108["counts"].get("caseI108_clause_count_eq",
                                     (None,))[0] == 66,
             "cuts %r defs %r" % (ci108["cuts"], ci108["band_defs"]),
             ncmp=6)
    R.replay("CaseI103.k103 + clause defs",
             ci103["cuts"] == [(10, 2), (20, 3), (30, 4)]
             and ci103["band_defs"] == {0: 20, 1: 40, 2: 24, 3: 4},
             "cuts %r defs %r" % (ci103["cuts"], ci103["band_defs"]),
             ncmp=2)

    # replay the parsed clause predicates against the literal bodies
    cmp = 0
    replay_bad = []
    for tab, kname, mname in ((ci105, "k105", "m105"),
                              (ci108, "k108", "m108")):
        if not tab["cuts"] or not tab["mpar"]:
            replay_bad.append(("<parse>", kname, None))
            continue
        atoms = [parse_clause_atoms(cl, tab["cuts"], tab["mpar"])
                 for cl in tab["clauses"]]
        for at, cl in zip(atoms, tab["clauses"]):
            for t in range(4, 11):
                for L in range(0, 161):
                    a = clause_pred(at, t, L)
                    b = clause_direct(cl["body"], t, L, kname, mname,
                                      tab["cuts"], tab["mpar"])
                    cmp += 1
                    if a != b:
                        replay_bad.append((cl["name"], t, L, a, b))
                        break
                if replay_bad and replay_bad[-1][0] == cl["name"]:
                    break
    R.replay("CaseI105/108 clause bodies replayed",
             not replay_bad, "atoms 120, grid t=4..10, L=0..160: "
             "mismatches %r" % (replay_bad[:3],), ncmp=cmp)
    R.data["clause_cmp"] = cmp

    # inhabitated at t = 4 and t = 5 (parsed predicates, minimal L search)
    inh = {}
    for tag, tab in (("105", ci105), ("108", ci108)):
        atoms = [parse_clause_atoms(cl, tab["cuts"], tab["mpar"])
                 for cl in tab["clauses"]]
        n4 = n5 = 0
        for at in atoms:
            if any(clause_pred(at, 4, L) for L in range(0, 401)):
                n4 += 1
            if any(clause_pred(at, 5, L) for L in range(0, 401)):
                n5 += 1
        inh[tag] = (n4, n5, len(atoms))
    R.data["inh"] = inh
    tmin = {}
    for tag, tab in (("105", ci105), ("108", ci108)):
        atoms = [parse_clause_atoms(cl, tab["cuts"], tab["mpar"])
                 for cl in tab["clauses"]]
        vals = []
        for at in atoms:
            b = None
            for t in range(1, 41):
                if any(clause_pred(at, t, L) for L in range(0, 401)):
                    b = t
                    break
            vals.append(b)
        tmin[tag] = (max(vals) if vals else None,
                     len([v for v in vals if v == 1]),
                     len([v for v in vals if v == 3]))
    R.data["tmin"] = tmin
    R.axis("FAM_TMIN_PUBLISHED",
           tmin["105"][0] == 3 and tmin["108"][0] == 3,
           "least t with a published clause witness: fam18 max %r (t=1 %d, "
           "t=3 %d of 54), fam20 max %r (t=1 %d, t=3 %d of 66)"
           % (tmin["105"][0], tmin["105"][1], tmin["105"][2],
              tmin["108"][0], tmin["108"][1], tmin["108"][2]))
    R.axis("FAM_INHABITED",
           inh["105"] == (54, 54, 54) and inh["108"] == (66, 66, 66),
           "fam18 t=4 %d/%d, t=5 %d/%d ; fam20 t=4 %d/%d, t=5 %d/%d"
           % (inh["105"][0], inh["105"][2], inh["105"][1], inh["105"][2],
              inh["108"][0], inh["108"][2], inh["108"][1], inh["108"][2]))

    fam_rows = [
        (17, pred90[0], pred90[1], True, pred90[2], pred90[3]),
        (18, ci105["band_defs"][0], ci105["band_defs"][1], True, 0, 0),
        (19, ci103["band_defs"][0], ci103["band_defs"][1], True,
         ci103["band_defs"][2], ci103["band_defs"][3]),
        (20, ci108["band_defs"][0], ci108["band_defs"][1], True, 0, 0),
        (21, ci107["band_defs"][0], ci107["band_defs"][1], False,
         ci107["band_defs"][2], ci107["band_defs"][3]),
    ]
    R.data["fam_rows"] = fam_rows
    qs = [7, 8, 9, 10, 11]
    law = [law_status(qs[i], r[1], r[2], r[3])
           for i, r in enumerate(fam_rows)]
    R.data["law"] = law
    R.axis("FAM_LAW",
           all(law[i] == "HOLDS" for i in (0, 1, 2, 3))
           and law[4] == "UNDECIDED",
           "band0=2q+2 / band1=4q+4: " + " ; ".join(
               "fam%d q=%d %s" % (fam_rows[i][0], qs[i], law[i])
               for i in range(5)))
    R.replay("CaseI105/108 band-2/3 absence",
             ci105["band_defs"][2] == ci105["band_defs"][3] == 0
             and ci108["band_defs"][2] == ci108["band_defs"][3] == 0
             and not any("band2" in k or "band3" in k
                         for k in ci105["lists"])
             and not any("band2" in k or "band3" in k
                         for k in ci108["lists"]),
             "CaseI105 b2/b3 defs 0/0, lists %r ; CaseI108 b2/b3 defs 0/0"
             % (sorted(ci105["lists"]),), ncmp=4)
    R.replay("CaseI103 band-2/3 presence (sibling precedent)",
             ci103["band_defs"][2] == 24 and ci103["band_defs"][3] == 4
             and "band2Clauses" in ci103["lists"]
             and "band3Clauses" in ci103["lists"],
             "CaseI103 b2/b3 defs 24/4, list lengths %r"
             % ({k: len(v) for k, v in sorted(ci103["lists"].items())},),
             ncmp=4)

    b23_defined = (ci105["band_defs"][2] + ci105["band_defs"][3]
                   + ci108["band_defs"][2] + ci108["band_defs"][3]) > 0
    R.data["b23_defined"] = b23_defined
    R.item("ITEM3", "UNDECIDED" if not b23_defined else "MATCH",
           "BAND23_UNDEFINED_IN_SOURCE: CaseI105 b2/b3 = 0/0, CaseI108 "
           "b2/b3 = 0/0 (no def, no list, no count).  Sibling precedent "
           "CaseI103 q=9 has 24/4; not instantiated at q=8 or q=10.  "
           "band-0/1 law: %s"
           % (" ; ".join("fam%d %d+%d %s" % (r[0], r[1], r[2], law[i])
                         for i, r in enumerate(fam_rows))))

    # ---------------- 4. Round151 witness -------------------------------
    lang = slurp(F_LANG)
    left = parse_dir(lang, "Direction.left")
    right = parse_dir(lang, "Direction.right")
    turn_arm = parse_turn(lang)
    offsets = parse_move(lang)
    R.data["dyn"] = {"left": left, "right": right, "turn": turn_arm,
                     "move": offsets}

    hw_left = {"north": "west", "west": "south", "south": "east",
               "east": "north"}
    hw_right = {"north": "east", "east": "south", "south": "west",
                "west": "north"}
    hw_off = {"north": (0, 1), "east": (1, 0), "south": (0, -1),
              "west": (-1, 0)}
    twin_ok = (left == hw_left and right == hw_right and offsets == hw_off
               and turn_arm == ("left", "right"))
    R.axis("LANG_TWIN", twin_ok,
           "parsed left %r right %r move %r turn %r"
           % (left, right, offsets, turn_arm))
    R.replay("LangtonsAnt.turn + Direction.left/right + move",
             twin_ok, "parsed tables equal the hand-written twins on all "
             "2x4 and 3x4 inputs", ncmp=8 + 8 + 12)

    twob = parse_two_black(slurp(F_R92))
    tb = parse_tb_board(slurp(F_R120))
    R.replay("Round92.twoBlack + Round120.tbBoard",
             twob["cells"] == [(1, 0), (2, 0)]
             and twob["pos"] == (0, 0) and twob["dir"] == "north"
             and tb["target"] == "Round92.twoBlack",
             "twoBlack cells %r pos %r dir %r ; tbBoard -> %r"
             % (twob["cells"], twob["pos"], twob["dir"], tb["target"]),
             ncmp=3)

    ps, _colors = step_run(twob["cells"], offsets, {"left": left,
                                                    "right": right}, 13)
    R.data["tb_positions"] = ps
    quad = {N: rank_quad(ps, N) for N in (9, 10, 11, 12)}
    R.data["tb_quads"] = quad
    # literals vs set-based twins
    lit_set_bad = [(N) for N in range(0, 14)
                   if (V_lit(ps, N), E_lit(ps, N)) != (V_set(ps, N),
                                                       E_set(ps, N))]
    R.axis("RANK_LITERAL_VS_SET", not lit_set_bad,
           "literal filtered-range defs equal set cardinalities on tbBoard "
           "N=0..13")
    fe10 = first_edge_at(ps, 10)
    fl10 = fresh_land(ps, 10)
    R.data["fe10"], R.data["fl10"] = fe10, fl10

    w151 = parse_r151_witness(slurp(F_R151))
    R.data["w151"] = w151
    want = {
        ("rUsedUpTo", 10): 1, ("revisitCount", 10): 1,
        ("rUsedUpTo", 11): 1, ("revisitCount", 11): 1,
        ("VupTo", 10): 9, ("VupTo", 11): 10,
        ("EupTo", 10): 9, ("EupTo", 11): 10,
        ("firstEdgeAt", 10): True, ("freshLand", 10): True,
    }
    got = {
        ("rUsedUpTo", 10): quad[10][2], ("revisitCount", 10): quad[10][3],
        ("rUsedUpTo", 11): quad[11][2], ("revisitCount", 11): quad[11][3],
        ("VupTo", 10): quad[10][0], ("VupTo", 11): quad[11][0],
        ("EupTo", 10): quad[10][1], ("EupTo", 11): quad[11][1],
        ("firstEdgeAt", 10): fe10, ("freshLand", 10): fl10,
    }
    R.replay("Round151.r151_tbBoard_N10_N11_witness",
             w151 == want and got == want,
             "parsed %r ; recomputed %r"
             % (sorted(w151.items()), sorted(got.items())), ncmp=10)
    R.item("ITEM4", "MATCH" if (w151 == want and got == want) else "MISMATCH",
           "N=10 (V,E,r,revisit) = %r, N=11 = %r, firstEdgeAt 10 = %r, "
           "freshLand 10 = %r"
           % (quad[10], quad[11], fe10, fl10))

    # ---------------- 5. BP154 first passage ----------------------------
    bp154 = parse_bp154(slurp(F_BP154))
    bp148 = parse_bp148(slurp(F_BP148))
    R.data["bp154"], R.data["bp148"] = bp154, bp148
    F, fib = first_passage_table(12, 14)
    R.data["F"], R.data["fib"] = F, fib
    recbad = recurrence_violations(F, 11, 11)
    R.replay("BP154.bp154_prefixFirstPassage_succ",
             bp154["succ_ok"] and not recbad,
             "parsed statement %r ; violations n<=11,k<=11 %r"
             % (bp154["succ_ok"], recbad[:3]), ncmp=121)
    R.replay("BP154.bp154_firstReach + bp154_prefixFirstPassage",
             all(F[3][1] == 1 and F[4][2] == 2 and F[5][3] == 3
                 for _ in [0])
             and bp154["witness"] == {(3, 1): 1, (4, 2): 2, (5, 3): 3},
             "witnesses %r" % (sorted(bp154["witness"].items()),),
             ncmp=3)
    R.replay("BP148.bp148_voltageFiber",
             bp154["fiber_witness"] == fib[4][2] == 4
             and "(bp148_words n).countP" in bp154["prefix"]
             and "bp154_firstReach (bp148_extend l) n k" in bp154["prefix"]
             and "(bp148_words N).countP" in bp148["fiber"]
             and "bp143_Q (bp148_extend l) N = q" in bp148["fiber"]
             and "false :: l" in bp148["words"],
             "fiber(4,2) = %d (parsed witness %r); prefix/fiber/words "
             "definitions re-read"
             % (fib[4][2], bp154["fiber_witness"]), ncmp=2)

    ratio_cells = []
    ratio_fail = []
    ratio_zero = []
    for n in range(0, 11):
        for k in range(1, 11):
            f = F[n][k]
            fi = fib[n][k]
            lhs, rhs = n * f, k * fi
            if lhs == rhs:
                if lhs == 0:
                    ratio_zero.append((n, k))
                else:
                    ratio_cells.append((n, k, f, fi))
            else:
                ratio_fail.append((n, k, f, fi, lhs, rhs))
    R.data["ratio_cells"] = ratio_cells
    R.data["ratio_fail"] = ratio_fail
    R.data["ratio_zero"] = ratio_zero
    R.axis("BP154_RECURRENCE", not recbad,
           "F(n+1,k+1) = F(n,k) + F(n,k+2) for n <= 11, k <= 11: "
           "%d violations" % len(recbad))
    R.axis("BP154_RATIO",
           not ratio_fail and len(ratio_cells) >= 20,
           "n*F = k*fiber on %d nonzero cells and %d both-zero cells for "
           "n <= 10, k = 1..10 ; failures %r"
           % (len(ratio_cells), len(ratio_zero), ratio_fail[:4]))
    R.item("ITEM5", "MATCH" if not recbad and not ratio_fail else "MISMATCH",
           "recurrence violations %d for n<=11,k<=11 ; ratio equality on "
           "%d nonzero cells, failures %d ; witnesses F(3,1)=%d F(4,2)=%d "
           "F(5,3)=%d fiber(4,2)=%d"
           % (len(recbad), len(ratio_cells), len(ratio_fail), F[3][1],
              F[4][2], F[5][3], fib[4][2]))

    # ---------------- 6. A314 provenance --------------------------------
    a314 = parse_a314_provenance()
    R.data["a314"] = a314
    R.replay("A314.a314_cutFree8_L13 + gate log",
             a314["numeral"] == (8, 13, 5152)
             and a314["gate_rows"] == 26
             and a314["gate_sorry"] == 0 and a314["gate_reduce"] == 0
             and cut[(8, 13)]["A"] == cut[(8, 13)]["B"]
             == cut[(8, 13)]["C"] == cut[(8, 13)]["D"] == 5152,
             "md5 %s numeral %r gate_rows %r sorry %r ofReduceBool %r ; "
             "routes A/B/C/D = %d/%d/%d/%d"
             % (a314["md5"], a314["numeral"], a314["gate_rows"],
                a314["gate_sorry"], a314["gate_reduce"],
                cut[(8, 13)]["A"], cut[(8, 13)]["B"], cut[(8, 13)]["C"],
                cut[(8, 13)]["D"]), ncmp=5)
    R.item("ITEM6", "MATCH" if
           a314["numeral"] == (8, 13, 5152) and a314["gate_rows"] == 26
           and a314["gate_sorry"] == 0 and a314["gate_reduce"] == 0
           and cut[(8, 13)]["A"] == cut[(8, 13)]["B"]
           == cut[(8, 13)]["C"] == cut[(8, 13)]["D"] == 5152
           else "MISMATCH",
           "citation changed to INDEPENDENT PATH CONFIRMATION; repaired "
           "A314 md5 %s, gate %r/26 rows, 5152 reconfirmed on A/B/C/D"
           % (a314["md5"], a314["gate_rows"]))

    # ---------------- 7. positive / negative controls -------------------
    R.positive("A316's 39340 is obtained on four routes A/B/C/D",
               cut[(10, 16)]["A"] == cut[(10, 16)]["B"]
               == cut[(10, 16)]["C"] == cut[(10, 16)]["D"] == 39340,
               "/".join(str(cut[(10, 16)][r]) for r in "ABCD"))
    R.positive("|cutFree 8 14| = 10304 incl. the new fourth route",
               cut[(8, 14)]["D"] == 10304
               and len({cut[(8, 14)][r] for r in "ABCD"}) == 1,
               "/".join(str(cut[(8, 14)][r]) for r in "ABCD"))
    R.positive("the n = 5 control |cutFree 5 12| = 2752 on all four routes",
               {cut[(5, 12)][r] for r in "ABCD"} == {2752},
               "/".join(str(cut[(5, 12)][r]) for r in "ABCD"))
    R.positive("A315's parsed recurrence reproduces the n = 8 census L=0..14 "
               "with corrections 4,20,176 at L=3,7,11",
               not rec_bad and not deficit_bad
               and [(L, deficits[L]) for L in range(14) if deficits[L]]
               == [(3, 4), (7, 20), (11, 176)],
               "nonzero deficits %r"
               % ([(L, deficits[L]) for L in range(14) if deficits[L]],))
    R.positive("census(10,L) = census(8,L) for every L <= 15 and the "
               "width-8 gate kills exactly 1876 words at L = 16",
               all(census[10][L] == census[8][L] for L in range(16))
               and census[8][16] - census[10][16] == 1876
               and w8_first == 1876,
               "%d - %d = 1876 ; first-hit width-8 words %d (raw matches %d)"
               % (census[8][16], census[10][16], w8_first, w8_raw))
    R.positive("tbBoard at N=10 is (9,9,1,1) and at N=11 is (10,10,1,1), "
               "with step 10 both a first edge and a fresh landing",
               quad[10] == (9, 9, 1, 1) and quad[11] == (10, 10, 1, 1)
               and fe10 and fl10,
               "N=10 %r N=11 %r firstEdge %r freshLand %r"
               % (quad[10], quad[11], fe10, fl10))
    r89 = parse_r89_blank(slurp(F_R89))
    psb, _ = step_run([], offsets, {"left": left, "right": right}, 16)
    bad89 = [(N, r89[N], rank_quad(psb, N)) for N in sorted(r89)
             if r89[N] != rank_quad(psb, N)]
    R.replay("Round89.blank_profile_0..16", len(r89) == 17 and not bad89,
             "17 kernel numerals vs parsed dynamics, mismatches %r"
             % (bad89[:3],), ncmp=len(r89))
    R.positive("the parsed dynamics reproduces Round89's blank profile "
               "table (17/17 points)", len(r89) == 17 and not bad89,
               "mismatches %r" % (bad89[:3],))
    R.positive("BP154's recurrence has 0 violations for n <= 11, k <= 11",
               not recbad and len(recbad) == 0, "%d violations"
               % len(recbad))
    R.positive("BP154's reflection ratio n*F = k*fiber holds on every "
               "n <= 10 cell with nonzero product",
               not ratio_fail and len(ratio_cells) == 30,
               "%d nonzero cells, %d both-zero, %d failures"
               % (len(ratio_cells), len(ratio_zero), len(ratio_fail)))
    R.positive("family-18/20 band-0/1 counts are 18+36 and 22+44 (law "
               "holds for q=7,8,9,10; q=11 prefix is UNDECIDED)",
               ci105["band_defs"][0] == 18 and ci105["band_defs"][1] == 36
               and ci108["band_defs"][0] == 22 and ci108["band_defs"][1] == 44
               and law[:4] == ["HOLDS"] * 4 and law[4] == "UNDECIDED",
               "fam18 %d+%d fam20 %d+%d law %r"
               % (ci105["band_defs"][0], ci105["band_defs"][1],
                  ci108["band_defs"][0], ci108["band_defs"][1], law))
    R.positive("Round 40's published-slice TMIN = 3 is reproduced: no "
               "published band-0/1 clause requires t = 5",
               R.data["tmin"]["105"][0] == 3
               and R.data["tmin"]["108"][0] == 3,
               "fam18 max %r, fam20 max %r"
               % (R.data["tmin"]["105"][0], R.data["tmin"]["108"][0]))
    R.positive("A314's repaired file records 5152 and its round-41 gate has "
               "26/26 rows with no sorryAx / ofReduceBool",
               a314["numeral"] == (8, 13, 5152) and a314["gate_rows"] == 26
               and a314["gate_sorry"] == 0 and a314["gate_reduce"] == 0,
               "md5 %s rows %r" % (a314["md5"], a314["gate_rows"]))
    R.positive("the parsed turn/move tables coincide with the hand twins on "
               "all 2x4 and 3x4 inputs",
               twin_ok, "left/right/move parsed")

    # negatives (each one a load-bearing failure that the audit must see)
    R.negative("39340 is NOT the n=8 census 41216 at L=16: the width-8 gate "
               "is load-bearing", cut[(10, 16)]["A"] != census[8][16],
               "%d vs %d" % (cut[(10, 16)]["A"], census[8][16]))
    R.negative("the 15 -> 16 step does not double: 39340 != 2*20608",
               cut[(10, 16)]["A"] != 2 * census[10][15],
               "%d vs %d" % (cut[(10, 16)]["A"], 2 * census[10][15]))
    R.negative("|cutFree 8 14| = 10304 is not the n=5 value 11008",
               cut[(8, 14)]["A"] != census[5][14],
               "%d vs %d" % (cut[(8, 14)]["A"], census[5][14]))
    ev_only = 0
    for bits in itertools.product((False, True), repeat=16):
        ev, od = ev_od(bits)
        if all(2 * sum(1 for b in ev[:k] if b) != k
               for k in live_widths(10, 16)):
            ev_only += 1
    R.negative("dropping the od half of the criterion changes the count "
               "(the od half is load-bearing)", ev_only != 39340,
               "%d vs 39340" % ev_only)
    R.negative("F(4,2) = 2 is strictly below fiber(4,2) = 4, so BP154's "
               "containment is not equality",
               F[4][2] == 2 and fib[4][2] == 4 and F[4][2] != fib[4][2])
    R.negative("wrong-parity first passage is empty: F(5,2) = 0",
               F[5][2] == 0, str(F[5][2]))
    R.negative("family 18 has no band-2 definition, so the law's 2q+2 = 18 "
               "cannot be read off this file",
               ci105["band_defs"][2] == 0
               and ci105["band_defs"][2] != 2 * 8 + 2,
               "b2 = %d, 2q+2 = 18" % ci105["band_defs"][2])
    R.negative("family 18 has no band-3 definition, so 4q+4 = 36 cannot be "
               "read off this file",
               ci105["band_defs"][3] == 0
               and ci105["band_defs"][3] != 4 * 8 + 4,
               "b3 = %d, 4q+4 = 36" % ci105["band_defs"][3])
    R.negative("tbBoard at N=11 has revisitCount 1, not the corridor "
               "pattern's 2", quad[11][3] == 1 and quad[11][3] != 2,
               "revisitCount %d" % quad[11][3])
    R.negative("the A318 collapse fails at L=16 (41216 != 39340)",
               census[10][16] != census[8][16],
               "%d vs %d" % (census[10][16], census[8][16]))
    R.negative("odd widths never match at (10,16): 0 odd hits over 65536 "
               "words, so odd width is not a hidden contributor",
               cut[(10, 16)]["diag"]["odd_hits"] == 0,
               "odd hits %d" % cut[(10, 16)]["diag"]["odd_hits"])
    R.negative("a one-cell mutation of twoBlack changes the parsed board "
               "(2,0) -> (3,0) and is caught",
               parse_two_black(slurp(F_R92).replace(
                   "q = (1, 0) ∨ q = (2, 0)",
                   "q = (1, 0) ∨ q = (3, 0)"))["cells"]
               != [(1, 0), (2, 0)])

    # ---------------- 8. mutation ledger --------------------------------
    txt315 = slurp(F_A315)

    def a315_mut(old, new):
        if txt315.count(old) != 1:
            return [("<pattern not unique>",)]
        try:
            p = parse_a315(txt315.replace(old, new, 1))
        except ReadError:
            return [("<parse error>",)]
        v = a315_values(p, 14)
        return [(L, v[L], census[8][L]) for L in range(15)
                if v[L] != census[8][L]]

    R.mutation("A315_MUT_ELSE", bool(a315_mut("then 176 else 0",
                                              "then 176 else 1")),
               "correction trailing else 0 -> 1")
    R.mutation("A315_MUT_CORR11", bool(a315_mut("then 176 else",
                                                "then 177 else")),
               "correction at L=11 176 -> 177")
    R.mutation("A315_MUT_BASE", bool(a315_mut("| 0 => 1", "| 0 => 2")),
               "recurrence base 1 -> 2")
    R.mutation("A315_MUT_COEF", bool(a315_mut("| L + 1 => 2 * a315_rec L",
                                              "| L + 1 => 3 * a315_rec L")),
               "recurrence coefficient 2 -> 3")
    R.mutation("A316_MUT_PRED",
               parse_a316(slurp(F_A316).replace("length = 39340",
                                                "length = 39341"))["pred"][2]
               != cut[(10, 16)]["A"],
               "A316 recorded 39340 -> 39341 no longer matches route A")
    mut318 = slurp(F_A318).replace(
        "theorem a318_cutFreeList_10_eq_8_range (L : Nat) (hL : L ≤ 15)",
        "theorem a318_cutFreeList_10_eq_8_range (L : Nat) (hL : L ≤ 16)")
    R.mutation("A318_MUT_BOUND",
               parse_a318(mut318)["collapse_bound"] != 15
               and census[10][16] != census[8][16],
               "collapse bound 15 -> 16 would claim equality at the L=16 "
               "cell where it fails")
    R.mutation("LANG_MUT_TURN",
               not (parse_turn(slurp(F_LANG).replace(
                   "if black then d.left else d.right",
                   "if black then d.right else d.left", 1))
                    == ("left", "right")),
               "turn black/white branches exchanged")
    R.mutation("LANG_MUT_MOVE",
               parse_move(slurp(F_LANG).replace(
                   "| .north => (p.1, p.2 + 1)",
                   "| .north => (p.1, p.2 - 1)", 1)) != hw_off,
               "move north arm p.2 + 1 -> p.2 - 1")
    a_rev, b_rev = ((0, 0), (1, 0)), ((1, 0), (0, 0))
    mutant_same_edge = lambda a, b: a == b  # symmetry dropped
    R.mutation("LANG_MUT_SAMEEDGE",
               same_edge(a_rev, b_rev) and not mutant_same_edge(a_rev, b_rev),
               "SameEdge symmetry (reverse arc no longer identified)")
    mut_tb = parse_two_black(slurp(F_R92).replace(
        "q = (1, 0) ∨ q = (2, 0)", "q = (1, 0) ∨ q = (3, 0)"))
    R.mutation("LANG_MUT_BOARD",
               mut_tb["cells"] != twob["cells"]
               or rank_quad(step_run(mut_tb["cells"], offsets,
                                     {"left": left, "right": right}, 11)[0],
                            11) != quad[11],
               "twoBlack second cell (2,0) -> (3,0)")

    # BP154 semantic mutation: reverse the first-passage inequality
    def F_ge(nmax, kmax):
        Fm = [[0] * (kmax + 1) for _ in range(nmax + 1)]
        for n in range(nmax + 1):
            for bits in itertools.product((False, True), repeat=n):
                qs = q_from_word(bits)
                q = qs[-1]
                for k in range(kmax + 1):
                    if q == k and all(qs[j] >= k for j in range(n)):
                        Fm[n][k] += 1
        return Fm
    Fge = F_ge(12, 14)
    R.mutation("BP154_MUT_GE",
               bool(recurrence_violations(Fge, 11, 11)),
               "first-passage inequality reversed (< -> >=) -> recurrence "
               "has %d violations"
               % len(recurrence_violations(Fge, 11, 11)))
    wrong_rhs = [(n, k) for n in range(11) for k in range(11)
                 if F[n + 1][k + 1] != F[n][k] + F[n][k + 1]]
    R.mutation("BP154_MUT_RHS_DATA", bool(wrong_rhs),
               "wrong RHS F(n,k)+F(n,k+1): %d failing cells"
               % len(wrong_rhs))
    bp_mut = parse_bp154(slurp(F_BP154).replace(
        "bp154_prefixFirstPassage n (k + 2)",
        "bp154_prefixFirstPassage n (k + 1)"))
    R.mutation("BP154_MUT_RHS", not bp_mut["succ_ok"],
               "parsed recurrence RHS k+2 -> k+1 is not the theorem text")

    # family mutations
    R.mutation("FAM_MUT_B0",
               law_status(8, ci105["band_defs"][0] - 1,
                          ci105["band_defs"][1], True) == "FAILS",
               "family 18 band-0 18 -> 17")
    R.mutation("FAM_MUT_B1",
               law_status(10, ci108["band_defs"][0],
                          ci108["band_defs"][1] + 1, True) == "FAILS",
               "family 20 band-1 44 -> 45")
    R.mutation("FAM_MUT_Q",
               law_status(9, ci105["band_defs"][0],
                          ci105["band_defs"][1], True) == "FAILS",
               "family 18 q 8 -> 9")
    R.mutation("FAM_MUT_PREFIX_AS_TABLE",
               law_status(11, ci107["band_defs"][0],
                          ci107["band_defs"][1], True) == "FAILS",
               "family 21 12-clause prefix relabelled a complete table")

    # ---------------- 9. notes ------------------------------------------
    R.note("ITEM3 is a NEGATIVE result for the two named files: CaseI105 "
           "(fam18 q=8) and CaseI108 (fam20 q=10) carry ZERO band-2 and "
           "ZERO band-3 clause definitions, zero band-2/3 clause lists and "
           "no band-2/3 count theorem.  The band PARTITION k105/k108 does "
           "have four bands (cuts L <= 9t-2, 18t-3, 27t-4); what is absent "
           "is any CLAUSE CONTENT in bands 2/3.  BAND23_UNDEFINED_IN_SOURCE.")
    R.note("Sibling precedent, reported so that the blocker is scoped "
           "honestly: CaseI103 (fam19 q=9) DOES carry 24 band-2 and 4 "
           "band-3 clause defs (E_b2 10, N_b2 10, W_b2 1, S_b2 3; E_b3 2, "
           "N_b3 2), and CaseI90's fam17 pred90 has 20 band-2 and 4 band-3 "
           "disjuncts.  So the generating CONCEPT exists in the family-19/"
           "family-17 files; it is simply not instantiated at q=8 or q=10.  "
           "No law for b2/b3 is claimed from two datapoints.")
    R.note("ITEM6: round 39's F9 row `|cutFree 8 13|` cited `A314` as a "
           "concurrently landed kernel theorem that 'agrees'.  At that time "
           "A314 was REJECTED (it did not compile), so that citation was "
           "not an independent confirmation.  The correct citation now is "
           "INDEPENDENT PATH CONFIRMATION: 5152 is recomputed here on four "
           "code-disjoint external routes (A/B/C/D), and A314 is separately "
           "a repaired, gating artefact recording the same numeral.  This "
           "is a provenance correction to F9_ROUND39.md; it does not change "
           "any numeral.")
    R.note("BP154 ratio note: for k >= 1, every n <= 10 cell either has "
           "n*F = k*fiber with both sides nonzero (%d cells) or has both "
           "sides 0 (%d cells, wrong parity / k > n).  The k = 0 column is "
           "excluded because the ratio is 0/0; F(n,0) = 0 for n >= 1 and "
           "F(0,0) = 1, which is exactly the literal firstReach definition "
           "(the range-n quantifier includes j = 0)."
           % (len(ratio_cells), len(ratio_zero)))
    R.note("Two `--all` runs are byte-identical; the script reads only "
           "source TEXT, never a `.olean`, and never runs Lean.")

    # ---------------- 10. axes, controls pass ---------------------------
    return R


# ---------------------------------------------------------------------------
# 8. Reports
# ---------------------------------------------------------------------------

def axis_lines(R):
    return ["AXES %d/%d %s" % (len([1 for _, ok, _ in R.axes if ok]),
                               len(R.axes),
                               "MATCH" if R.axes_ok() else "FAIL")]


def verdict_lines(R):
    L = []
    for name, verdict, detail in R.items:
        L.append("%s: %s -- %s" % (name, verdict, detail))
    return L


def counts_line(R):
    p = len([1 for _, ok, _ in R.pos if ok])
    n = len([1 for _, ok, _ in R.neg if ok])
    return ("SELFTEST_PASS=%d/%d (positive %d/%d, negative %d/%d)"
            % (p + n, len(R.pos) + len(R.neg), p, len(R.pos), n, len(R.neg)))


def replay_line(R):
    ok = len([1 for _, ok, _, _ in R.atoms if ok])
    cmp = sum(nc for _, ok, _, nc in R.atoms if ok)
    return ("SOURCE_REPLAY=%s (atoms %d/%d, comparisons %d)"
            % ("MATCH" if ok == len(R.atoms) else "FAIL", ok, len(R.atoms),
               cmp))


def caught_line(R):
    c = len([1 for _, ok, _ in R.mut if ok])
    return "CAUGHT=%d/%d" % (c, len(R.mut))


def report_verdicts(R):
    L = []
    L += verdict_lines(R)
    L.append("A/B/C=MATCH" if all(
        cut_ok for cut_ok in [R.data["cut"][p]["A"] == R.data["cut"][p]["B"]
                              == R.data["cut"][p]["C"] for p in CUT_POINTS])
        else "A/B/C=FAIL")
    L.append(replay_line(R))
    L.append(counts_line(R))
    L.append(caught_line(R))
    L.append("DISAGREEMENT_COUNT=%d" % R.disagreement_count())
    L.append("TIER: EVIDENCE — external exact computation, not a theorem")
    return L


def report_all(R):
    L = []
    L.append("== fam_census_round41.py -- Round 41, lane F9 -- "
             "TIER: EVIDENCE (external exact computation, NOT a theorem) ==")
    L.append("")
    L.append("--- inputs (opened as TEXT ONLY; md5 is a change detector) ---")
    for rel, m5, nl in R.inputs:
        L.append("  %-60s %s %5d lines" % (rel, m5, nl))
    L.append("")
    L.append("--- 0. six adjudications ---")
    L += verdict_lines(R)
    L.append("")
    L.append("--- 1. |cutFree 10 16| = 39340: routes A/B/C (+D) ---")
    L.append("  n   L      A(word)   B(colDP)   C(IE)   D(profile)  "
             "A316 pred    A318 prop")
    for n, Lw in CUT_POINTS:
        c = R.data["cut"][(n, Lw)]
        extra = ""
        if (n, Lw) == (10, 16):
            extra = "   %-10r %r" % (R.data["a316"]["pred"],
                                     R.data["a318"]["prop"])
        L.append("  %2d %3d   %7d   %8d  %6d   %8d%s"
                 % (n, Lw, c["A"], c["B"], c["C"], c["D"], extra))
    L.append("  A315 parsed corrections %r, base %r, coef %r, else %r"
             % (R.data["a315"]["pairs"], R.data["a315"]["base"],
                R.data["a315"]["coef"], R.data["a315"]["else"]))
    L.append("  A315 predicted 13/14 = %r/%r ; census 13/14 = %d/%d"
             % (R.data["a315"]["pred_rec"].get(13),
                R.data["a315"]["pred_rec"].get(14),
                R.data["census"][8][13], R.data["census"][8][14]))
    L.append("  A318 collapse bound = %r ; census(10,L)=census(8,L) for "
             "L = 0..15 ; at L=16 %d vs %d"
             % (R.data["a318"]["collapse_bound"],
                R.data["census"][10][16], R.data["census"][8][16]))
    L.append("  width-8: %d raw matches at L=16, of which %d are first "
             "hits after widths 2/4/6 (the 1876-word deficit)"
             % (R.data["w8_raw"], R.data["w8_16"]))
    L.append("")
    L.append("--- 2. |cutFree 8 14| by the fourth route (profile join) ---")
    c = R.data["cut"][(8, 14)]
    L.append("  A/B/C/D = %d/%d/%d/%d   (A315 predicts %r)"
             % (c["A"], c["B"], c["C"], c["D"],
                R.data["a315"]["pred_rec"].get(14)))
    L.append("  route D enumerates each parity half separately, groups by "
             "the cumulative-count profile and joins; it shares no code "
             "with A/B/C and calls no round-40 function.")
    L.append("")
    L.append("--- 3. family 18/20 bands 2/3 (parsed) ---")
    for tag, fam, q in (("105", 18, 8), ("108", 20, 10)):
        t = R.data["fam"][tag]
        L.append("  CaseI%s fam%d q=%d: defs b0/b1/b2/b3 = %d/%d/%d/%d ; "
                 "lists %r ; b2/b3 tokens in file = %d/%d"
                 % (tag, fam, q, t["band_defs"][0], t["band_defs"][1],
                    t["band_defs"][2], t["band_defs"][3],
                    sorted(t["lists"]), t["b2tokens"], t["b3tokens"]))
    t = R.data["fam"]["103"]
    L.append("  CaseI103 fam19 q=9 (sibling): defs b0/b1/b2/b3 = "
             "%d/%d/%d/%d ; band2Clauses %d entries, band3Clauses %d entries"
             % (t["band_defs"][0], t["band_defs"][1], t["band_defs"][2],
                t["band_defs"][3], len(t["lists"].get("band2Clauses", [])),
                len(t["lists"].get("band3Clauses", []))))
    L.append("  BAND23_UNDEFINED_IN_SOURCE (CaseI105/CaseI108) ; "
             "sibling CaseI103 has 24+4, so the concept exists but is not "
             "instantiated at q=8/q=10")
    L.append("  band-0/1 law: " + " ; ".join(
        "fam%d %d+%d %s" % (r[0], r[1], r[2], R.data["law"][i])
        for i, r in enumerate(R.data["fam_rows"])))
    L.append("  clause replay: %d (clause,t,L) comparisons, t=4..10, "
             "L=0..160" % R.data["clause_cmp"])
    L.append("  inhabited at t=4 and t=5: fam18 %r, fam20 %r"
             % (R.data["inh"]["105"], R.data["inh"]["108"]))
    L.append("  published-slice least-t map: fam18 max t = %r (t=1: %d, "
             "t=3: %d of 54), fam20 max t = %r (t=1: %d, t=3: %d of 66)"
             % (R.data["tmin"]["105"][0], R.data["tmin"]["105"][1],
                R.data["tmin"]["105"][2], R.data["tmin"]["108"][0],
                R.data["tmin"]["108"][1], R.data["tmin"]["108"][2]))
    L.append("")
    L.append("--- 4. Round151 witness on tbBoard ---")
    for N in (10, 11):
        L.append("  N=%2d  (V,E,rUsedUpTo,revisitCount) = %r"
                 % (N, R.data["tb_quads"][N]))
    L.append("  firstEdgeAt 10 = %r ; freshLand 10 = %r ; parsed theorem "
             "conjuncts = %r"
             % (R.data["fe10"], R.data["fl10"],
                sorted(R.data["w151"].items())))
    L.append("")
    L.append("--- 5. BP154 first passage, n <= 11 / k <= 11 ---")
    F = R.data["F"]
    L.append("  F(n,k) rows n = 0..11, k = 0..11:")
    for n in range(0, 12):
        L.append("    n=%2d  %s" % (n, " ".join("%4d" % F[n][k]
                                               for k in range(0, 12))))
    L.append("  recurrence violations: %d"
             % len(recurrence_violations(F, 11, 11)))
    L.append("  ratio n*F = k*fiber, n <= 10, k = 1..10: %d nonzero "
             "equal cells, %d both-zero cells, %d failures"
             % (len(R.data["ratio_cells"]), len(R.data["ratio_zero"]),
                len(R.data["ratio_fail"])))
    L.append("  equal nonzero cells (n,k,F,fiber):")
    cells = R.data["ratio_cells"]
    for i in range(0, len(cells), 6):
        L.append("    " + "  ".join("%r" % (c,) for c in cells[i:i + 6]))
    L.append("  failures: %r" % (R.data["ratio_fail"],))
    L.append("")
    L.append("--- 6. A314 provenance ---")
    a = R.data["a314"]
    L.append("  repaired A314 md5 = %s ; theorem numeral = %r"
             % (a["md5"], a["numeral"]))
    L.append("  round-41 gate log rows = %r (26/26), sorryAx = %r, "
             "ofReduceBool = %r" % (a["gate_rows"], a["gate_sorry"],
                                    a["gate_reduce"]))
    L.append("  citation: INDEPENDENT PATH CONFIRMATION (A/B/C/D = "
             "5152), not 'kernel theorem agrees'.  See PROVENANCE note.")
    L.append("")
    L.append("--- 7. notes ---")
    for s in R.notes:
        L.append("  " + s)
    L.append("")
    L.append("--- 8. controls ---")
    p = len([1 for _, ok, _ in R.pos if ok])
    n = len([1 for _, ok, _ in R.neg if ok])
    c = len([1 for _, ok, _ in R.mut if ok])
    L.append("  positive %d/%d" % (p, len(R.pos)))
    for label, ok, detail in R.pos:
        L.append("  %s  %s%s" % ("PASS" if ok else "FAIL", label,
                                 ("   [" + detail + "]") if detail else ""))
    L.append("  negative %d/%d" % (n, len(R.neg)))
    for label, ok, detail in R.neg:
        L.append("  %s  %s%s" % ("PASS" if ok else "FAIL", label,
                                 ("   [" + detail + "]") if detail else ""))
    okr = len([1 for _, ok, _, _ in R.atoms if ok])
    L.append("  replay atoms %d/%d" % (okr, len(R.atoms)))
    for name, ok, detail, nc in R.atoms:
        L.append("  %s  %-46s %s" % ("PASS" if ok else "FAIL", name, detail))
    L.append("  mutations %d/%d" % (c, len(R.mut)))
    for name, ok, detail in R.mut:
        L.append("  %s  %-32s %s" % ("CAUGHT" if ok else "MISSED", name,
                                     detail))
    L.append("  AXES %d/%d %s" % (len([1 for _, ok, _ in R.axes if ok]),
                                  len(R.axes),
                                  "MATCH" if R.axes_ok() else "FAIL"))
    for name, ok, detail in R.axes:
        L.append("  %s  %-28s %s" % ("MATCH" if ok else "FAIL", name, detail))
    L.append("")
    L.append("--- 9. verdict block ---")
    L += report_verdicts(R)
    return "\n".join(L) + "\n"


def report_quiet(R):
    L = []
    L.append("fam_census_round41 -- Round 41 lane F9 -- verdicts only")
    L += verdict_lines(R)
    L.append("A/B/C=MATCH" if all(
        R.data["cut"][p]["A"] == R.data["cut"][p]["B"]
        == R.data["cut"][p]["C"] for p in CUT_POINTS) else "A/B/C=FAIL")
    L.append(replay_line(R))
    L.append(counts_line(R))
    L.append(caught_line(R))
    L.append("DISAGREEMENT_COUNT=%d" % R.disagreement_count())
    L.append("TIER: EVIDENCE — external exact computation, not a theorem")
    return "\n".join(L) + "\n"


def report_selftest(R):
    L = []
    L.append("fam_census_round41 -- Round 41 lane F9 -- controls only")
    p = len([1 for _, ok, _ in R.pos if ok])
    n = len([1 for _, ok, _ in R.neg if ok])
    L.append("  positive controls:")
    for label, ok, detail in R.pos:
        L.append("  %s  %s%s" % ("PASS" if ok else "FAIL", label,
                                 ("   [" + detail + "]") if detail else ""))
    L.append("  negative controls:")
    for label, ok, detail in R.neg:
        L.append("  %s  %s%s" % ("PASS" if ok else "FAIL", label,
                                 ("   [" + detail + "]") if detail else ""))
    L.append("  mutation ledger:")
    c = len([1 for _, ok, _ in R.mut if ok])
    for name, ok, detail in R.mut:
        L.append("  %s  %-32s %s" % ("CAUGHT" if ok else "MISSED", name,
                                     detail))
    L.append("  source replay:")
    okr = len([1 for _, ok, _, _ in R.atoms if ok])
    for name, ok, detail, nc in R.atoms:
        L.append("  %s  %-46s %s" % ("PASS" if ok else "FAIL", name, detail))
    L.append("  axes:")
    for name, ok, detail in R.axes:
        L.append("  %s  %-28s %s" % ("MATCH" if ok else "FAIL", name, detail))
    L.append(replay_line(R))
    L.append(counts_line(R))
    L.append(caught_line(R))
    L.append("DISAGREEMENT_COUNT=%d" % R.disagreement_count())
    L.append("TIER: EVIDENCE — external exact computation, not a theorem")
    return "\n".join(L) + "\n"


def report_summary(R):
    L = []
    L.append("fam_census_round41 -- Round 41 lane F9 -- summary")
    L += verdict_lines(R)
    L.append("A/B/C=MATCH" if all(
        R.data["cut"][p]["A"] == R.data["cut"][p]["B"]
        == R.data["cut"][p]["C"] for p in CUT_POINTS) else "A/B/C=FAIL")
    L.append(replay_line(R))
    L.append(counts_line(R))
    L.append(caught_line(R))
    L.append("AXES=%d/%d %s" % (len([1 for _, ok, _ in R.axes if ok]),
                                len(R.axes),
                                "MATCH" if R.axes_ok() else "FAIL"))
    L.append("DISAGREEMENT_COUNT=%d" % R.disagreement_count())
    L.append("TIER: EVIDENCE — external exact computation, not a theorem")
    return "\n".join(L) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args(argv)
    R = build()
    if args.all:
        sys.stdout.write(report_all(R))
    elif args.selftest:
        sys.stdout.write(report_selftest(R))
    elif args.quiet:
        sys.stdout.write(report_quiet(R))
    else:
        sys.stdout.write(report_summary(R))
    return 0 if (R.axes_ok() and R.controls_ok()
                 and R.disagreement_count() == 0) else 1


if __name__ == "__main__":
    sys.exit(main())
