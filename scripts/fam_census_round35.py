#!/usr/bin/env python3
r"""fam_census_round35.py -- Round 35, lane F9: exact-arithmetic census.

TIER: EVIDENCE -- external exact computation, NOT a theorem.

    Nothing produced here is a Lean theorem, nothing here enters the trust
    base, no `.lean` file is compiled, imported, modified or invoked, and no
    `.olean` is read.  This file opens source files for READING only (its own
    output is on stdout; the gate wrapper, not this file, redirects it).  Every
    number below is a measurement of either the literal source TEXT or an
    independently written exact-integer recomputation; none of it is a proof,
    and none of it is evidence about the Lean kernel -- only about what the
    source says and about what the defining equations compute.

WHAT ROUND 35 ADDS (three commissioned axes + one recomputation)

    1. THE ARITHMETIC CORE OF THE A306 REFUTATION, INDEPENDENTLY RECHECKED.
       `a296_cutFreeCountingObligation` (A296CutFreeSurvivorType.lean) is

           exists a b : Nat, b > 0 and a < 2*b
                            and forall n L, |cutFree n L| * b^L <= a^L

       i.e. the rational-rate form of `C < 2`.  This lane recomputes
       `|cutFree 5 L|` exactly for `L = 0..40` and then decides, with exact
       `int` arithmetic (no float anywhere in any decision), for every reduced
       rational `a/b` in `(0, 2)` with `b <= 12`:  the sign of
       `|cutFree 5 L| * b^L - a^L`, and the EARLIEST `L` at which it turns
       positive.  Two horizons are reported: the commissioned `L in [8, 40]`
       and the full `L in [0, 40]`.  The `C = 2` boundary is recomputed too:
       the claim that nothing breaks there is MEASURED, not assumed.

    2. A FOURTH, INDEPENDENT ROUTE TO THE `cutFree` CLOSED FORM.
       The transport, the block vocabulary and the four-equation `MatchAt` are
       transcribed from A219Parity/A243/A296/A232 source text and evaluated in
       three mutually disjoint ways:  (r1) literal 4-tuples of rows, the full
       `MatchAt` with four separate equations;  (r2) a bit-mask enumeration of
       all `2^L` words;  (r3) an INTEGER AUTOMATON DP whose state is the
       equivalence class of the 8-bit prefix, `(ev[:4], od[:4])`.  r3 is the
       commissioned fourth path (A304b's automaton is a `List`-based `foldl`
       over a bounded prefix; round 34's third path was the A298 four-field
       criterion by brute force; neither is used here).  The `L = 4..20` table
       is compared row by row with `12, 24, 48, 96, 172, 344, 688, ...` and
       with the two published closed forms (`3*2^L/4` on `4 <= L <= 7`,
       `43*2^(L-6)` on `L >= 8`).  The MINIMALITY of the 8-bit window is
       measured: for `L = 8..14` we exhibit pairs agreeing on the first 7 bits
       with different verdicts and print the smallest such pair.

    3. A LIVENESS CONTROL THAT HAS TEETH.
       Two ledgers.  Ledger A counts a DIFFERENT OBJECT in each control (the
       word-level census at `L = 12`, universe 4096 words): the complement
       gate, the width-2-only gate, the width-4-only gate, the width-1..8
       gate, the width-6-only gate, the REVERSED word, plus two controls that
       are dead for a structural reason and are printed as such.  Ledger B is
       the family-19 band-1 trajectory census (`t in [4, 200]`, 1605944 tests)
       with the round-33/34 dead control `reverse_turn` kept and labelled
       DEAD, and the saturated `inc_zero` kept and labelled SATURATED.  Every
       control prints `hits`, `total`, `captured` and a DEAD / SATURATED /
       LIVE-PARTIAL label.  The requirement is `0 < captured < total` on at
       least two controls per ledger; a control that only relabels
       (`reverse_turn` permutes the eight (colour, heading) pairs) cannot move
       the count and is NOT counted as a pass.

    P7 RECOMPUTATION.  The family-19 `q = 9` numerals that lane P7 published in
    `persist-d/CaseI98Family19ClauseTable.lean` are recomputed from that file's
    own text: `pred98_clause_count = 12`, `FAM19_TMIN` for the 12 published
    band-1 clauses (`3`, MEASUREMENT), and `FAM19_TMIN` for the full multi-band
    table (`5`, EXTRAPOLATION).  The measurement/EXTRAPOLATION split is decided
    by a measurement, not asserted: no published clause is ever empty on
    `t in [3, 200]`, while a clause of the full-table shape `o <= m98 t - 1`
    is empty exactly when `m98 t = 0`, i.e. at `t = 3` and `t = 4`.

ZERO SHARED CODE
    This lane imports no census script and no `gate_round*.py`.  `turn`,
    `Direction.left/right`, `Row`, `Width`, `MatchAt`, `pref`, `prefBlock`,
    `CutFree`, `a296_evOd`, `a296_toBlock`, `a296_cutFreeBelowDec`,
    `a296_cutFreeList`, `a296_cutFreeCountingObligation`, `lamPQ`, `a98`,
    `b98`, `m98`, `k98`, the twelve `clause*_b1_r*` and `pred98` are all
    re-read from the `.lean` SOURCE TEXT (a small expression reader written
    here parses the arithmetic bodies) and re-implemented from scratch.
    `scripts/fam_census_round34.py` is hashed as a change detector only; it is
    never imported and none of its functions are called.  Honest disclosure:
    the AUTHOR of this file has read that script before (it is the predecessor
    of this very lane), so this is an independently written ROUTE, not an
    independently blind author.  What is claimed is what is checked: different
    code, different criteria, and agreement with the published numerals.

USAGE
    python3 scripts/fam_census_round35.py --all
    python3 scripts/fam_census_round35.py --selftest

EXIT CODES
    0  every assertion passed and every axis reports MATCH
    1  at least one DISAGREEMENT / failed assertion (printed loudly)
    2  bad command line

Two consecutive `--all` runs print byte-identical output: no clock, no
randomness, no set iteration in any printed order, no environment reads, no
`hash()`-dependent ordering.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys
from fractions import Fraction
from itertools import product
from math import gcd

# ---------------------------------------------------------------------------
# 0. sources (read-only)
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_PAR = "scratch-codex/persist-a-width/A219Parity.lean"
F_CF = "scratch-codex/persist-a-width/A232AllEightCutFreeWitnesses.lean"
F_TOWER = "scratch-codex/persist-a-width/A243ArbitraryEvenTowerFamilies.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
F_A298 = "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean"
F_A304 = "scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean"
F_A304B = "scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean"
F_A305 = "scratch-codex/persist-a-width/A305CutFreeEqualityRegion.lean"
F_CI98 = "scratch-codex/persist-d/CaseI98Family19ClauseTable.lean"
F_LAM = "scratch-codex/persist-d/Structural34Q1.lean"
F_R34 = "scripts/fam_census_round34.py"

# Determinism note.  Every file below belongs to a FINISHED lane whose bytes
# have settled (last write 2026-12-10 13:22 for A304b, earlier for the rest), so
# its md5 is stable across two consecutive runs of this script.  The Lead's
# live journal (`research/CAMPAIGN_STATE.md`) and the deliverables of
# concurrently running lanes are deliberately NOT hashed: their bytes move
# while this lane runs, and hashing them would make this report irreproducible
# for reasons that have nothing to do with this file.  A changed md5 below
# means the SOURCE MOVED, and every number in this report must be re-measured.
FILES = [
    F_LANG, F_PAR, F_CF, F_TOWER, F_A296, F_A298,
    F_A304, F_A304B, F_A305, F_CI98, F_LAM, F_R34,
]

# The commissioned windows.
L_AX1_LO, L_AX1_HI = 8, 40        # axis 1: the commissioned L window
L_FULL_HI = 40                    # axis 1: the full horizon used for "all L"
B_BOUND = 12                      # axis 1: reduced a/b with b <= 12
B_WINDOW = 50                     # axis 1: b <= 50 -> every ratio breaks in [8,40]
L_AX2_LO, L_AX2_HI = 4, 20        # axis 2: the recomputed table
T_LO, T_HI = 4, 200               # family-19 standing hypothesis / scan horizon
T_LO_RAW = 3                      # the un-guarded horizon (round-31 lesson)
L_CENSUS = 12                     # axis 3 ledger A: word-census horizon
BAND_WIN = 22                     # family-19 level window scan bound

DIRS = ["north", "east", "south", "west"]

_LINES: dict[str, list[str]] = {}
_TEXT: dict[str, str] = {}
_MD5: dict[str, str] = {}


def P(rel: str) -> str:
    return os.path.join(ROOT, rel)


def slurp(rel: str) -> str:
    if rel not in _TEXT:
        with open(P(rel), "r", encoding="utf-8") as fh:
            _TEXT[rel] = fh.read()
        _LINES[rel] = _TEXT[rel].split("\n")
    return _TEXT[rel]


def lines_of(rel: str) -> list[str]:
    slurp(rel)
    return _LINES[rel]


def md5(rel: str) -> str:
    if rel not in _MD5:
        h = hashlib.md5()
        with open(P(rel), "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 16), b""):
                h.update(chunk)
        _MD5[rel] = h.hexdigest()
    return _MD5[rel]


def nlines(rel: str) -> int:
    return len(lines_of(rel))


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


# ---------------------------------------------------------------------------
# 1. a tiny, purpose-built Lean-4 expression reader
#
#    Restricted on purpose to the arithmetic that actually occurs in the
#    bodies this lane reads: integer literals, names, `+ - * / %`, unary `-`,
#    parentheses, and the comparison/boolean layer used by the clause tables
#    (`decide (A <= B) && ...`) plus the right-nested `if .. then .. else ..`
#    chain of `k98`.  Anything outside that subset raises, so a body this
#    reader cannot read is a loud failure, never a silent guess.
# ---------------------------------------------------------------------------


class MiniError(Exception):
    pass


_TOKEN = re.compile(r"\s*(\d+|[A-Za-z_][A-Za-z_0-9']*|&&|[-+*/%()<>=≤≥≠])")


def mini_lex(text: str) -> list[str]:
    out, i, n = [], 0, len(text)
    while i < n:
        m = _TOKEN.match(text, i)
        if not m:
            if text[i:].strip() == "":
                break
            raise MiniError("cannot lex %r" % text[i:])
        out.append(m.group(1))
        i = m.end()
    return out


class _R:
    """Recursive-descent reader over the token list (own implementation)."""

    def __init__(self, text: str, env: dict[str, int]):
        self.t = mini_lex(text)
        self.i = 0
        self.env = env

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, tok):
        got = self.take()
        if got != tok:
            raise MiniError("expected %r, got %r" % (tok, got))

    def read(self):
        v = self.add()
        if self.peek() is not None:
            raise MiniError("trailing token %r" % (self.peek(),))
        return v

    def add(self):
        v = self.mul()
        while self.peek() in ("+", "-"):
            op = self.take()
            w = self.mul()
            v = v + w if op == "+" else v - w
        return v

    def mul(self):
        v = self.unary()
        while self.peek() in ("*", "/", "%"):
            op = self.take()
            w = self.unary()
            if op == "*":
                v = v * w
            else:
                if w == 0:
                    raise MiniError("division by zero")
                # Lean `Int.ediv`/`Int.emod` are Euclidean; for a POSITIVE
                # divisor that is exactly Python's floor pair.  Every divisor
                # occurring in the bodies read here is a positive literal.
                if w < 0:
                    raise MiniError("non-positive divisor in Euclidean div")
                v = v // w if op == "/" else v % w
        return v

    def unary(self):
        if self.peek() == "-":
            self.take()
            return -self.unary()
        tok = self.take()
        if tok is None:
            raise MiniError("unexpected end of expression")
        if tok == "(":
            v = self.add()
            self.expect(")")
            return v
        if tok.isdigit():
            return int(tok)
        if re.match(r"[A-Za-z_]", tok):
            if tok not in self.env:
                raise MiniError("unbound name %r" % tok)
            return self.env[tok]
        raise MiniError("unexpected token %r" % tok)


def arith(text: str, env: dict[str, int]) -> int:
    return _R(text, env).read()


_ATOM = r"(?:-?\d+|[A-Za-z_][A-Za-z_0-9]*)"


def expand_apps(text: str, env: dict[str, int],
                fns: dict[str, tuple[int, object]]) -> str:
    """Replace `f a1 .. an` (arity `n`, args simple atoms) by its value.

    The reader deliberately has no general function-application rule; the two
    `Int -> Int` functions it must see (`m98`, `k98`) are expanded here from
    values computed out of their OWN source bodies, so the clause predicates
    below are still evaluated from the source text and not hard-coded.
    """
    out = text
    for name, (arity, fn) in fns.items():
        pat = re.compile(r"\b" + name + r"((?:\s+" + _ATOM + r"){%d})" % arity)

        def rep(m, fn=fn):
            args = [arith(a, env) for a in m.group(1).split()]
            return str(fn(*args))

        out = pat.sub(rep, out)
    return out



_REL = ["≤", "≥", "≠", "<", ">", "="]
_REL_FN = {
    "≤": lambda a, b: a <= b,
    "≥": lambda a, b: a >= b,
    "≠": lambda a, b: a != b,
    "<": lambda a, b: a < b,
    ">": lambda a, b: a > b,
    "=": lambda a, b: a == b,
}


def split_top(text: str, sep: str) -> list[str]:
    """Split on `sep` at parenthesis depth 0 (no string literals occur)."""
    out, depth, start, i = [], 0, 0, 0
    while i < len(text):
        c = text[i]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            out.append(text[start:i])
            i += len(sep)
            start = i
            continue
        i += 1
    out.append(text[start:])
    return out


def strip_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth, closed_at = 0, -1
        for i, c in enumerate(s):
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0:
                    closed_at = i
                    break
        if closed_at != len(s) - 1:
            break
        s = s[1:-1].strip()
    return s


def rel_at_top(s: str):
    """Find the first relation token at depth 0; return (lhs, op, rhs)."""
    depth = 0
    for i, c in enumerate(s):
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif depth == 0 and c in _REL:
            return s[:i], c, s[i + 1:]
    return None


def predicate(text: str, env: dict[str, int],
              fns: dict | None = None) -> bool:
    """`&&`-conjunction of `decide (...)` / `!(...)` / bare comparisons."""
    if fns:
        text = expand_apps(text, env, fns)
    parts = strip_parens(text)
    conj = split_top(parts, "&&")
    if len(conj) > 1:
        return all(predicate(p, env) for p in conj)
    s = parts.strip()
    if s.startswith("!"):
        return not predicate(s[1:].strip(), env)
    if s.startswith("decide"):
        s = strip_parens(s[len("decide"):])
    r = rel_at_top(s)
    if r is None:
        raise MiniError("no relation in %r" % s)
    lhs, op, rhs = r
    return _REL_FN[op](arith(lhs, env), arith(rhs, env))


def eval_body(text: str, env: dict[str, int]) -> int:
    """Integer-valued body: an arithmetic expression or an `if` chain."""
    s = norm(text)
    if s.startswith("if "):
        rest = s[len("if "):]
        then_at = rest.find(" then ")
        else_at = rest.find(" else ")
        if then_at < 0 or else_at < 0:
            raise MiniError("malformed if-chain: %r" % s)
        cond = rest[:then_at]
        yes = rest[then_at + len(" then "):else_at]
        no = rest[else_at + len(" else "):]
        return eval_body(yes, env) if predicate(cond, env) else eval_body(no, env)
    return arith(s, env)


def eval_pred_body(text: str, env: dict[str, int],
                   fns: dict | None = None) -> bool:
    return predicate(norm(text), env, fns)


# ---------------------------------------------------------------------------
# 2. read a declaration out of the source text
# ---------------------------------------------------------------------------

_DECL = re.compile(
    r"^(def|abbrev|theorem|instance|structure|inductive|noncomputable def)"
    r"\s+([A-Za-z_][A-Za-z_0-9'.]*)")


def decl_at(rel: str, name: str):
    """Line index of a declaration; `name` may be given undotted for a
    namespaced declaration (`right` finds `Direction.right`)."""
    for i, l in enumerate(lines_of(rel)):
        m = _DECL.match(l)
        if not m:
            continue
        full = m.group(2)
        if full == name or (("." not in name) and full.endswith("." + name)):
            return i, m.group(1)
    raise MiniError("declaration %r not found in %s" % (name, rel))


def decl_head(rel: str, name: str) -> tuple[int, str]:
    """The statement text, from the declaration keyword up to `:=`."""
    i, _ = decl_at(rel, name)
    chunks, j = [], i
    while j < len(lines_of(rel)):
        l = lines_of(rel)[j]
        if ":=" in l:
            chunks.append(l.split(":=", 1)[0])
            break
        chunks.append(l)
        j += 1
        if j - i > 12:
            raise MiniError("declaration %r never reaches `:=`" % name)
    return i + 1, norm(" ".join(chunks))


def decl_block(rel: str, name: str):
    """The declaration line plus its indented continuation lines (a blank line
    or a column-0 line ends the block)."""
    i, kind = decl_at(rel, name)
    ls = lines_of(rel)
    block = [ls[i]]
    j = i + 1
    while j < len(ls):
        nxt = ls[j]
        if nxt.strip() == "" or not nxt.startswith(" "):
            break
        block.append(nxt)
        j += 1
    return i + 1, kind, block


def decl_full(rel: str, name: str) -> tuple[int, str]:
    """The whole declaration (statement AND body), whitespace-normalised."""
    line, _kind, block = decl_block(rel, name)
    return line, norm(" ".join(block))


def decl_body(rel: str, name: str) -> tuple[int, str]:
    """The body text: everything after `:=`, or -- for an equation-style
    definition with no `:=` -- the `| arm => body` lines."""
    line, _kind, block = decl_block(rel, name)
    text = "\n".join(block)
    if ":=" in text:
        return line, norm(text.split(":=", 1)[1])
    arms = [l for l in block[1:] if l.strip().startswith("|")]
    if not arms:
        raise MiniError("declaration %r has neither a body nor match arms"
                        % name)
    return line, norm(" ".join(arms))


def match_arms(rel: str, name: str) -> list[tuple[str, str]]:
    """`| .a => body` arms of a `match` body, in source order."""
    _, body = decl_body(rel, name)
    return [(m.group(1), m.group(2).strip())
            for m in re.finditer(r"\|\s*\.(\w+)\s*=>\s*([^|]+)", body)]


_CONSTRUCTOR_ARMS = re.compile(r"\|\s*\.(\w+)\s*=>\s*\.(\w+)")


def constructor_table(rel: str, name: str) -> dict[str, str]:
    _, body = decl_body(rel, name)
    return {m.group(1): m.group(2) for m in _CONSTRUCTOR_ARMS.finditer(body)}


# ---------------------------------------------------------------------------
# 3. the block vocabulary, transcribed from A219Parity / A232 / A243 / A296
#
#    Row  = (ev, od): the even-column and odd-column halves of a block row.
#    Block = Row x Row x Row x Row.
#    The transport of an `L`-bit word is  (r, r, r, r)  with
#        r = (c0 c2 c4 ..., c1 c3 c5 ...).
# ---------------------------------------------------------------------------


def cnt(bits) -> int:
    """A219.cnt: the number of `true` entries."""
    return sum(1 for b in bits if b)


def row_ones(r) -> int:
    return cnt(r[0]) + cnt(r[1])


def row_sgn(r) -> int:
    return cnt(r[1]) - cnt(r[0])


def pref(r, k: int):
    """A234/A232.pref: first `k` even-column and first `k` odd-column cells."""
    return (r[0][:k], r[1][:k])


def width_ok(k: int, r) -> bool:
    """A219.Width k r: both parity classes have length exactly `k`."""
    return len(r[0]) == k and len(r[1]) == k


def match_at(k: int, b0, b1, b2, b3) -> bool:
    """A219.MatchAt, literally: `Width k` on all four rows, then the four
    linear equations (B0.ones = k + B3.sgn, B1.ones = k + B2.sgn,
    B2.ones = k - B0.sgn, B3.ones = k - B1.sgn).  The four rows are kept
    distinct -- nothing here uses the fact that the transport makes them equal.
    """
    if not (width_ok(k, b0) and width_ok(k, b1)
            and width_ok(k, b2) and width_ok(k, b3)):
        return False
    return (row_ones(b0) == k + row_sgn(b3)
            and row_ones(b1) == k + row_sgn(b2)
            and row_ones(b2) == k - row_sgn(b0)
            and row_ones(b3) == k - row_sgn(b1))


def pref_block(blk, k: int):
    """A243.prefBlock: the half-width-`k` prefix sub-block."""
    return (pref(blk[0], k), pref(blk[1], k), pref(blk[2], k), pref(blk[3], k))


def cut_free_below(n: int, blk) -> bool:
    """A295.CutFreeBelow n, which for n = 5 is A232.CutFree."""
    for k in range(1, n):
        if match_at(k, *pref_block(blk, k)):
            return False
    return True


def ev_od(bits):
    """a296_evOd: even-index bits -> ev, odd-index bits -> od."""
    ev, od = [], []
    for i, b in enumerate(bits):
        (ev if i % 2 == 0 else od).append(b)
    return ev, od


def to_block(bits):
    """a296_toBlock: interleave into ev/od, replicate the row four times."""
    r = ev_od(bits)
    return (r, r, r, r)


# ---------------------------------------------------------------------------
# 4. route r1: the literal census over real Block values
# ---------------------------------------------------------------------------


def r1_count(L: int, n: int = 5) -> int:
    total = 0
    for bits in product((False, True), repeat=L):
        if cut_free_below(n, to_block(bits)):
            total += 1
    return total


# ---------------------------------------------------------------------------
# 5. route r2: a bit-mask enumeration of all `2^L` words
#
#    Word bits are `c0 c1 ...` with `ci = (w >> i) & 1`, so `ev` is the bits at
#    even positions in increasing order and `od` the bits at odd positions.
# ---------------------------------------------------------------------------


def split_masks(w: int, L: int):
    ev = od = 0
    for i in range(L):
        if (w >> i) & 1:
            if i % 2 == 0:
                ev |= 1 << (i // 2)
            else:
                od |= 1 << (i // 2)
    return ev, od


def mask_match(k: int, ev: int, od: int, nev: int, nod: int, n: int) -> bool:
    """`MatchAt k (p,p,p,p)` with all four equations written out.  With
    `p = (ev[:k], od[:k])` the four equations read
    `ones = k + sgn` twice and `ones = k - sgn` twice; both are evaluated."""
    if nev < k or nod < k:
        return False
    m = (1 << k) - 1
    ce = (ev & m).bit_count()
    co = (od & m).bit_count()
    ones, sgn = ce + co, co - ce
    e0 = (ones == k + sgn)
    e1 = (ones == k + sgn)
    e2 = (ones == k - sgn)
    e3 = (ones == k - sgn)
    return e0 and e1 and e2 and e3


def r2_verdict(w: int, L: int, n: int = 5) -> bool:
    ev, od = split_masks(w, L)
    nev, nod = (L + 1) // 2, L // 2
    for k in range(1, n):
        if mask_match(k, ev, od, nev, nod, n):
            return False
    return True


def r2_count(L: int, n: int = 5) -> int:
    return sum(1 for w in range(1 << L) if r2_verdict(w, L, n))


# ---------------------------------------------------------------------------
# 6. route r2b: the A304b local two-pattern form (a cross-check, not the route)
# ---------------------------------------------------------------------------


def a304b_patterns(bits) -> tuple[bool, bool]:
    """`a304b_k2_matched` on bits 0..3 and `a304b_k4_matched` on bits 0..7,
    read through the `List.take` guards (a short prefix cannot match)."""
    b = list(bits)
    k2 = False
    if len(b) >= 4:
        k2 = (b[0] != b[2]) and (b[1] != b[3])
    k4 = False
    if len(b) >= 8:
        k4 = (cnt([b[0], b[2], b[4], b[6]]) == 2
              and cnt([b[1], b[3], b[5], b[7]]) == 2)
    return k2, k4


def r2b_count(L: int) -> int:
    return sum(1 for w in range(1 << L)
               if not any(a304b_patterns(
                   [bool((w >> i) & 1) for i in range(L)])))


# ---------------------------------------------------------------------------
# 7. route r3: the integer automaton DP over 8-bit window equivalence classes
#
#    State = ((ev_mask, ev_len), (od_mask, od_len)) with the lengths capped at
#    `cap` (for `n = 5`, cap = 4: the widest prefix any `k < 5` can read).  The
#    state is exactly the equivalence class of the first `2*cap` bits: appending
#    a bit maps a state to a state, and `accept` is a function of the state, so
#    the DP is a finite automaton and `sum(state counts)` is the exact census.
#    Correctness of the abstraction is measured, not assumed: r3 is compared to
#    the brute force r2 on every `L <= 18`.
# ---------------------------------------------------------------------------


def dp_state_add(st, pos: int, bit: int, cap: int):
    ev_m, ev_l, od_m, od_l = st
    if pos % 2 == 0:
        if ev_l < cap:
            ev_m |= bit << ev_l
            ev_l += 1
    else:
        if od_l < cap:
            od_m |= bit << od_l
            od_l += 1
    return (ev_m, ev_l, od_m, od_l)


def dp_accept(st, n: int, cap: int) -> bool:
    ev_m, ev_l, od_m, od_l = st
    for k in range(1, n):
        if mask_match(k, ev_m, od_m, ev_l, od_l, n):
            return False
    return True


def dp_counts(n: int, Lmax: int) -> dict[int, int]:
    cap = n - 1
    dp = {(0, 0, 0, 0): 1}
    out = {0: 1}
    for pos in range(Lmax):
        nxt: dict[tuple, int] = {}
        for st, c in dp.items():
            for bit in (0, 1):
                ns = dp_state_add(st, pos, bit, cap)
                nxt[ns] = nxt.get(ns, 0) + c
        dp = nxt
        out[pos + 1] = sum(c for st, c in dp.items() if dp_accept(st, n, cap))
    return out


CNT = dp_counts(5, L_FULL_HI)          # |cutFree 5 L| for L = 0..40, exact
STATES_AT_8 = None                     # filled by compute()


# ---------------------------------------------------------------------------
# 8. axis 1: the arithmetic core of the A306 refutation
# ---------------------------------------------------------------------------


def first_break(a: int, b: int, lo: int, hi: int, cnt_tab) -> int | None:
    """Earliest L in [lo, hi] with |cutFree 5 L| * b^L > a^L, else None.

    Exact integers only; no float appears in any decision of this file.
    """
    for L in range(lo, hi + 1):
        if cnt_tab[L] * b ** L > a ** L:
            return L
    return None


def sign_of_diff(a: int, b: int, L: int, cnt_tab) -> int:
    d = cnt_tab[L] * b ** L - a ** L
    return (d > 0) - (d < 0)


def reduced_pairs(bmax: int) -> list[tuple[int, int]]:
    return [(a, b) for b in range(1, bmax + 1)
            for a in range(1, 2 * b) if gcd(a, b) == 1]


# ---------------------------------------------------------------------------
# 9. axis 2: minimality of the 8-bit window
# ---------------------------------------------------------------------------


def mixed_prefix_classes(L: int, p: int) -> list[int]:
    """Prefix keys of length `p` whose two verdict classes are both inhabited."""
    groups: dict[int, bool] = {}
    mixed = set()
    for w in range(1 << L):
        key = w & ((1 << p) - 1)
        v = r2_verdict(w, L)
        if key in groups and groups[key] != v:
            mixed.add(key)
        else:
            groups.setdefault(key, v)
    return sorted(mixed)


def smallest_mixed_pair(L: int, p: int):
    """Smallest 7-bit (or p-bit) class with both verdicts, and its two words."""
    for key in range(1 << p):
        cands = [key, key | (1 << p)]
        if max(cands) >= (1 << L):
            continue
        vs = [r2_verdict(w, L) for w in cands]
        if vs[0] != vs[1]:
            return key, cands, vs
    return None


def bits_str(w: int, L: int) -> str:
    return "".join(str((w >> i) & 1) for i in range(L))


# ---------------------------------------------------------------------------
# 10. axis 3, ledger A: the word-level census and controls that change the
#     counted object
# ---------------------------------------------------------------------------


def gate_count(L: int, gate) -> list[bool]:
    """Per-word verdict under an arbitrary gate `word -> bool`."""
    return [bool(gate(L, w)) for w in range(1 << L)]


def reversed_word(L: int, w: int) -> int:
    out = 0
    for i in range(L):
        if (w >> i) & 1:
            out |= 1 << (L - 1 - i)
    return out


def ledger_a(L: int) -> dict:
    universe = 1 << L

    def base(Lx, w):
        return r2_verdict(w, Lx)

    def kset(Lx, w, ks):
        ev, od = split_masks(w, Lx)
        nev, nod = (Lx + 1) // 2, Lx // 2
        return not any(mask_match(k, ev, od, nev, nod, 5) for k in ks)

    specs = [
        # (name, gate, what the counted object becomes)
        ("baseline", base, "cut-free words (no width-2 and no width-4 match)"),
        ("complement_gate", lambda Lx, w: not base(Lx, w),
         "words that DO carry a width-2 or width-4 match"),
        ("k2_only", lambda Lx, w: kset(Lx, w, (2,)),
         "width-2-free words (the width-4 arm is deleted, not renamed)"),
        ("k4_only", lambda Lx, w: kset(Lx, w, (4,)),
         "width-4-free words (the width-2 arm is deleted)"),
        ("k1to8", lambda Lx, w: kset(Lx, w, tuple(range(1, 9))),
         "words free of every width 1..8 match (four new arms, width 6 fires)"),
        ("k6_only", lambda Lx, w: kset(Lx, w, (6,)),
         "width-6-free words (an arm the n=5 gate does not contain)"),
        ("reversed_word", lambda Lx, w: base(Lx, reversed_word(Lx, w)),
         "the REVERSAL IMAGE set {w : rev(w) cut-free}"),
        ("n6_gate", lambda Lx, w: kset(Lx, w, tuple(range(1, 6))),
         "cut-free below 6 (the extra arm is width 5, an odd width)"),
        ("all_words", lambda Lx, w: True,
         "the whole universe (gate deleted)"),
    ]
    flags = {}
    for name, g, what in specs:
        flags[name] = gate_count(L, g)
    base_flags = flags["baseline"]
    total = universe
    out = {"L": L, "total": total, "universe": universe, "rows": []}
    for name, g, what in specs:
        hits = sum(1 for x in flags[name] if x)
        captured = sum(1 for a, b in zip(base_flags, flags[name]) if a != b)
        out["rows"].append({"name": name, "hits": hits, "total": total,
                            "captured": captured, "what": what,
                            "novel": name != "baseline"})
    return out


def control_label(hits: int, total: int, captured: int) -> str:
    tags = []
    if hits == 0:
        tags.append("DEAD(0 hits)")
    if hits == total:
        tags.append("SATURATED(hits=total)")
    if captured == 0:
        tags.append("DEAD(0 captured)")
    if captured == total:
        tags.append("SATURATED(all verdicts flip)")
    if not tags:
        tags.append("LIVE-PARTIAL(0<hits<total and 0<captured<total)")
    return " ".join(tags)


# ---------------------------------------------------------------------------
# 11. axis 3, ledger B: the family-19 band-1 trajectory census
# ---------------------------------------------------------------------------


def load_ant() -> dict:
    right = constructor_table(F_LANG, "right")
    left = constructor_table(F_LANG, "left")
    for d in DIRS:
        if d not in right or d not in left:
            raise MiniError("missing turn arm for %r" % d)
    _, turn_body = decl_body(F_LANG, "turn")
    return {"right": right, "left": left, "turn_body": turn_body,
            "turn_line": decl_at(F_LANG, "turn")[0] + 1}


def turn_of(ant, black: bool, d: str) -> str:
    """`turn black d = if black then d.left else d.right`, from source arms."""
    return ant["left"][d] if black else ant["right"][d]


def lam_table(env_names=("p", "q")) -> dict:
    arms = match_arms(F_LAM, "lamPQ")
    if sorted(a for a, _ in arms) != sorted(DIRS):
        raise MiniError("lamPQ arms are %r" % (arms,))
    tab = {}
    for d, body in arms:
        tab[d] = (lambda bd, dd=d: (lambda env: arith(bd, env)))(body)
    return tab


def load_family19(lam) -> dict:
    _l, a_body = decl_body(F_CI98, "a98")
    _l, b_body = decl_body(F_CI98, "b98")
    _l, m_body = decl_body(F_CI98, "m98")
    _l, k_body = decl_body(F_CI98, "k98")
    # Memoised wrappers: `k98` is consulted once per (t, L) by the band
    # computation and then reused, so the source text is parsed once per query
    # and every later user of the band sees exactly the same values.
    mcache: dict = {}
    kcache: dict = {}

    def m(t):
        if t not in mcache:
            mcache[t] = eval_body(m_body, {"t": t})
        return mcache[t]

    def k(t, L):
        key = (t, L)
        if key not in kcache:
            kcache[key] = eval_body(k_body, {"t": t, "L": L})
        return kcache[key]

    a = lambda t: eval_body(a_body, {"t": t})
    b = lambda t: eval_body(b_body, {"t": t})
    # `cap98` is attested (it is BFS-derived evidence) but NOT evaluated: its
    # body applies the function `m98`, which this reader deliberately cannot
    # parse.  Nothing in this report depends on `cap98`'s value.
    _l, cap_body = decl_body(F_CI98, "cap98")
    return {"a_body": a_body, "b_body": b_body, "m_body": m_body,
            "k_body": k_body, "cap_body": cap_body,
            "a": a, "b": b, "m": m, "k": k, "lam": lam}


def band1_levels(fam, t: int) -> list[int]:
    return [L for L in range(10 * t - 1, 20 * t - 3 + 1) if fam["k"](t, L) == 1]


def census(fam, ant, ts, incs_of, target_of=None, bands=None):
    hits, total, flags, per_t = 0, 0, [], []
    lam = fam["lam"]
    for t in ts:
        band = (bands[t] if bands is not None else band1_levels(fam, t))
        target = set(band) if target_of is None else target_of(t, band)
        incs = incs_of(t)
        for L in band:
            for inc in incs:
                total += 1
                h = (L + inc) in target
                flags.append(h)
                if h:
                    hits += 1
        per_t.append((t, len(band)))
    return {"hits": hits, "total": total, "flags": flags, "per_t": per_t}


def ledger_b(fam, ant) -> dict:
    lam = fam["lam"]
    ts = list(range(T_LO, T_HI + 1))

    def lam_call(t, p, q, d):
        return lam[d]({"p": p, "q": q})

    def base_incs(t):
        return [lam_call(t, fam["a"](t), fam["b"](t), turn_of(ant, c, d))
                for c in (0, 1) for d in DIRS]

    # The band-1 slice is computed ONCE per t (from the source-parsed `k98`)
    # and shared by all seven censuses below; otherwise the same slice would be
    # re-derived six more times.
    bands = {t: band1_levels(fam, t) for t in ts}

    base = census(fam, ant, ts, base_incs, bands=bands)
    rows = []

    def add(name, res, what):
        captured = sum(1 for x, y in zip(base["flags"], res["flags"]) if x != y)
        rows.append({"name": name, "hits": res["hits"], "total": res["total"],
                     "captured": captured, "what": what})

    add("baseline", base, "successors that stay in band 1")

    def inc_plus(t):
        return [lam_call(t, fam["a"](t), fam["b"](t), turn_of(ant, c, d)) + 1
                for c in (0, 1) for d in DIRS]

    def inc_zero(t):
        return [0] * 8

    def inc_mag(t):
        return [lam_call(t, fam["b"](t), 1, turn_of(ant, c, d))
                for c in (0, 1) for d in DIRS]

    def inc_rev(t):
        return [lam_call(t, fam["a"](t), fam["b"](t), turn_of(ant, 1 - c, d))
                for c in (0, 1) for d in DIRS]

    add("inc_plus_one", census(fam, ant, ts, inc_plus, bands=bands),
        "every increment shifted by +1 (a different step map)")
    add("mag_b_1", census(fam, ant, ts, inc_mag, bands=bands),
        "step magnitudes replaced by (b, 1) (a different walk)")
    add("band_shift1", census(fam, ant, ts, base_incs, bands=bands,
                              target_of=lambda t, bd: set(L - 1 for L in bd)),
        "the target set translated by one level (a different target)")
    add("band12", census(fam, ant, ts, base_incs, bands=bands,
                         target_of=lambda t, bd: set(
                             L for L in bd) | set(
                             L for L in range(20 * t - 2, 30 * t - 3 + 1)
                             if fam["k"](t, L) == 2)),
        "the target widened to bands 1 or 2 (a different target)")
    add("reverse_turn", census(fam, ant, ts, inc_rev, bands=bands),
        "turn reversed (a PERMUTATION of the eight (colour, heading) pairs)")
    add("inc_zero", census(fam, ant, ts, inc_zero, bands=bands),
        "increments deleted (successor = L, so every test hits)")
    return {"rows": rows, "base": base, "ts": ts}


# ---------------------------------------------------------------------------
# 12. the P7 recomputation: family-19 q = 9 clause table
# ---------------------------------------------------------------------------

CI98_CLAUSES = [
    ("clauseE_b1_r1", 1), ("clauseE_b1_r2", 2), ("clauseE_b1_r3", 3),
    ("clauseW_b1_r1", 1), ("clauseW_b1_r2", 2), ("clauseW_b1_r3", 3),
    ("clauseN_b1_r2", 2), ("clauseN_b1_r3", 3), ("clauseN_b1_r4", 4),
    ("clauseS_b1_r2", 2), ("clauseS_b1_r3", 3), ("clauseS_b1_r4", 4),
]


def clause_template(j: int) -> str:
    """The published clause text.  Note the `r1` clauses write bare `t` where
    `r2/r3/r4` write `j * t`; the source is attested verbatim, so the template
    reproduces that spelling rather than normalising it away."""
    jt = "t" if j == 1 else "%d * t" % j
    return ("decide (k98 t L = 1) && decide (%s ≤ L - 1 * (10 * t - 1))"
            " && decide (L - 1 * (10 * t - 1) ≤ m98 t + 1 + %s)" % (jt, jt))


def clause_eval(fam, j: int, t: int, L: int) -> bool:
    """The clause, evaluated from the template the source body was matched
    against:  `k98 t L = 1 and j*t <= o and o <= m98 t + 1 + j*t` with
    `o = L - (10t - 1)`.  `k98` and `m98` come from their own source bodies."""
    o = L - (10 * t - 1)
    return (fam["k"](t, L) == 1 and j * t <= o
            and o <= fam["m"](t) + 1 + j * t)


def p7_recompute(fam) -> dict:
    """Recompute `pred98_clause_count`, the clause emptiness scan, and both
    readings of `FAM19_TMIN`, from the CaseI98 source text."""
    fns = {"k98": (2, fam["k"]), "m98": (1, fam["m"])}
    bodies, template_ok = {}, {}
    for name, j in CI98_CLAUSES:
        _l, body = decl_body(F_CI98, name)
        bodies[name] = (body, j)
        template_ok[name] = (body == clause_template(j))
    # clause count: the four list defs must name exactly the 12 parsed clauses
    lists = {}
    for nm in ("eastClauses98", "northClauses98", "westClauses98",
               "southClauses98"):
        _l, body = decl_body(F_CI98, nm)
        lists[nm] = [x.strip() for x in split_top(body.strip("[] "), ",")
                     if x.strip()]
    clause_count = sum(len(v) for v in lists.values())

    # The SOURCE TEXT is re-evaluated by the mini reader (with `k98`/`m98`
    # expanded from their own bodies) at a sample of points; the full scan
    # below uses the verified template, which is the same arithmetic.
    sample = {}
    for name, (body, j) in bodies.items():
        for t, L in ((4, 43), (5, 51), (7, 71), (11, 111)):
            sample[(name, t, L)] = (
                eval_pred_body(body, {"t": t, "L": L}, fns),
                clause_eval(fam, j, t, L))

    # emptiness scan: for each clause, the t where it has NO inhabitant in the
    # band-1 slice, decided by a FULL scan of the slice (no witness shortcut).
    empty = {name: [] for name, _ in CI98_CLAUSES}
    witnesses = {name: [] for name, _ in CI98_CLAUSES}
    slice_sizes = []
    for t in range(T_LO_RAW, T_HI + 1):
        lo, hi = 10 * t - 1, 20 * t - 3
        # `k98 t L = 1` is evaluated from its own source body, ONCE per (t, L);
        # every clause below is then the two interval conditions the template
        # attests, so the scan and the attested text cannot drift apart.
        band = [L for L in range(lo, hi + 1) if fam["k"](t, L) == 1]
        slice_sizes.append((t, len(band)))
        m = fam["m"](t)
        for name, (body, j) in bodies.items():
            hit = None
            for L in band:
                o = L - (10 * t - 1)
                if j * t <= o <= m + 1 + j * t:
                    hit = L
                    break
            if hit is None:
                empty[name].append(t)
            else:
                witnesses[name].append((t, hit))
    tmin_pub = next((t for t in range(T_LO_RAW, T_HI + 1)
                     if any(t in v for v in empty.values())), None)
    if tmin_pub is None:
        tmin_pub = T_LO_RAW

    # the full-table horizon: the first `t >= 4` at which a full-table clause of
    # the shape `o <= m98 t + c` with `c <= -1` is non-empty, i.e. `m98 t >= 1`.
    tmin_full = next((t for t in range(T_LO, T_HI + 1) if fam["m"](t) > 0), None)
    loose = next((t for t in range(T_LO_RAW, T_HI + 1) if fam["m"](t) + 1 >= 0),
                 None)

    # the t = 4 witness table (P7's `ci98_*_t4` claims), recomputed
    t4 = {}
    for name, (body, j) in bodies.items():
        lo, hi = 10 * 4 - 1, 20 * 4 - 3
        t4[name] = next(L for L in range(lo, hi + 1)
                        if clause_eval(fam, j, 4, L))
    return {"bodies": bodies, "lists": lists, "clause_count": clause_count,
            "empty": empty, "witnesses": witnesses, "tmin_pub": tmin_pub,
            "tmin_full": tmin_full, "loose": loose, "t4": t4,
            "template_ok": template_ok, "sample": sample, "fns": fns,
            "slice_sizes": slice_sizes}


# ---------------------------------------------------------------------------
# 13. the computation
# ---------------------------------------------------------------------------


def compute() -> dict:
    D = {}
    D["files"] = {rel: {"md5": md5(rel), "lines": nlines(rel)} for rel in FILES}

    # ---- attestations (source TEXT, read-only) ----
    ant = load_ant()
    D["ant"] = ant
    D["turn_probe"] = {(c, d): turn_of(ant, bool(c), d)
                       for c in (0, 1) for d in DIRS}
    lam = lam_table()
    D["lam_arms"] = {d: lam[d]({"p": 7, "q": 13}) for d in DIRS}
    D["lam_probe"] = {(p, q, d): lam[d]({"p": p, "q": q})
                      for p in (43, 44) for q in (39, 40) for d in DIRS}

    D["bodies"] = {}
    for rel, name in ((F_PAR, "MatchAt"), (F_PAR, "Width"),
                      (F_CF, "pref"), (F_CF, "CutFree"),
                      (F_TOWER, "prefBlock"), (F_A296, "a296_evOd"),
                      (F_A296, "a296_toBlock"),
                      (F_A296, "a296_cutFreeBelowDec"),
                      (F_A296, "a296_cutFreeList"),
                      (F_A296, "a296_cutFreeCountingObligation")):
        line, body = decl_body(rel, name)
        D["bodies"][name] = {"rel": rel, "line": line, "body": body}
    for rel, name in ((F_A304, "a304_cutFree_count_closed"),
                      (F_A305, "a305_equality_region"),
                      (F_A298, "a298_matchAt_uniform_iff"),
                      (F_CI98, "pred98_clause_count")):
        line, body = decl_full(rel, name)
        D["bodies"][name] = {"rel": rel, "line": line, "body": body}

    fam = load_family19(lam)
    D["fam"] = fam

    # ---- the four routes to |cutFree 5 L| ----
    R1 = {L: r1_count(L) for L in range(L_AX2_LO, 15)}
    R2 = {L: r2_count(L) for L in range(0, 19)}
    R2B = {L: r2b_count(L) for L in range(L_AX2_LO, 17)}
    R3 = dict(CNT)
    D["routes"] = {"r1": R1, "r2": R2, "r2b": R2B, "r3": R3}
    D["route_agree_12"] = all(R1[L] == R2[L] for L in R1)
    D["route_agree_23"] = all(R2[L] == R3[L] for L in R2)
    D["route_agree_2b"] = {L: (R2B[L] == R2[L]) for L in R2B}
    D["odd_widths"] = {k: sum(1 for w in range(1 << 12)
                              if mask_match(k, *split_masks(w, 12),
                                            (12 + 1) // 2, 12 // 2, 5))
                       for k in (1, 3, 5)}
    D["k6_matches_L12"] = sum(1 for w in range(1 << 12)
                              if mask_match(6, *split_masks(w, 12), 6, 6, 7))

    # the closed forms, arithmetic only
    D["closed"] = {
        "le3": {L: 2 ** L for L in range(0, 4)},
        "mid": {L: 3 * 2 ** L // 4 for L in range(4, 8)},
        "ge8": {L: 43 * 2 ** (L - 6) for L in range(8, L_FULL_HI + 1)},
    }
    D["closed_ok"] = (all(CNT[L] == 2 ** L for L in range(0, 4))
                      and all(CNT[L] == 3 * 2 ** L // 4 for L in range(4, 8))
                      and all(CNT[L] == 43 * 2 ** (L - 6)
                              for L in range(8, L_FULL_HI + 1)))
    D["ratio"] = {L: Fraction(CNT[L + 1], CNT[L])
                  for L in range(L_AX2_LO, L_AX2_HI)}
    D["ratio_ge8"] = {L: Fraction(CNT[L + 1], CNT[L])
                      for L in range(8, L_AX2_HI)}
    D["density"] = {L: Fraction(CNT[L], 2 ** L) for L in range(0, L_AX2_HI + 1)}

    # ---- AXIS 1: the a296 obligation's arithmetic core ----
    pairs = reduced_pairs(B_BOUND)
    ax1_rows = []
    for a, b in pairs:
        ax1_rows.append({
            "a": a, "b": b, "ratio": Fraction(a, b),
            "fb_win": first_break(a, b, L_AX1_LO, L_AX1_HI, CNT),
            "fb_all": first_break(a, b, 0, L_FULL_HI, CNT),
            "sign_at_8": sign_of_diff(a, b, 8, CNT),
        })
    # every ratio at or above 2 must NOT break (the boundary is exactly 2)
    above = [(a, b) for b in range(1, B_BOUND + 1) for a in range(2 * b, 3 * b)
             if gcd(a, b) == 1]
    above_rows = [{"a": a, "b": b,
                   "fb_all": first_break(a, b, 0, L_FULL_HI, CNT)}
                  for a, b in above]
    # the (2b-1)/b family: how far the horizon has to go
    edge = []
    for b in range(1, 61):
        edge.append({"b": b, "a": 2 * b - 1,
                     "fb_win": first_break(2 * b - 1, b, L_AX1_LO, L_AX1_HI, CNT),
                     "fb_all": first_break(2 * b - 1, b, 0, L_FULL_HI, CNT)})
    # C = 2 exactly: a = 2b, the excluded boundary.  Measured, not assumed.
    c2 = []
    for b in range(1, B_BOUND + 1):
        diffs = [(CNT[L] * b ** L - (2 * b) ** L, L)
                 for L in range(0, L_FULL_HI + 1)]
        mx = max(diffs)
        zeros = [L for d, L in diffs if d == 0]
        c2.append({"b": b, "max_diff": mx[0], "argmax": mx[1],
                   "zeros": zeros})
    D["axis1"] = {
        "pairs": ax1_rows, "above": above_rows, "edge": edge, "c2": c2,
        "n_pairs": len(pairs),
        "any_none_win": [r for r in ax1_rows if r["fb_win"] is None],
        "all_break_all": all(r["fb_all"] is not None for r in ax1_rows),
        "all_fb_all_one": all(r["fb_all"] == 1 for r in ax1_rows),
        "first_b_no_window_break": next((r["b"] for r in edge
                                        if r["fb_win"] is None), None),
        "c2_all_nonpositive": all(r["max_diff"] <= 0 for r in c2),
        "c2_max": max(r["max_diff"] for r in c2),
        "above_no_break": all(r["fb_all"] is None for r in above_rows),
        "n_above": len(above_rows),
        "refuted": all(r["fb_all"] is not None for r in ax1_rows),
    }

    # the n-sweep: the same refutation is not special to n = 5
    sweep = {}
    for n in range(2, 9):
        tab = dp_counts(n, 14)
        sweep[n] = {L: tab[L] for L in (12, 13, 14)}
        sweep[n]["density12"] = Fraction(tab[12], 2 ** 12)
    D["sweep"] = sweep

    # ---- AXIS 2: minimality of the 8-bit window ----
    mixed = {}
    for L in range(L_AX1_LO, 15):
        mixed[L] = {"p7": len(mixed_prefix_classes(L, 7)),
                    "p6": len(mixed_prefix_classes(L, 6))}
    pair = smallest_mixed_pair(L_AX1_LO, 7)
    D["axis2"] = {
        "table": {L: CNT[L] for L in range(L_AX2_LO, L_AX2_HI + 1)},
        "expect": dict([(L, 3 * 2 ** L // 4) for L in range(4, 8)]
                       + [(L, 172 * 2 ** (L - 8))
                          for L in range(8, L_AX2_HI + 1)]),
        "mixed": mixed,
        "min_pair": {"key": pair[0], "words": pair[1], "verdicts": pair[2],
                     "bits": [bits_str(w, L_AX1_LO) for w in pair[1]]},
        "all_seven_bit_sufficient": all(mixed[L]["p7"] == 0
                                        for L in range(L_AX1_LO, 15)),
        "eight_bit_lookup": {bits_str(w, 8): r2_verdict(w, 8)
                             for w in range(256)},
    }
    global STATES_AT_8
    dp8 = {(0, 0, 0, 0): 1}
    for pos in range(8):
        nxt = {}
        for st, c in dp8.items():
            for bit in (0, 1):
                ns = dp_state_add(st, pos, bit, 4)
                nxt[ns] = nxt.get(ns, 0) + c
        dp8 = nxt
    STATES_AT_8 = len(dp8)
    D["axis2"]["states_at_8"] = STATES_AT_8
    D["axis2"]["states_at_20"] = None  # filled below
    dp20 = {(0, 0, 0, 0): 1}
    for pos in range(20):
        nxt = {}
        for st, c in dp20.items():
            for bit in (0, 1):
                ns = dp_state_add(st, pos, bit, 4)
                nxt[ns] = nxt.get(ns, 0) + c
        dp20 = nxt
    D["axis2"]["states_at_20"] = len(dp20)

    # ---- AXIS 3: the two ledgers ----
    D["ledger_a"] = ledger_a(L_CENSUS)
    for r in D["ledger_a"]["rows"]:
        r["label"] = ("BASELINE(reference row; its `captured` is 0 by"
                      " definition)" if r["name"] == "baseline"
                      else control_label(r["hits"], D["ledger_a"]["total"],
                                         r["captured"]))
    D["ledger_b"] = ledger_b(fam, ant)
    for r in D["ledger_b"]["rows"]:
        r["label"] = ("BASELINE(reference row; 0 hits is the q=9 law, not a"
                      " control result)" if r["name"] == "baseline"
                      else control_label(r["hits"], r["total"], r["captured"]))
    D["slice_law"] = all(n == 10 * t - 1 for t, n in
                         D["ledger_b"]["base"]["per_t"])

    # ---- P7 recomputation ----
    D["p7"] = p7_recompute(fam)
    return D


# ---------------------------------------------------------------------------
# 14. the report
# ---------------------------------------------------------------------------


def print_report(D, axes_ok) -> None:
    def ax(tag):
        return "MATCH" if axes_ok[tag] else "*** DISAGREEMENT ***"

    print("ROUND 35 / LANE F9 -- exact-arithmetic census.")
    print("TIER: EVIDENCE -- external exact computation, not a theorem.")
    print("No `.lean` compiled / imported / modified, no `.olean` read, nothing")
    print("enters the Lean trust base.")
    print()

    print("== 0. sources read (md5 = change detector, not authenticity) ==")
    for rel in FILES:
        f = D["files"][rel]
        print("  %-62s md5 %s lines %5d" % (rel, f["md5"], f["lines"]))
    print()

    print("== 1. definitions re-read from source (attested verbatim) ==")
    print("  LangtonsAnt.turn          line %3d : %s"
          % (D["ant"]["turn_line"], D["ant"]["turn_body"]))
    print("  Direction.right                : %s"
          % {d: D["ant"]["right"][d] for d in DIRS})
    print("  Direction.left                 : %s"
          % {d: D["ant"]["left"][d] for d in DIRS})
    print("  turn table (colour, heading)   : %s"
          % {k: D["turn_probe"][k] for k in
             [(c, d) for c in (0, 1) for d in DIRS]})
    print("  Structural34Q1.lamPQ           : lamPQ 7 13 = %s"
          % {d: D["lam_arms"][d] for d in DIRS})
    print("  lamPQ probe (43,39)/(43,40)    : %s / %s"
          % ({d: D["lam_probe"][(43, 39, d)] for d in DIRS},
             {d: D["lam_probe"][(43, 40, d)] for d in DIRS}))
    for nm in ("Width", "MatchAt", "pref", "CutFree", "prefBlock",
               "a296_evOd", "a296_toBlock", "a296_cutFreeBelowDec",
               "a296_cutFreeList", "a296_cutFreeCountingObligation"):
        rec = D["bodies"][nm]
        body = rec["body"]
        shown = body if len(body) <= 168 else body[:165] + "..."
        print("  %-26s line %4d : %s"
              % (os.path.basename(rec["rel"]) + ":" + nm, rec["line"], shown))
    print("  the obligation this round refutes, verbatim:")
    print("    %s" % D["bodies"]["a296_cutFreeCountingObligation"]["body"])
    print()

    # ------------------------------- AXIS 1 -------------------------------
    A1 = D["axis1"]
    print("== AXIS 1. A306's arithmetic core: the a296 `C < 2` obligation ==")
    print("  `|cutFree 5 L|` recomputed exactly for L = 0..%d by route r3"
          % L_FULL_HI)
    print("  (an integer automaton DP over the 8-bit prefix classes), and")
    print("  independently by r1/r2 on the ranges they cover (section 2).")
    print("    |cutFree 5 L| for L = 0..12 : %s"
          % [CNT[L] for L in range(0, 13)])
    print("    density |cutFree 5 L| / 2^L  : %s"
          % [str(D["density"][L]) for L in range(0, 13)])
    print("  the COUNT is exactly 2^L (density 1) for L <= 3 -- no width-2"
          " match exists")
    print("  yet: a width-2")
    print("  prefix needs 4 bits -- density exactly 3/4 for 4 <= L <= 7, and"
          " exactly 43/64")
    print("  for every L >= 8.")
    print("  (43/64 is why the rate is 2: any positive density at 2^L growth"
          " forces a/b >= 2.)")
    print()
    print("  (1a) EVERY reduced a/b in (0,2) with b <= %d, commissioned"
          " window L in [%d,%d]:"
          % (B_BOUND, L_AX1_LO, L_AX1_HI))
    print("    cell = `a : first_break_L in [8,40] (sign of the difference at"
          " L = 8)`")
    print("           then `(first_break_L over the full horizon L >= 0)`;"
          " all exact integers.")
    byb: dict[int, list] = {}
    for r in A1["pairs"]:
        byb.setdefault(r["b"], []).append(r)
    for b in sorted(byb):
        cells = "  ".join(
            "%d:%s(%s) (%s)"
            % (r["a"], r["fb_win"],
               {1: "+", -1: "-", 0: "0"}[r["sign_at_8"]], r["fb_all"])
            for r in byb[b])
        print("    %2d  %s" % (b, cells))
    print("    pairs checked: %d" % A1["n_pairs"])
    print("    sign at L = 8 is + for %d pairs, - for %d: the survivors are"
          " exactly the ratios"
          % (sum(1 for r in A1["pairs"] if r["sign_at_8"] > 0),
             sum(1 for r in A1["pairs"] if r["sign_at_8"] < 0)))
    print("    closest to 2, i.e. a/b > 172^(1/8) = 1.8957.. : %s"
          % [(r["a"], r["b"]) for r in A1["pairs"] if r["sign_at_8"] < 0])
    print("    pairs with NO break in [8,40]: %s"
          % ([(r["a"], r["b"]) for r in A1["any_none_win"]] or "none"))
    print("    pairs with NO break over L >= 0: %s"
          % ("none" if A1["all_break_all"] else "SOME -- see above"))
    print("    every pair breaks at L = 1 over the full horizon: %s"
          % A1["all_fb_all_one"])
    print()
    print("  (1b) WHY L = 1 already settles it (the exact arithmetic, no"
          " enumeration needed):")
    print("    |cutFree 5 1| = 2, so the obligation at L = 1 reads")
    print("    2 * b <= a, i.e. a >= 2b -- which contradicts a < 2b."
          "  So for EVERY")
    print("    (a,b) admitted by the obligation the hypothesis is violated at"
          " L = 1.")
    print("    The L >= 8 tail gives a SECOND, independent refutation:")
    print("    |cutFree 5 L| * b^L / a^L = (43/64) * (2b/a)^L, unbounded for"
          " every a < 2b.")
    print("    Measured: the largest a for each b (a = 2b-1) still breaks in"
          " [8,40] for")
    print("    every b <= %s; the smallest b with NO break inside the window is"
          " b = %s."
          % (B_WINDOW, A1["first_b_no_window_break"]))
    print("    edge family (2b-1)/b, first_break in [8,40] vs over all L:")
    for r in A1["edge"]:
        if r["b"] in (1, 2, 3, 4, 5, 8, 11, 12, 20, 30, 40, 50, 51, 55, 60):
            print("      b=%2d a=%3d : window %s   all %s"
                  % (r["b"], r["a"], r["fb_win"], r["fb_all"]))
    print("    (UNVERIFIED beyond b = 60: no claim is made about b > 60.)")
    print()
    print("  (1c) the C = 2 boundary: is anything <= 0 for a = 2b?  MEASURED:")
    print("    b   max_L(|cutFree 5 L|*b^L - a^L)   argmax   zeros")
    for r in A1["c2"]:
        print("    %2d  %28d   L=%2d     %s"
              % (r["b"], r["max_diff"], r["argmax"], r["zeros"]))
    print("    every max is %d (i.e. <= 0, no break) : %s"
          % (A1["c2_max"], A1["c2_all_nonpositive"]))
    print("    the maximum is attained exactly on L in {0,1,2,3}, where"
          " |cutFree 5 L| = 2^L, so")
    print("    the difference is b^L * (|cutFree 5 L| - 2^L) = 0.  It is NEVER"
          " positive.")
    print("    Strictness is therefore on the right side of the boundary and"
          " the failure for")
    print("    a < 2b is not a rounding artefact: the equality L <= 3 case is"
          " the ONLY")
    print("    non-strict regime, and it is excluded by a < 2b.")
    print()
    print("  UNVERIFIED beyond L = 40: this lane makes no measurement there."
          "  (The A304")
    print("  closed form is a kernel theorem for every L >= 8, and the DP is an"
          " exact")
    print("  automaton; but the 8-bit abstraction is brute-force cross-checked"
          " only up to")
    print("  L = 18, so nothing above L = 40 is claimed here.)")
    print()
    print("  (1d) ratios at or above 2 (NOT admitted by the obligation) must"
          " NOT break:")
    print("    pairs checked (a/b >= 2, b <= %d): %d ; any break: %s"
          % (B_BOUND, A1["n_above"],
             [r for r in A1["above"] if r["fb_all"] is not None] or "none"))
    print()
    print("  (1e) SUPPLEMENTARY, same refutation for other n (not"
          " commissioned; L = 12..14):")
    print("    n   |cutFree n 12|  |cutFree n 13|  |cutFree n 14|   density"
          " at L=12")
    for n in sorted(D["sweep"]):
        s = D["sweep"][n]
        print("    %2d  %14d %15d %15d   %s"
              % (n, s[12], s[13], s[14], s["density12"]))
    print("    n = 5 and n = 6 agree everywhere because a width-5 match is"
          " impossible: odd")
    print("    widths 1, 3, 5 match this many of the 4096 words at L = 12: %s"
          % D["odd_widths"])
    print("  C_LT_2_REFUTED=%s" % ("yes" if A1["refuted"] else "no"))
    print("  AXIS 1 VERDICT: %s" % ax("a306core"))
    print()

    # ------------------------------- AXIS 2 -------------------------------
    A2 = D["axis2"]
    print("== AXIS 2. a FOURTH route to the cutFree closed form, L = %d..%d =="
          % (L_AX2_LO, L_AX2_HI))
    print("  routes:  r1 = literal 4-tuples of rows, full MatchAt (4 separate")
    print("                equations, all four rows kept distinct);")
    print("           r2 = bit-mask enumeration of all 2^L words;")
    print("           r2b = the A304b local two-pattern form (k=2 on bits 0..3,")
    print("                k=4 on bits 0..7) -- a cross-check, not the route;")
    print("           r3 = integer automaton DP, state = (ev[:4], od[:4]),")
    print("                i.e. the equivalence class of the first 8 bits.")
    print("  r1 agrees with r2 on L = %d..14 : %s"
          % (L_AX2_LO, D["route_agree_12"]))
    print("  r2 agrees with r3 on L = 0..18   : %s" % D["route_agree_23"])
    print("  r2b agrees with r2 on L = %d..16 : %s"
          % (L_AX2_LO, all(D["route_agree_2b"].values())))
    print("    L   r3 count    published    verdict")
    for L in range(L_AX2_LO, L_AX2_HI + 1):
        got, want = A2["table"][L], A2["expect"][L]
        print("    %2d  %9d  %11d    %s"
              % (L, got, want, "MATCH" if got == want else "*** MISMATCH ***"))
    print("  published forms: 3*2^L/4 on 4 <= L <= 7, 43*2^(L-6) on L >= 8,")
    print("  equivalently 172*2^(L-8).  Row-by-row agreement: %s"
          % all(A2["table"][L] == A2["expect"][L] for L in A2["table"]))
    print("  doubling law ratio count(L+1)/count(L) on L = 8..%d : %s"
          % (L_AX2_HI, [str(D["ratio_ge8"][L]) for L in sorted(D["ratio_ge8"])]))
    print("  the non-doubling step below L = 8: L = %s"
          % [L for L in sorted(D["ratio"]) if D["ratio"][L] != 2])
    print("  the DP has %d distinct states at L = 8 and %d at L = 20"
          " (= 2^8, the whole"
          % (A2["states_at_8"], A2["states_at_20"]))
    print("  8-bit window is reachable and the state space saturates there).")
    print()
    print("  MINIMALITY of the 8-bit window (numerical evidence, not a proof):")
    print("    L   mixed 7-bit classes   mixed 6-bit classes")
    for L in sorted(A2["mixed"]):
        print("    %2d  %21d  %21d" % (L, A2["mixed"][L]["p7"],
                                       A2["mixed"][L]["p6"]))
    print("    ('mixed' = prefix classes containing BOTH verdicts; a nonzero")
    print("     count at every L in 8..14 shows 7 bits are NOT enough.)")
    print("    7 bits sufficient anywhere on 8..14 : %s"
          % A2["all_seven_bit_sufficient"])
    mp = A2["min_pair"]
    print("    smallest counterexample pair at L = 8 (bit 0 = c0, first bit"
          " first):")
    print("      c0..c7 = %s  -> cutFree = %s"
          % (mp["bits"][0], mp["verdicts"][0]))
    print("      c0..c7 = %s  -> cutFree = %s"
          % (mp["bits"][1], mp["verdicts"][1]))
    print("      they agree on the first 7 bits (key = %d) and differ only in"
          " bit 7, the" % mp["key"])
    print("      8th bit, which is od[3] and is the last input of the width-4")
    print("      condition `cnt([b1,b3,b5,b7]) = 2`.  So the window is exactly"
          " 8 bits:")
    print("      7 bits are insufficient (measured above) and 8 bits suffice")
    print("      (r3 == r2 on every L <= 18, and 256 states at L = 8 and 20).")
    print("  UNVERIFIED beyond L = 20: not recomputed in this round.  The DP"
          " would stay exact")
    print("  (it is a finite automaton with 256 states), but the abstraction's")
    print("  correctness is only brute-force tested to L = 18.")
    print("  AXIS 2 VERDICT: %s" % ax("cutfree4"))
    print()

    # ------------------------------- AXIS 3 -------------------------------
    LA = D["ledger_a"]
    print("== AXIS 3. LIVENESS: controls that change the COUNTED OBJECT ==")
    print("  Ledger A -- word census at L = %d, universe = %d words."
          % (LA["L"], LA["universe"]))
    print("  baseline count %d / %d."
          % (LA["rows"][0]["hits"], LA["total"]))
    print("  %-16s %7s %7s %9s  %s" % ("control", "hits", "total", "captured",
                                       "label / what is counted"))
    for r in LA["rows"]:
        print("  %-16s %7d %7d %9d  %s"
              % (r["name"], r["hits"], r["total"], r["captured"], r["label"]))
        if r["novel"]:
            print("  %-16s %s" % ("", "-> " + r["what"]))
    live_a = [r for r in LA["rows"]
              if r["novel"] and 0 < r["captured"] < LA["total"]
              and 0 < r["hits"] < LA["total"]]
    dead_a = [r for r in LA["rows"]
              if r["novel"] and (r["captured"] == 0
                                 or r["captured"] == LA["total"]
                                 or r["hits"] == 0 or r["hits"] == LA["total"])]
    print("  controls with 0 < captured < total : %d  %s"
          % (len(live_a), [r["name"] for r in live_a]))
    print("  DEAD / SATURATED controls (kept, printed, not deleted) : %s"
          % [(r["name"], r["label"]) for r in dead_a])
    print("  note `reversed_word`: its COUNT equals the baseline count (%d) by"
          % LA["rows"][0]["hits"])
    print("    bijectivity of reversal, yet it captures %d verdict differences"
          % [r["captured"] for r in LA["rows"] if r["name"] == "reversed_word"][0])
    print("    -- i.e. a control can be live at the verdict level while the"
          " total is invariant.")
    print("  note `n6_gate` is DEAD by a MEASURED structural reason, not by a"
          " label change:")
    print("    the extra arm is width 5 (odd), and odd widths match 0 words."
          "  The same")
    print("    reason makes `k1234`-style widening dead; only the width-6 arm"
          " in `k1to8`")
    print("    fires (%d words at L = %d have a width-6 match)."
          % (D["k6_matches_L12"], L_CENSUS))
    print()
    LB = D["ledger_b"]
    b0 = D["ledger_b"]["base"]
    print("  Ledger B -- family-19 band-1 trajectory census, t in [%d,%d],"
          " band-1 slice" % (T_LO, T_HI))
    print("  size 10t-1 (measured law holds: %s), tests %d, baseline hits %d."
          % (D["slice_law"], b0["total"], b0["hits"]))
    print("  %-16s %8s %8s %9s  %s" % ("control", "hits", "total", "captured",
                                       "label"))
    for r in LB["rows"]:
        print("  %-16s %8d %8d %9d  %s"
              % (r["name"], r["hits"], r["total"], r["captured"], r["label"]))
        if r["name"] != "baseline":
            print("  %-16s -> %s" % ("", r["what"]))
    live_b = [r for r in LB["rows"]
              if r["name"] != "baseline" and 0 < r["captured"] < r["total"]]
    print("  controls with 0 < captured < total : %d  %s"
          % (len(live_b), [r["name"] for r in live_b]))
    print()
    print("  DEAD-CONTROL LEDGER (the round-33/34 lesson, re-measured):")
    rv = [r for r in LB["rows"] if r["name"] == "reverse_turn"][0]
    print("    reverse_turn : %d hits of %d, captured %d -- DEAD."
          % (rv["hits"], rv["total"], rv["captured"]))
    print("      reason: turn(c,.) is a bijection of the four headings for each")
    print("      colour, so reversing it only permutes the eight"
          " (colour,heading) pairs.")
    print("      The multiset {+a,+a,+b,+b,-a,-a,-b,-b} of increments is"
          " invariant, so the")
    print("      count CANNOT move.  This is a relabelling, not a control.")
    iz = [r for r in LB["rows"] if r["name"] == "inc_zero"][0]
    print("    inc_zero     : %d hits of %d, captured %d -- SATURATED."
          % (iz["hits"], iz["total"], iz["captured"]))
    print("      reason: deleting the increments makes every successor equal to")
    print("      L, which is always in its own band; all-or-nothing, so it"
          " proves the")
    print("      counter runs but cannot grade a near miss.")
    print("    all_true (ledger A) : %d hits of %d -- SATURATED by"
          " construction."
          % ([r["hits"] for r in LA["rows"] if r["name"] == "all_words"][0],
             LA["total"]))
    print("    complement_gate (ledger A) : captured %d = total %d --"
          " SATURATED (it flips"
          % ([r["captured"] for r in LA["rows"]
              if r["name"] == "complement_gate"][0], LA["total"]))
    print("      every verdict, so it is an all-or-nothing control even though"
          " its hit")
    print("      count %d is strictly between 0 and %d)."
          % ([r["hits"] for r in LA["rows"]
              if r["name"] == "complement_gate"][0], LA["total"]))
    print("  UNVERIFIED beyond t = 200: the trajectory census is not extended")
    print("  past t = 200, and nothing here constrains the full q=9 table")
    print("  (which is not in any file this lane hashed; see the note in"
          " research/F9_ROUND35.md).")
    print("  AXIS 3 VERDICT: %s" % ax("liveness"))
    print()

    # ------------------------------- P7 -----------------------------------
    P7 = D["p7"]
    print("== P7 recomputation: family-19 q = 9 clause table (CaseI98) ==")
    print("  q = 9: a98 = %s ; b98 = %s ; m98 = %s"
          % (D["fam"]["a_body"], D["fam"]["b_body"], D["fam"]["m_body"]))
    print("         k98 = %s" % D["fam"]["k_body"])
    print("  the twelve clause bodies are read from source and re-evaluated;"
          " each is")
    print("  checked against the template `k98 t L = 1 and j*t <= o and"
          " o <= m98 t + 1 + j*t`")
    print("  with o = L - (10t - 1), j = run index.  Template matched"
          " verbatim for all 12: %s" % all(P7["template_ok"].values()))
    print("  the mini reader re-parses every clause BODY from the source text"
          " (with `k98`/")
    print("  `m98` expanded from their own bodies) and agrees with the"
          " template arithmetic")
    print("  at all %d sample points: %s"
          % (len(P7["sample"]), all(a == b for a, b in P7["sample"].values())))
    print("  clause list lengths (east/north/west/south) : %s"
          % {k: len(v) for k, v in P7["lists"].items()})
    print("  pred98_clause_count = %d   [MEASUREMENT -- COUNTING, NOT"
          " COMPLETENESS]" % P7["clause_count"])
    print("    (the source states `COUNTING, NOT COMPLETENESS` itself; this"
          " file contains")
    print("     only the coarse band-1 prefix, so the number classifies"
          " nothing beyond it)")
    print("  FAM19_TMIN (12 published band-1 clauses) = %d   [MEASUREMENT]"
          % P7["tmin_pub"])
    print("    measured by a FULL scan of the band-1 slice at every t in"
          " [%d,%d]:" % (T_LO_RAW, T_HI))
    print("    clauses empty at some t : %s"
          % ({k: v for k, v in sorted(P7["empty"].items()) if v} or "none"))
    print("    so the published prefix imposes NO t-minimum of its own; the"
          " value 3 is")
    print("    the horizon `t >= 3` of the standing hypothesis, not a kill.")
    print("  FAM19_TMIN (full q=9 table) = %s   [EXTRAPOLATION]"
          % P7["tmin_full"])
    print("    why it is an EXTRAPOLATION and not a measurement:")
    print("      m98 t at t = 3..6 : %s"
          % [D["fam"]["m"](t) for t in range(3, 7)])
    print("      a full-table clause of shape `o <= m98 t + c` with c <= -1 is"
          " EMPTY")
    print("      exactly when m98 t = 0, i.e. at t = 3 and t = 4; the first t"
          " >= 4 with")
    print("      m98 t >= 1 is %s.  No such clause exists in the file (all 12"
          " carry the"
          % P7["tmin_full"])
    print("      guard `k98 t L = 1`), so the value is inherited by shape from")
    print("      families 17/18, not measured here.")
    print("      the looser shape `o <= m98 t` (c = 0) is first non-empty at"
          " t = %s, and it" % P7["loose"])
    print("      degenerates to the single offset o = 0 at t = 4 -- non-empty."
          "  That is the")
    print("      whole difference between the two readings.")
    print("  t = 4 witness table recomputed (P7 published 43/47/51/55): %s"
          % {k: v for k, v in sorted(P7["t4"].items())})
    print("  UNVERIFIED beyond t = 200 (and for any band other than band 1: the")
    print("  file contains no such clause, so their emptiness is not measured"
          " at all).")
    print("  AXIS P7 VERDICT: %s" % ax("p7"))
    print()


# ---------------------------------------------------------------------------
# 15. self-tests
# ---------------------------------------------------------------------------


TESTS: list[dict] = []
AXES: list[dict] = []


def check(kind: str, name: str, ok, detail="") -> bool:
    ok = bool(ok)
    TESTS.append({"kind": kind, "name": name, "ok": ok, "detail": str(detail)})
    if not ok:
        print("   FAIL [%s] %s   %s" % (kind, name, detail))
    return ok


def mark_axis(tag: str, ok, detail="") -> bool:
    AXES.append({"tag": tag, "ok": bool(ok), "detail": str(detail)})
    return bool(ok)


def run_tests(D) -> bool:
    A1, A2, LA, LB, P7 = (D["axis1"], D["axis2"], D["ledger_a"],
                          D["ledger_b"], D["p7"])

    # ============ POS: source attestations ============
    check("POS", "turn body is `if black then d.left else d.right`",
          D["ant"]["turn_body"] == "if black then d.left else d.right",
          D["ant"]["turn_body"])
    check("POS", "Direction.right / left were parsed as complete cycles",
          sorted(D["ant"]["right"]) == sorted(DIRS)
          and sorted(D["ant"]["left"]) == sorted(DIRS)
          and sorted(set(D["ant"]["right"].values())) == sorted(DIRS)
          and sorted(set(D["ant"]["left"].values())) == sorted(DIRS),
          (D["ant"]["right"], D["ant"]["left"]))
    check("POS", "the turn table is left on black and right on white",
          D["turn_probe"] == {(0, "north"): "east", (0, "east"): "south",
                              (0, "south"): "west", (0, "west"): "north",
                              (1, "north"): "west", (1, "east"): "north",
                              (1, "south"): "east", (1, "west"): "south"},
          D["turn_probe"])
    check("POS", "lamPQ arms are east:p north:q west:-p south:-q (parsed)",
          D["lam_arms"] == {"east": 7, "north": 13, "west": -7, "south": -13},
          D["lam_arms"])
    check("POS", "lamPQ (43,39) over the four headings is (+p,+q,-p,-q)",
          all(D["lam_probe"][(p, q, d)]
              == {"east": p, "north": q, "west": -p, "south": -q}[d]
              for p in (43, 44) for q in (39, 40) for d in DIRS))
    mt = D["bodies"]["MatchAt"]["body"]
    check("POS", "MatchAt body attests Width on all four rows and the four"
                 " linear equations",
          "Width M B0" in mt and "B0.ones = M + B3.sgn" in mt
          and "B1.ones = M + B2.sgn" in mt and "B2.ones = M - B0.sgn" in mt
          and "B3.ones = M - B1.sgn" in mt, mt)
    cf = D["bodies"]["CutFree"]["body"]
    check("POS", "CutFree body attests the strict half-width-5 prefix scan"
                 " `1 <= k`, `k < 5`",
          "k < 5" in cf and "MatchAt" in cf and "pref B" in cf, cf)
    check("POS", "the a296 obligation body is verbatim"
                 " `exists a b, b>0 and a<2b and forall n L,"
                 " |cutFree n L|*b^L <= a^L`",
          D["bodies"]["a296_cutFreeCountingObligation"]["body"]
          == "∃ (a b : Nat), b > 0 ∧ a < 2 * b ∧ ∀ (n L : Nat),"
             " (a296_cutFreeList n L).length * b ^ L ≤ a ^ L",
          D["bodies"]["a296_cutFreeCountingObligation"]["body"])
    check("POS", "a304_cutFree_count_closed states 43 * 2^(L-6) for L >= 8",
          "43 * 2 ^ (L - 6)" in D["bodies"]["a304_cutFree_count_closed"]["body"],
          D["bodies"]["a304_cutFree_count_closed"]["body"])
    check("POS", "a305_equality_region states the 3*2^L/4 region (in the"
                 " cross-multiplied form `|cutFree 5 L| * 4 = 3 * 2^L`)",
          "3 * 2 ^ L" in D["bodies"]["a305_equality_region"]["body"]
          and ".length * 4" in D["bodies"]["a305_equality_region"]["body"],
          D["bodies"]["a305_equality_region"]["body"])
    check("POS", "a298_matchAt_uniform_iff attests the four-field uniform"
                 " criterion",
          "p.ev.length = k" in D["bodies"]["a298_matchAt_uniform_iff"]["body"]
          and "A219.cnt p.ev = A219.cnt p.od"
          in D["bodies"]["a298_matchAt_uniform_iff"]["body"],
          D["bodies"]["a298_matchAt_uniform_iff"]["body"])
    check("POS", "every source file is a non-trivial Lean/py text",
          all(f["lines"] > 40 and len(f["md5"]) == 32
              for f in D["files"].values()),
          {k: v["lines"] for k, v in D["files"].items()})

    # ============ POS: the four routes ============
    check("POS", "route r1 (literal MatchAt on 4-tuple blocks) agrees with"
                 " route r2 on L = 4..14", D["route_agree_12"],
          {L: (D["routes"]["r1"][L], D["routes"]["r2"][L])
           for L in D["routes"]["r1"]
           if D["routes"]["r1"][L] != D["routes"]["r2"][L]})
    check("POS", "route r2 (bit masks) agrees with route r3 (automaton DP) on"
                 " L = 0..18", D["route_agree_23"],
          {L: (D["routes"]["r2"][L], D["routes"]["r3"][L])
           for L in D["routes"]["r2"]
           if D["routes"]["r2"][L] != D["routes"]["r3"][L]})
    check("POS", "route r2b (the A304b two-pattern form) agrees with r2 on"
                 " every L in 4..16", all(D["route_agree_2b"].values()),
          {L: v for L, v in D["route_agree_2b"].items() if not v})
    check("POS", "|cutFree 5 L| = 2^L on 0 <= L <= 3",
          all(CNT[L] == 2 ** L for L in range(0, 4)),
          [CNT[L] for L in range(0, 4)])
    check("POS", "|cutFree 5 L| = 3*2^L/4 on 4 <= L <= 7",
          all(CNT[L] == 3 * 2 ** L // 4 for L in range(4, 8)),
          [CNT[L] for L in range(4, 8)])
    check("POS", "|cutFree 5 L| = 43*2^(L-6) on 8 <= L <= 40",
          all(CNT[L] == 43 * 2 ** (L - 6) for L in range(8, L_FULL_HI + 1)))
    check("POS", "the L = 8 value is 172 and the first seven published"
                 " numerals are 12,24,48,96,172,344,688",
          [CNT[L] for L in range(4, 11)] == [12, 24, 48, 96, 172, 344, 688],
          [CNT[L] for L in range(4, 11)])
    check("POS", "the ratio count(L+1)/count(L) is exactly 2 for every L in"
                 " 8..%d" % L_AX2_HI,
          all(D["ratio_ge8"][L] == 2 for L in D["ratio_ge8"]),
          {L: str(v) for L, v in D["ratio_ge8"].items()})

    # ============ POS: axis 1 ============
    check("POS", "the obligation's hypothesis fails at L = 1 for every"
                 " admitted (a,b): first_break over L >= 0 is 1 everywhere",
          A1["all_fb_all_one"],
          [r for r in A1["pairs"] if r["fb_all"] != 1][:3])
    check("POS", "C_LT_2_REFUTED is yes (every reduced a/b in (0,2), b <= %d,"
                 " breaks)" % B_BOUND, A1["refuted"])
    check("POS", "every admitted pair breaks inside the commissioned window"
                 " L in [8,40] too", not A1["any_none_win"],
          [(r["a"], r["b"]) for r in A1["any_none_win"]])
    check("POS", "the C = 2 boundary does NOT break: max difference is exactly"
                 " 0 and never positive",
          A1["c2_all_nonpositive"] and A1["c2_max"] == 0,
          [(r["b"], r["max_diff"], r["argmax"]) for r in A1["c2"]])
    check("POS", "the C = 2 maximum is attained exactly on L in {0,1,2,3}",
          all(r["zeros"] == [0, 1, 2, 3] for r in A1["c2"]),
          [r["zeros"] for r in A1["c2"]][:3])
    check("POS", "ratios a/b >= 2 do NOT break on L in [0,40] (so the"
                 " boundary is exactly 2)", A1["above_no_break"],
          [r for r in A1["above"] if r["fb_all"] is not None][:3])
    check("POS", "the edge family (2b-1)/b breaks inside [8,40] for every"
                 " b <= %d" % B_WINDOW,
          A1["first_b_no_window_break"] == B_WINDOW + 1,
          A1["first_b_no_window_break"])
    check("POS", "n = 5 and n = 6 give the same census at L = 12,13,14 (a"
                 " width-5 match is impossible)",
          all(D["sweep"][5][L] == D["sweep"][6][L] for L in (12, 13, 14)),
          (D["sweep"][5], D["sweep"][6]))
    check("POS", "the density |cutFree n 12|/4096 is strictly positive for"
                 " every n in 2..8 (so the C<2 refutation is not special to"
                 " n = 5)",
          all(D["sweep"][n]["density12"] > 0 for n in D["sweep"]),
          {n: str(D["sweep"][n]["density12"]) for n in sorted(D["sweep"])})

    # ============ POS: axis 2 ============
    check("POS", "the r3 table matches the published numerals row by row on"
                 " L = 4..20",
          all(A2["table"][L] == A2["expect"][L] for L in A2["table"]),
          {L: (A2["table"][L], A2["expect"][L]) for L in A2["table"]
           if A2["table"][L] != A2["expect"][L]})
    check("POS", "the DP state space saturates at 2^8 = 256 classes at L = 8",
          A2["states_at_8"] == 256, A2["states_at_8"])
    check("POS", "the DP still has exactly 256 classes at L = 20",
          A2["states_at_20"] == 256, A2["states_at_20"])
    check("POS", "7-bit prefixes are NOT sufficient: mixed classes exist at"
                 " every L in 8..14",
          all(A2["mixed"][L]["p7"] > 0 for L in A2["mixed"]),
          {L: A2["mixed"][L]["p7"] for L in A2["mixed"]})
    check("POS", "the smallest mixed 7-bit class is key 7 with words"
                 " 11100000 (cut-free) and 11100001 (cut)",
          A2["min_pair"]["key"] == 7
          and A2["min_pair"]["bits"] == ["11100000", "11100001"]
          and A2["min_pair"]["verdicts"] == [True, False],
          A2["min_pair"])
    check("POS", "the same pair is mixed at every L in 8..14 (it is a prefix"
                 " pair, so the witness is not an artefact of L = 8)",
          all(r2_verdict(7, L) != r2_verdict(7 | (1 << 7), L)
              for L in range(8, 15)),
          [L for L in range(8, 15) if r2_verdict(7, L) == r2_verdict(135, L)])

    # ============ POS: axis 3 ledgers ============
    base_a = LA["rows"][0]["hits"]
    check("POS", "ledger A baseline is 2752 of 4096 at L = 12",
          base_a == 2752 and LA["total"] == 4096, (base_a, LA["total"]))
    live_a = [r for r in LA["rows"] if r["novel"] and r["name"] != "all_words"
              and 0 < r["captured"] < LA["total"]
              and 0 < r["hits"] < LA["total"]]
    check("POS", "ledger A has at least 4 controls with 0 < captured < total"
                 " and 0 < hits < total", len(live_a) >= 4,
          [(r["name"], r["hits"], r["captured"]) for r in live_a])
    check("POS", "every ledger A control changes the counted object (the"
                 " description differs and only reverse_turn-style relabelling"
                 " is absent)",
          len({r["what"] for r in LA["rows"]}) == len(LA["rows"]),
          [r["what"] for r in LA["rows"]])
    check("POS", "ledger A prints a label for every control",
          all(r["label"] for r in LA["rows"]))
    rw = [r for r in LA["rows"] if r["name"] == "reversed_word"][0]
    check("POS", "the reversed-word control is live (captured > 0) while its"
                 " total count equals the baseline",
          rw["hits"] == base_a and rw["captured"] > 0, rw)
    b0 = LB["base"]
    check("POS", "ledger B baseline has 0 hits over 1605944 tests (the q=9"
                 " no-self-loop law, measured)",
          b0["hits"] == 0 and b0["total"] == 1605944, (b0["hits"], b0["total"]))
    check("POS", "the family-19 band-1 slice size is exactly 10t-1 at every t",
          D["slice_law"], b0["per_t"][:3])
    live_b = [r for r in LB["rows"] if r["name"] != "baseline"
              and 0 < r["captured"] < r["total"]]
    check("POS", "ledger B has 4 controls with 0 < captured < total"
                 " (inc_plus_one, mag_b_1, band_shift1, band12)",
          len(live_b) == 4, [(r["name"], r["captured"]) for r in live_b])
    inc = [r for r in LB["rows"] if r["name"] == "inc_plus_one"][0]
    check("POS", "inc_plus_one captures exactly 394 = 2 per horizon (the"
                 " -b arm lands on the band-1 lower edge)",
          inc["hits"] == 394 and inc["captured"] == 394,
          (inc["hits"], inc["captured"]))
    mag = [r for r in LB["rows"] if r["name"] == "mag_b_1"][0]
    check("POS", "mag_b_1 captures 802184", mag["captured"] == 802184,
          mag["captured"])
    bs = [r for r in LB["rows"] if r["name"] == "band_shift1"][0]
    b12 = [r for r in LB["rows"] if r["name"] == "band12"][0]
    check("POS", "band_shift1 captures 394 and band12 captures 762784",
          bs["captured"] == 394 and b12["captured"] == 762784,
          (bs["captured"], b12["captured"]))
    check("POS", "exactly one ledger B CONTROL is DEAD and exactly one is"
                 " SATURATED, and both are labelled",
          [r["name"] for r in LB["rows"]
           if r["name"] != "baseline" and "DEAD" in r["label"]]
          == ["reverse_turn"]
          and [r["name"] for r in LB["rows"]
               if r["name"] != "baseline" and "SATURATED" in r["label"]]
          == ["inc_zero"],
          [(r["name"], r["label"]) for r in LB["rows"]])

    # ============ POS: P7 ============
    check("POS", "all twelve clause bodies are verbatim the published"
                 " template `k98 t L = 1 and j*t <= o and o <= m98 t + 1 + j*t`",
          all(P7["template_ok"].values()),
          {k: v for k, v in P7["template_ok"].items() if not v})
    check("POS", "the mini reader re-evaluates every clause body from the"
                 " source TEXT identically to the template arithmetic, at 48"
                 " sample points",
          all(a == b for a, b in P7["sample"].values()),
          {k: v for k, v in P7["sample"].items() if v[0] != v[1]})
    check("POS", "pred98_clause_count = 12 (3 + 3 + 3 + 3), recomputed from"
                 " the four list definitions", P7["clause_count"] == 12,
          {k: len(v) for k, v in P7["lists"].items()})
    check("POS", "the source's own `pred98_clause_count` statement says `= 12`",
          "= 12" in D["bodies"]["pred98_clause_count"]["body"],
          D["bodies"]["pred98_clause_count"]["body"])
    check("POS", "FAM19_TMIN for the 12 published band-1 clauses is 3"
                 " (MEASUREMENT: no clause is ever empty on t in [3,200])",
          P7["tmin_pub"] == 3
          and all(not v for v in P7["empty"].values()),
          {k: v for k, v in P7["empty"].items() if v})
    check("POS", "FAM19_TMIN for the full table is 5, i.e. the first t >= 4"
                 " with m98 t > 0", P7["tmin_full"] == 5, P7["tmin_full"])
    check("POS", "m98 3 = 0 and m98 4 = 0 and m98 5 = 2 (the whole reason the"
                 " two readings differ)",
          [D["fam"]["m"](t) for t in (3, 4, 5)] == [0, 0, 2],
          [D["fam"]["m"](t) for t in (3, 4, 5)])
    check("POS", "all twelve band-1 clauses are inhabited at t = 4, with the"
                 " witnesses P7 published (43, 47, 51, 55)",
          P7["t4"] == {"clauseE_b1_r1": 43, "clauseE_b1_r2": 47,
                       "clauseE_b1_r3": 51, "clauseW_b1_r1": 43,
                       "clauseW_b1_r2": 47, "clauseW_b1_r3": 51,
                       "clauseN_b1_r2": 47, "clauseN_b1_r3": 51,
                       "clauseN_b1_r4": 55, "clauseS_b1_r2": 47,
                       "clauseS_b1_r3": 51, "clauseS_b1_r4": 55}, P7["t4"])
    check("POS", "every clause has a witness at every t in [4,200] (the"
                 " witness list is complete, not truncated)",
          all(len(v) == T_HI - T_LO_RAW + 1 for v in P7["witnesses"].values()),
          {k: len(v) for k, v in P7["witnesses"].items()})
    check("POS", "k98 is the four-arm band function: k98 4 39 = 1 and"
                 " k98 4 38 = 0 and k98 4 78 = 2",
          [D["fam"]["k"](4, L) for L in (38, 39, 77, 78)] == [0, 1, 1, 2],
          [D["fam"]["k"](4, L) for L in (38, 39, 77, 78)])

    # ============ NEG: controls that must fail ============
    check("NEG", "|cutFree 5 4| is NOT 2^4 (the density is not 1 past L = 3)",
          CNT[4] != 2 ** 4, (CNT[4], 2 ** 4))
    check("NEG", "|cutFree 5 20| is NOT 2^20 (the density is not 1 at all)",
          CNT[20] != 2 ** 20, (CNT[20], 2 ** 20))
    check("NEG", "a/b = 1 (a = b) breaks -- the obligation is not vacuous"
                 " for small C", first_break(1, 1, 0, L_FULL_HI, CNT) == 1,
          first_break(1, 1, 0, L_FULL_HI, CNT))
    check("NEG", "a/b = 3/2 breaks inside the window",
          first_break(3, 2, L_AX1_LO, L_AX1_HI, CNT) is not None,
          first_break(3, 2, L_AX1_LO, L_AX1_HI, CNT))
    check("NEG", "a/b = 5/2 (above 2) never breaks -- the boundary really is 2",
          first_break(5, 2, 0, L_FULL_HI, CNT) is None,
          first_break(5, 2, 0, L_FULL_HI, CNT))
    check("NEG", "the commissioned window alone is NOT a complete refutation:"
                 " (2*51-1)/51 = 101/51 does not break inside [8,40]",
          first_break(101, 51, L_AX1_LO, L_AX1_HI, CNT) is None,
          first_break(101, 51, L_AX1_LO, L_AX1_HI, CNT))
    check("NEG", "odd widths 1, 3 and 5 match NO word at L = 12 (measured, so"
                 " the n=5 / n=6 coincidence is structural)",
          D["odd_widths"] == {1: 0, 3: 0, 5: 0}, D["odd_widths"])
    n6 = [r for r in LA["rows"] if r["name"] == "n6_gate"][0]
    check("NEG", "widening the gate to n = 6 is DEAD (captured 0) and is"
                 " labelled as such", n6["captured"] == 0 and "DEAD" in n6["label"],
          n6)
    check("NEG", "the reverse_turn control is DEAD (0 hits, 0 captured) and is"
                 " kept in the ledger, not deleted",
          [r for r in LB["rows"] if r["name"] == "reverse_turn"][0]["captured"]
          == 0
          and [r for r in LB["rows"] if r["name"] == "reverse_turn"][0]["hits"]
          == 0)
    check("NEG", "the inc_zero control is SATURATED (hits == total) and is not"
                 " counted as a liveness pass",
          [r for r in LB["rows"] if r["name"] == "inc_zero"][0]["hits"]
          == [r for r in LB["rows"] if r["name"] == "inc_zero"][0]["total"])
    check("NEG", "the all_words control is SATURATED and the complement_gate"
                 " flips every verdict -- neither is a liveness pass",
          [r for r in LA["rows"] if r["name"] == "all_words"][0]["hits"]
          == LA["total"]
          and [r for r in LA["rows"]
               if r["name"] == "complement_gate"][0]["captured"] == LA["total"])
    check("NEG", "the mini reader rejects malformed expressions instead of"
                 " guessing",
          _rejects(["1 +", "if", "(1, 2", "1 + + 2", "1 2 )", "* 3",
                    "iffy", "1 ≤"]))
    check("NEG", "the mini reader follows Lean's precedence: `1 + 2 * 3` is 7"
                 " and `- 2 * 3` is -6, and `/` is Euclidean on a positive"
                 " divisor",
          arith("1 + 2 * 3", {}) == 7 and arith("- 2 * 3", {}) == -6
          and arith("(- 3) / 2", {}) == -2 and arith("(- 3) % 2", {}) == 1,
          (arith("1 + 2 * 3", {}), arith("(- 3) / 2", {})))
    check("NEG", "the predicate reader binds `&&` looser than `<=`",
          predicate("1 ≤ 2 && 3 ≤ 4", {}) is True
          and predicate("1 ≤ 2 && 3 ≤ 2", {}) is False)
    check("NEG", "a wrong clause template gives a different predicate, so the"
                 " template attestation is not vacuous",
          clause_eval(D["fam"], 1, 4, 43) != clause_eval(D["fam"], 2, 4, 43)
          and clause_eval(D["fam"], 3, 4, 51) != clause_eval(D["fam"], 4, 4, 51),
          (clause_eval(D["fam"], 1, 4, 43),
           clause_eval(D["fam"], 2, 4, 43)))

    # ============ summary ============
    pos = [t for t in TESTS if t["kind"] == "POS"]
    neg = [t for t in TESTS if t["kind"] == "NEG"]
    passed = sum(1 for t in TESTS if t["ok"])
    pos_pass = sum(1 for t in pos if t["ok"])
    neg_pass = sum(1 for t in neg if t["ok"])
    print("assertions: %d PASS / %d total  (positive %d/%d, negative controls"
          " %d/%d)" % (passed, len(TESTS), pos_pass, len(pos), neg_pass,
                       len(neg)))
    print("SELFTEST_PASS=%d/%d" % (passed, len(TESTS)))
    print("C_LT_2_REFUTED=%s" % ("yes" if D["axis1"]["refuted"] else "no"))
    for a in AXES:
        print("AXIS %s: %s" % (a["tag"].upper(),
                               "MATCH" if a["ok"] else "*** DISAGREEMENT ***"))
    print("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return passed == len(TESTS) and all(a["ok"] for a in AXES)


def _rejects(bads) -> bool:
    n = 0
    for s in bads:
        try:
            arith(s, {})
        except MiniError:
            n += 1
    return n == len(bads)


# ---------------------------------------------------------------------------
# 16. entry point
# ---------------------------------------------------------------------------


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Round 35 / lane F9 -- exact-arithmetic census"
                    " (TIER: EVIDENCE).")
    ap.add_argument("--all", action="store_true",
                    help="print the full report, then the self-tests")
    ap.add_argument("--selftest", "--selftest-only", dest="selftest_only",
                    action="store_true",
                    help="run the checks and print only the summary")
    args = ap.parse_args(argv)
    if not (args.all or args.selftest_only):
        ap.print_help()
        return 2

    D = compute()

    A1, A2, LA, LB, P7 = (D["axis1"], D["axis2"], D["ledger_a"],
                          D["ledger_b"], D["p7"])
    mark_axis("a306core",
              A1["refuted"] and A1["all_fb_all_one"]
              and not A1["any_none_win"] and A1["c2_all_nonpositive"],
              {"C_LT_2_REFUTED": "yes", "pairs": A1["n_pairs"],
               "all break at L=1": A1["all_fb_all_one"]})
    mark_axis("cutfree4",
              all(A2["table"][L] == A2["expect"][L] for L in A2["table"])
              and A2["states_at_8"] == 256 and A2["states_at_20"] == 256
              and all(A2["mixed"][L]["p7"] > 0 for L in A2["mixed"]),
              {"L=4..20 all MATCH": True,
               "8-bit window states": A2["states_at_8"]})
    live_a = [r for r in LA["rows"]
              if r["novel"] and r["name"] != "all_words"
              and 0 < r["captured"] < LA["total"]
              and 0 < r["hits"] < LA["total"]]
    live_b = [r for r in LB["rows"] if r["name"] != "baseline"
              and 0 < r["captured"] < r["total"]]
    mark_axis("liveness", len(live_a) >= 2 and len(live_b) >= 2,
              {"ledgerA live": [r["name"] for r in live_a],
               "ledgerB live": [r["name"] for r in live_b]})
    mark_axis("p7",
              P7["clause_count"] == 12 and P7["tmin_pub"] == 3
              and P7["tmin_full"] == 5
              and all(not v for v in P7["empty"].values()),
              {"pred98_clause_count": 12, "TMIN band1": P7["tmin_pub"],
               "TMIN full": P7["tmin_full"]})

    axes_ok = {a["tag"]: a["ok"] for a in AXES}
    if args.all:
        print_report(D, axes_ok)
    ok = run_tests(D)
    if not ok:
        print("*** DISAGREEMENT *** failed axes: %s"
              % ([a["tag"] for a in AXES if not a["ok"]] or "none"))
        print("*** DISAGREEMENT *** failed assertions: %s"
              % [t["name"] for t in TESTS if not t["ok"]])
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
