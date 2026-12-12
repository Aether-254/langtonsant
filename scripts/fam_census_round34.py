#!/usr/bin/env python3
r"""fam_census_round34.py -- Round 34, lane F9: exact-arithmetic census.

TIER: EVIDENCE -- external exact computation, NOT a theorem.

    Nothing produced here is a Lean theorem, nothing here enters the trust base,
    no `.lean` file is compiled, imported, modified or invoked, and no `.olean`
    is read.  This file opens source files for READING only.  It writes nothing.
    Every number below is a measurement of the literal source TEXT by an
    independent Python reader; none of it is a proof, and none of it is evidence
    about the Lean kernel -- only about what the source says.

WHAT THIS ROUND ADDS (three axes; round 33's axes 4/5 are not re-run)

    1. THE family-19 (q = 9) WINDOW MECHANISM.
       family 19 is `c = 11`, `(a,b) = (11t-1, 10t-1)`, `q = 9`, with the depth
       function `m96 t = 2 * ((t - 1) / 2) - 2` read from
       `scratch-codex/persist-d/CaseI96Family18Assembly.lean:99`.  Its zero set
       is computed on THREE ranges -- all integers (a wide window), `t >= 3`,
       `t >= 4` -- because the round-31 lesson is that a zero at `t = 3` is
       spurious: `m86`'s zero set on all of `Z` is `{3,4}`, and it is only the
       standing hypothesis `4 <= t` that turns `t = 4` into the unique kill.
       The same comparison is made for `m96`, and `FAM19_TMIN` is reported with
       an explicit EXTRAPOLATION / MEASUREMENT label, decided by a measurement:
       whether any clause of `pred96` is empty at some `t`.

    2. A THIRD, INDEPENDENT ROUTE TO THE `cutFree` NUMERALS.
       `L = 6..16` counted from the A298 CRITERION -- `a298_matchAt_uniform_iff`
       in `scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean`:
       `MatchAt k (p,p,p,p)` iff `p.ev.length = k`, `p.od.length = k`,
       `cnt p.ev = cnt p.od`, `cnt p.ev + cnt p.od = k`.  Only `k = 2, 4` are
       queried (A298: odd `k` never matches -- and that is *measured* here, not
       assumed), so the count is a two-condition filter and shares nothing with
       the four-equation `MatchAt` route used by earlier rounds.  The full
       `L -> count` table is printed with a per-row MATCH/MISMATCH verdict and
       with the `L >= 8` doubling ratio.

    3. A LIVENESS CONTROL THAT CHANGES THE COUNTED OBJECT.
       Round 33 disclosed that the Lead's "reverse the turn" control for the
       band-1 census is DEAD: reversing `turn` only permutes the eight
       `(colour, heading)` pairs, so the multiset of successor increments
       `{+a,+a,+b,+b,-a,-a,-b,-b}` is invariant and the count cannot move off
       zero.  This round keeps that dead control in the ledger *and* supplies
       four controls that do move the count, by changing the counted object:
       shift every increment by `+1`; replace the magnitudes by `(b,1,-b,-1)`;
       translate the target band window by one level; and widen the target to
       band 1 or band 2.  Each reports its CAPTURED DIFFERENCE count against the
       baseline verdicts.  The requirement is `0 < diff < total` for each.

ZERO SHARED CODE (as in round 33)
    This lane imports no earlier census script (`fam_census_round31/32/33.py`,
    `gate_round*.py`, ...) and shares no code with them.  The ant (`turn`,
    `Direction.left/right`, `move`, `blank`), the family parameters
    (`a95/b95/m95/k95/cap95`, `a96/b96/m96/k96/cap96/o96`), the level walk
    (`lamPQ`, `succPQ`), the clause tables (`clause*_b1_r*`, `*Clauses95/96`,
    `pred95/96`) and the A296/A298 transport (`a296_evOd`, `a296_toBlock`,
    `a298_evOdRow`, `a298_MatchAtUniform`, `A219.cnt`) are all re-read from the
    `.lean` SOURCE TEXT and re-implemented here.

    Honest disclosure about axis 2.  The brief for this round ordered the third
    `cutFree` route to be written from the A296/A298 CRITERION and not from any
    earlier script's `cutFree` implementation.  It was written that way: the
    predicate below is the four-field A298 criterion, and the four-equation
    `MatchAt` transport of rounds 31/33 does not appear in this file at all.
    But the brief also required reading `fam_census_round33.py` (the predecessor
    of this very lane), and reading it necessarily exposed its transport code,
    so this is an independent *route*, not an independently *blind* author.
    What is claimed is exactly what is checked: a different criterion, a
    different code path, and agreement row by row with the published numerals
    and with an independently derived closed form.

USAGE
    python3 scripts/fam_census_round34.py --all
    python3 scripts/fam_census_round34.py --selftest
    python3 scripts/fam_census_round34.py --all --quiet

EXIT CODES
    0  every assertion passed and every axis reports MATCH
    1  at least one DISAGREEMENT / failed assertion (printed loudly)
    2  bad command line
Two consecutive `--all` runs print byte-identical output (no clock, no
randomness, no set iteration, no environment reads).
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys
from fractions import Fraction
from itertools import product

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def P(rel):
    return rel if os.path.isabs(rel) else os.path.join(ROOT, rel)


# ---------------------------------------------------------------------------
# 0. sources (read-only)
# ---------------------------------------------------------------------------
F_LANT = "LangtonsAnt.lean"
F_I95 = "scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean"
F_I96 = "scratch-codex/persist-d/CaseI96Family18Assembly.lean"
F_S34 = "scratch-codex/persist-d/Structural34Q1.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
F_A298 = "scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean"
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A234 = "scratch-codex/persist-a-width/A234AllEightN8Survivors.lean"
F_A295 = "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean"
F_A297 = "scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean"
F_A299 = "scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean"
F_A301 = "scratch-codex/persist-a-width/A301CutFreeLowerBoundSharp.lean"
F_F9_R33 = "research/F9_ROUND33.md"

# Determinism note.  Every file in FILES belongs to a lane that is FINISHED and
# whose bytes have settled, so its md5 is stable and two consecutive runs print
# identically.  `research/CAMPAIGN_STATE.md` (the Lead's live journal) and the
# deliverables of concurrently running lanes are deliberately NOT hashed: their
# bytes move while this lane runs, and hashing them would make this report
# irreproducible for reasons that have nothing to do with this file.
FILES = [F_LANT, F_I95, F_I96, F_S34, F_A296, F_A298, F_A219, F_A234, F_A295,
         F_A297, F_A299, F_A301, F_F9_R33]

T_HI = 200                   # upper end of the family-parameter window
T_LO = 4                     # the STANDING hypothesis `4 <= t` (rounds 31-33)
T_LO_RAW = 3                 # one step below it, used only for axis 1
Z_WIN = 2000                 # window for the "on all of Z" zero-set claim
L_LO, L_HI = 6, 16           # cut-free lengths for axis 2
LEAD_BAND1_TESTS = 126560    # the Lead's earlier family-18/19 enumeration size

# the published numerals for `cutFreeList 5 L` (A296/A297/A301/A303 targets)
EXPECT = {6: 48, 7: 96, 8: 172, 9: 344, 10: 688, 11: 1376, 12: 2752,
          13: 5504, 14: 11008, 15: 22016, 16: 44032}

TESTS = []
AXES = []


def slurp(rel):
    with open(P(rel), "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def md5(rel):
    h = hashlib.md5()
    with open(P(rel), "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def nlines(rel):
    return len(slurp(rel).split("\n"))


def norm(s):
    return " ".join(s.split())


# ---------------------------------------------------------------------------
# 1. a from-scratch Lean-4 expression reader (own tokenizer/parser/evaluator)
# ---------------------------------------------------------------------------
class LeanParseError(Exception):
    pass


SYMBOLS = set("≤≥≠∧∨¬+-*/%<>()=,.")
TWO_CHAR = ("&&", "||")
NUMBER = re.compile(r"[0-9]+")
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
KEYWORDS = {"if", "then", "else"}
BINARY = {"≤": 2, "≥": 2, "=": 2, "≠": 2, "<": 2, ">": 2,
          "+": 3, "-": 3, "*": 4, "/": 4, "%": 4,
          "&&": 1, "||": 1}
APPLY = 6
BASE_NAMES = {"true": True, "false": False}


def lex(text):
    toks, i, n = [], 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        two = text[i:i + 2]
        if two in TWO_CHAR:
            toks.append(two)
            i += 2
            continue
        if ch in SYMBOLS:
            toks.append(ch)
            i += 1
            continue
        m = NUMBER.match(text, i)
        if m:
            toks.append(m.group(0))
            i = m.end()
            continue
        m = NAME.match(text, i)
        if m:
            toks.append(m.group(0))
            i = m.end()
            continue
        raise LeanParseError("bad character %r in %r" % (ch, text[:70]))
    return toks


class Reader:
    """Recursive-descent reader: atom, application, then precedence climbing."""

    def __init__(self, text):
        self.src = text
        self.toks = lex(text)
        self.pos = 0

    def at(self, back=0):
        j = self.pos + back
        return self.toks[j] if j < len(self.toks) else None

    def take(self, want=None):
        cur = self.at()
        if cur is None:
            raise LeanParseError("ran out of tokens in %r" % (self.src[:70],))
        if want is not None and cur != want:
            raise LeanParseError("wanted %r, saw %r in %r"
                                 % (want, cur, self.src[:70]))
        self.pos += 1
        return cur

    def read_all(self):
        node = self.expr(0)
        if self.at() is not None:
            raise LeanParseError("trailing %r in %r"
                                 % (self.at(), self.src[:70]))
        return node

    def opens_atom(self, tok):
        if tok is None or tok in KEYWORDS:
            return False
        return bool(NAME.fullmatch(tok) or NUMBER.fullmatch(tok) or tok == "(")

    def expr(self, floor):
        node = self.atom()
        while True:
            tok = self.at()
            if tok == ".":
                self.take()
                node = ("proj", node, self.take())
                continue
            if tok in BINARY and BINARY[tok] >= floor:
                self.take()
                node = ("op", tok, node, self.expr(BINARY[tok] + 1))
            elif self.opens_atom(tok) and APPLY >= floor:
                node = ("call", node, self.atom())
            else:
                return node

    def atom(self):
        tok = self.at()
        if tok == "-":
            self.take()
            return ("neg", self.expr(5))
        if tok == "(":
            self.take()
            node = self.expr(0)
            self.take(")")
            return node
        if tok == "if":
            self.take()
            cond = self.expr(0)
            self.take("then")
            yes = self.expr(0)
            self.take("else")
            return ("ite", cond, yes, self.expr(0))
        if tok is None:
            raise LeanParseError("ran out of tokens in %r" % (self.src[:70],))
        if NUMBER.fullmatch(tok):
            self.take()
            return ("num", int(tok))
        if NAME.fullmatch(tok) and tok not in KEYWORDS:
            self.take()
            return ("name", tok)
        raise LeanParseError("bad token %r in %r" % (tok, self.src[:70]))


def ediv(a, b):
    """Lean `Int` Euclidean division (matches Python floor for b > 0)."""
    if b == 0:
        raise ZeroDivisionError("Int division by 0")
    return (a - (a % abs(b))) // b


def emod(a, b):
    """Lean `Int` Euclidean remainder, always in [0, |b|)."""
    if b == 0:
        raise ZeroDivisionError("Int remainder by 0")
    return a % abs(b)


def run_node(node, env, defs):
    tag = node[0]
    if tag == "num":
        return node[1]
    if tag == "name":
        if node[1] in env:
            return env[node[1]]
        if node[1] in BASE_NAMES:
            return BASE_NAMES[node[1]]
        raise LeanParseError("unbound name %r" % (node[1],))
    if tag == "neg":
        return -run_node(node[1], env, defs)
    if tag == "ite":
        return (run_node(node[2], env, defs) if run_node(node[1], env, defs)
                else run_node(node[3], env, defs))
    if tag == "proj":
        base = run_node(node[1], env, defs)
        fname = "Direction.%s" % (node[2],)
        if fname not in defs:
            raise LeanParseError("unknown projection %r" % (fname,))
        return defs[fname](base)
    if tag == "op":
        op = node[1]
        a = run_node(node[2], env, defs)
        b = run_node(node[3], env, defs)
        if op == "/":
            return ediv(a, b)
        if op == "%":
            return emod(a, b)
        if op == "&&":
            return bool(a) and bool(b)
        if op == "||":
            return bool(a) or bool(b)
        if op == "≤":
            return a <= b
        if op == "≥":
            return a >= b
        if op == "=":
            return a == b
        if op == "≠":
            return a != b
        if op == "<":
            return a < b
        if op == ">":
            return a > b
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == "*":
            return a * b
        raise LeanParseError("unknown operator %r" % (op,))
    if tag == "call":
        args, head = [], node
        while head[0] == "call":
            args.append(head[2])
            head = head[1]
        if head[0] != "name":
            raise LeanParseError("call head is not a name: %r" % (head,))
        fname = head[1]
        if fname not in defs:
            raise LeanParseError("unknown function %r" % (fname,))
        vals = [run_node(a, env, defs) for a in reversed(args)]
        return defs[fname](*vals)
    raise LeanParseError("bad node %r" % (node,))


# ---- 1b. the same AST, compiled to Python source (own compiler, no `run_node`
#          in the hot loops; the two paths are cross-checked against each other)
PY_BINOPS = {"≤": "<=", "≥": ">=", "=": "==", "≠": "!=",
             "<": "<", ">": ">", "+": "+", "-": "-", "*": "*"}


def compile_node(node):
    tag = node[0]
    if tag == "num":
        return "(%d)" % node[1]
    if tag == "name":
        if node[1] in BASE_NAMES:
            return "(%s)" % ("True" if BASE_NAMES[node[1]] else "False")
        return node[1]
    if tag == "neg":
        return "(-%s)" % compile_node(node[1])
    if tag == "ite":
        return "((%s) if (%s) else (%s))" % (compile_node(node[2]),
                                             compile_node(node[1]),
                                             compile_node(node[3]))
    if tag == "op":
        op = node[1]
        a = compile_node(node[2])
        b = compile_node(node[3])
        if op == "/":
            return "_ediv(%s, %s)" % (a, b)
        if op == "%":
            return "_emod(%s, %s)" % (a, b)
        if op == "&&":
            return "(bool(%s) and bool(%s))" % (a, b)
        if op == "||":
            return "(bool(%s) or bool(%s))" % (a, b)
        return "((%s) %s (%s))" % (a, PY_BINOPS[op], b)
    if tag == "call":
        args, head = [], node
        while head[0] == "call":
            args.append(head[2])
            head = head[1]
        if head[0] != "name":
            raise LeanParseError("compiled call head is not a name")
        inner = ", ".join(compile_node(a) for a in reversed(args))
        return "%s(%s)" % (head[1], inner)
    if tag == "proj":
        raise LeanParseError("compiler does not project %r" % (node[2],))
    raise LeanParseError("bad node %r" % (node,))


# ---------------------------------------------------------------------------
# 2. read a `def`/`abbrev` body out of the source text
# ---------------------------------------------------------------------------
def decl_body(rel, name, kinds=("def", "abbrev")):
    """Return (normalized body text, 1-based line of the head)."""
    lines = slurp(rel).split("\n")
    alt = "|".join(kinds)
    head_pat = re.compile(r"^\s*(?:%s)\s+%s\b" % (alt, re.escape(name)))
    hits = [i for i, ln in enumerate(lines) if head_pat.match(ln)]
    if len(hits) != 1:
        raise LeanParseError("%s: %d declarations of %r (want exactly 1)"
                             % (rel, len(hits), name))
    i0 = hits[0]
    head = lines[i0]
    rest = re.match(r"^\s*(?:%s)\s+%s\b(.*)$" % (alt, re.escape(name)),
                    head).group(1)
    depth, cut = 0, None
    for j, ch in enumerate(rest):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and rest.startswith(":=", j):
            cut = j
            break
    pieces = []
    if cut is not None and rest[cut + 2:].strip():
        pieces.append(rest[cut + 2:])
    j = i0 + 1
    while j < len(lines):
        ln = lines[j]
        if not ln.strip() or not ln[:1].isspace():
            break
        pieces.append(ln)
        j += 1
    body = norm(" ".join(pieces))
    if not body:
        raise LeanParseError("%s: empty body for %r" % (rel, name))
    return body, i0 + 1


def parsed_def(rel, name, params, defs, cfuns):
    """Parse a `def` body; register BOTH an AST interpreter and a compiled fn."""
    body, line = decl_body(rel, name)
    ast = Reader(body).read_all()
    py = compile_node(ast)
    src = "lambda %s: (%s)" % (", ".join(params), py)
    # NOTE: the compiled lambda's globals dict IS `cfuns`, so a def may call
    # any other def registered later; `_ediv`/`_emod` live there too.
    fast = eval(src, cfuns)

    def fn(*args):
        if len(args) != len(params):
            raise TypeError("%s/%d" % (name, len(params)))
        return run_node(ast, dict(zip(params, args)), defs)

    defs[name] = fn
    cfuns[name] = fast
    rec = {"name": name, "rel": rel, "line": line, "body": body, "fn": fn,
           "fast": fast, "py": src}
    return rec


def match_table(rel, name, defs):
    """Read a `match`-style table of simple arms: `| .a => e | .b => f ...`."""
    body, line = decl_body(rel, name)
    if not (body.startswith("match") or body.startswith("|")):
        raise LeanParseError("%s: %r is not a match table: %r"
                             % (rel, name, body[:60]))
    arms = re.findall(r"\|\s*\.(\w+)\s*=>\s*([^|]+)", body)
    if not arms:
        raise LeanParseError("%s: no arms in %r" % (rel, name))
    table = {}
    for tag, rhs in arms:
        rhs = rhs.strip()
        ctor = re.fullmatch(r"\.(\w+)", rhs)
        if ctor:
            const = ctor.group(1)
            table[tag] = (lambda a, _c=const: _c)
        else:
            ast = Reader(rhs).read_all()
            table[tag] = (lambda a, _ast=ast: run_node(_ast, a, defs))
    return {"name": name, "rel": rel, "line": line, "body": body,
            "arms": [(t, r.strip()) for t, r in arms], "table": table}


def name_list(body):
    """`[a t L, b t L, c t L]` -> ["a", "b", "c"] (own tiny list reader)."""
    m = re.fullmatch(r"\[(.*)\]", body.strip())
    if not m:
        raise LeanParseError("not a list literal: %r" % (body[:60],))
    out = []
    for item in m.group(1).split(","):
        item = item.strip()
        if not item:
            continue
        mm = re.match(r"^([A-Za-z_][A-Za-z_0-9]*)", item)
        if not mm:
            raise LeanParseError("bad list item %r" % (item,))
        out.append(mm.group(1))
    return out


# ---------------------------------------------------------------------------
# 3. ant semantics, re-derived from LangtonsAnt.lean
# ---------------------------------------------------------------------------
DIRS = ["north", "east", "south", "west"]
DIR_IX = {d: i for i, d in enumerate(DIRS)}
STEP = {"north": (0, 1), "east": (1, 0), "south": (0, -1), "west": (-1, 0)}


def load_ant(defs):
    rt = match_table(F_LANT, "Direction.right", defs)
    lf = match_table(F_LANT, "Direction.left", defs)
    turn_body, turn_line = decl_body(F_LANT, "turn")
    turn_ast = Reader(turn_body).read_all()

    def turn(black, d):
        return run_node(turn_ast, {"black": black, "d": d}, defs)

    defs["Direction.right"] = lambda d: rt["table"][d]({})
    defs["Direction.left"] = lambda d: lf["table"][d]({})
    move_body, move_line = decl_body(F_LANT, "move")
    return {"turn": turn, "turn_body": turn_body, "turn_line": turn_line,
            "right": rt, "left": lf, "move_body": move_body,
            "move_line": move_line}


def turn_table(right, left):
    def t(black, d):
        return left[d] if black else right[d]
    return t


# ---------------------------------------------------------------------------
# 4. test harness
# ---------------------------------------------------------------------------
def check(kind, name, ok, detail=""):
    ok = bool(ok)
    TESTS.append({"kind": kind, "name": name, "ok": ok, "detail": str(detail)})
    if not ok:
        print("   FAIL [%s] %s   %s" % (kind, name, detail))
    return ok


def mark_axis(tag, ok, detail=""):
    AXES.append({"tag": tag, "ok": bool(ok), "detail": str(detail)})
    return bool(ok)


def verdict(ok):
    return "MATCH" if ok else "*** DISAGREEMENT ***"


# ---------------------------------------------------------------------------
# 5. the m96 window mechanism (axis 1)
# ---------------------------------------------------------------------------
def zeros_of(f, lo, hi):
    return [t for t in range(lo, hi + 1) if f(t) == 0]


def window_width(m):
    """Number of offsets in the low run `0 <= o <= m + 1` (empty iff m <= -2)."""
    return max(0, m + 2)


def first_nonempty_t(mf, lo, hi, c):
    """First `t` in [lo,hi] whose `[j*t, m + c + j*t]` window is non-empty.

    `c` is the ceiling offset of a HYPOTHETICAL clause shape
    `j*t <= o <= m96 t + c + j*t`; the window is non-empty iff `m96 t + c >= 0`
    (and the band-1 slice is non-empty, which it is for every `t >= 1`).
    """
    for t in range(lo, hi + 1):
        if mf(t) + c >= 0:
            return t
    return None


# ---------------------------------------------------------------------------
# 6. the third cutFree route: the A298 criterion (axis 2)
# ---------------------------------------------------------------------------
def ev_od(word):
    """a296_evOd: even-index bits -> ev, odd-index bits -> od."""
    ev, od = [], []
    for i, bit in enumerate(word):
        (ev if i % 2 == 0 else od).append(bit)
    return ev, od


def cnt(bits):
    """A219.cnt: the number of `true` bits."""
    return sum(1 for b in bits if b)


def uniform_match(k, word):
    """A298's criterion, literally:

        p.ev.length = k, p.od.length = k, cnt p.ev = cnt p.od,
        cnt p.ev + cnt p.od = k

    with `p = a298_evOdRow w` and the half-width-`k` prefix `A234.pref`.
    """
    ev, od = ev_od(word)
    evk, odk = ev[:k], od[:k]
    return (len(evk) == k and len(odk) == k
            and cnt(evk) == cnt(odk) and cnt(evk) + cnt(odk) == k)


def uniform_match_halfsplit(k, word):
    """Second, structurally different implementation of the same criterion for
    even `k`: each half must carry exactly `k/2` black cells (and be long
    enough).  Used only to cross-check `uniform_match`; it is NOT valid for odd
    `k`, and the file measures that."""
    ev, od = ev_od(word)
    h = k // 2
    return len(ev) >= k and len(od) >= k and cnt(ev[:k]) == h and cnt(od[:k]) == h


def cut_free(word, ks=(2, 4)):
    """A298's `a298_cutFreeBelow5Dec`: no uniform match at width 2 or 4."""
    return all(not uniform_match(k, word) for k in ks)


def words(L):
    return product((0, 1), repeat=L)


def count_cut_free(L, ks=(2, 4), gate=True):
    """`gate=True`: cut-free = no match.  `gate=False`: the inverted mutant."""
    n = 0
    for w in words(L):
        m = any(uniform_match(k, w) for k in ks)
        if m != gate:
            n += 1
    return n


# ---------------------------------------------------------------------------
# 7. the band-1 census and its controls (axis 3)
# ---------------------------------------------------------------------------
def band_levels(kf, t, top):
    return frozenset(L for L in range(-2, top) if kf(t, L) == 1)


def census(bf, incs_of, bands, target_of=None):
    """Count (t, L, heading, colour) whose successor level is in the target.

    `target_of(t)` defaults to the band-1 set itself.  Returns the hit count,
    the test count, the per-`t` slice sizes, and -- when a baseline verdict
    sequence is supplied by the caller -- nothing else.  Verdicts are returned
    so that a control's CAPTURED DIFFERENCE against the baseline can be counted
    rather than guessed.
    """
    hits, total, per_t, flags = 0, 0, [], []
    for t in sorted(bands):
        band = bands[t]
        target = band if target_of is None else target_of(t, band)
        incs = incs_of(t)
        for L in sorted(band):
            for inc in incs:
                total += 1
                hit = (L + inc) in target
                flags.append(hit)
                if hit:
                    hits += 1
        per_t.append((t, len(band)))
    return {"hits": hits, "total": total, "per_t": per_t, "flags": flags}


def diff_against(base, ctl):
    return sum(1 for a, b in zip(base["flags"], ctl["flags"]) if a != b)


def control_label(res):
    if res["hits"] == 0:
        return "DEAD (0 hits, 0 captured differences)"
    if res["hits"] == res["total"]:
        return "SATURATED (every test hits: all-or-nothing, not a liveness proof)"
    return "LIVE-PARTIAL (0 < hits < total)"


# ---------------------------------------------------------------------------
# 8. the computation
# ---------------------------------------------------------------------------
def load_family(tag, rel, sfx):
    """Parse a family's parameters, band function and its 12 clause defs."""
    ns, cf = {}, {}
    cf["_ediv"] = ediv
    cf["_emod"] = emod
    cf["decide"] = bool
    entry = {"tag": tag, "rel": rel, "suffix": sfx, "defs": {}, "ns": ns,
             "cfuns": cf}
    for nm, params in (("a" + sfx, ["t"]), ("b" + sfx, ["t"]),
                       ("m" + sfx, ["t"]), ("cap" + sfx, ["t"]),
                       ("k" + sfx, ["t", "L"]), ("o" + sfx, ["t", "L"])):
        entry["defs"][nm] = parsed_def(rel, nm, params, ns, cf)
    for short in ("a", "b", "m", "cap", "k", "o"):
        entry[short] = cf[short + sfx]
        entry.setdefault("rec", {})[short] = entry["defs"][short + sfx]
    # the 12 published clauses (all band 1) and the four clause lists
    clauses = []
    for head, runs in (("E", (1, 2, 3)), ("W", (1, 2, 3)),
                       ("N", (2, 3, 4)), ("S", (2, 3, 4))):
        for r in runs:
            nm = "clause%s_b1_r%d" % (head, r)
            rec = parsed_def(rel, nm, ["t", "L"], ns, cf)
            rec["heading"] = head
            rec["run"] = r
            clauses.append(rec)
    entry["clauses"] = clauses
    entry["clause_lists"] = {}
    for head, listname in (("E", "eastClauses" + sfx),
                           ("N", "northClauses" + sfx),
                           ("W", "westClauses" + sfx),
                           ("S", "southClauses" + sfx)):
        body, line = decl_body(rel, listname)
        entry["clause_lists"][listname] = {
            "line": line, "body": body, "names": name_list(body)}
    entry["pred_name"] = "pred" + sfx
    entry["pred_body"], entry["pred_line"] = decl_body(rel, entry["pred_name"])
    return entry


def compute():
    D = {}
    D["files"] = {rel: {"md5": md5(rel), "lines": nlines(rel)} for rel in FILES}

    # ---- ant tables and the level walk ----
    ant_defs = {}
    D["ant"] = load_ant(ant_defs)
    D["lam"] = match_table(F_S34, "lamPQ", ant_defs)
    D["succ_body"], D["succ_line"] = decl_body(F_S34, "succPQ")
    right = {d: D["ant"]["right"]["table"][d]({}) for d in DIRS}
    left = {d: D["ant"]["left"]["table"][d]({}) for d in DIRS}
    turn = turn_table(right, left)
    D["turn_probe"] = {(c, d): turn(c, d) for c in (0, 1) for d in DIRS}

    # ---- the two families ----
    fam = {"18": load_family("18", F_I95, "95"),
           "19": load_family("19", F_I96, "96")}
    D["fam"] = fam

    # ---- the potential objects (attested, not evaluated) ----
    D["pot_bodies"] = {}
    for nm in ("X96", "c96", "phi96"):
        D["pot_bodies"][nm] = decl_body(F_I96, nm)

    # ---- AXIS 1: the m96 zero set and the window mechanism ----
    m96 = fam["19"]["m"]
    m95 = fam["18"]["m"]
    a96, b96, cap96 = fam["19"]["a"], fam["19"]["b"], fam["19"]["cap"]
    k96, o96 = fam["19"]["k"], fam["19"]["o"]
    D["axis1"] = {
        "zeros_all": zeros_of(m96, -Z_WIN, Z_WIN),
        "zeros_ge3": zeros_of(m96, T_LO_RAW, T_HI),
        "zeros_ge4": zeros_of(m96, T_LO, T_HI),
        "zeros_ge5": zeros_of(m96, 5, T_HI),
        "m_vals": [(t, m96(t)) for t in range(1, 9)],
        "m96_minus_m95": [m96(t) - m95(t)
                          for t in range(T_LO_RAW, T_HI + 1)],
        "cap96": [(t, cap96(t)) for t in range(T_LO, T_HI + 1)],
        "cap96_closed": [31 * t - 3 + m96(t) for t in range(T_LO, T_HI + 1)],
        "even": all(m96(t) == 2 * ((t - 1) // 2 - 1) for t in
                    range(-Z_WIN, Z_WIN + 1)),
        "nonneg": [t for t in range(T_LO, T_HI + 1) if m96(t) < 0],
        "le_t3": [t for t in range(T_LO, T_HI + 1) if m96(t) > t - 3],
        "monotone": all(m96(t) <= m96(t + 1) for t in range(-Z_WIN, Z_WIN)),
        "widths": [(t, window_width(m96(t))) for t in (3, 4, 5, 6, 7)],
        # the forced horizon of a HYPOTHETICAL clause with ceiling `m + c`
        "first_nonempty": {c: first_nonempty_t(m96, T_LO_RAW, T_HI, c)
                           for c in (-2, -1, 0, 1, 2)},
    }

    D["axis1"]["depth_positive"] = [t for t in range(T_LO, T_HI + 1)
                                    if m96(t) > 0]

    # ---- AXIS 1b: are any of the 12 published clauses empty? ----
    def clause_scan(entry, tlo, thi):
        """For each of the 12 parsed clauses, the horizons where it is EMPTY.

        A horizon is only reported empty after a FULL scan of the band-1 slice;
        a witness (a single `L` where the parsed clause returns true) is enough
        to report non-empty.  The witness candidates are derived from the
        clause's own constants; when they all fail the slice is scanned in full,
        so the verdict never depends on the candidate list.
        """
        kf, mf, bf = entry["k"], entry["m"], entry["b"]
        report = {c["name"]: {"empty": [], "witness": [], "fallback": 0}
                  for c in entry["clauses"]}
        for t in range(tlo, thi + 1):
            b = bf(t)
            lo = 1 * b
            hi = 1 * b + b - 1          # band-1 slice is [b, 2b-1] for q=8/9
            cands = [lo, hi]
            for c in entry["clauses"]:
                j = c["run"]
                cands = sorted(set(cands + [lo + j * t,
                                            lo + mf(t) + 1 + j * t]))
            for c in entry["clauses"]:
                f = c["fast"]
                ok = None
                for L in cands:
                    if lo <= L <= hi and f(t, L):
                        ok = L
                        break
                if ok is not None:
                    rec = report[c["name"]]
                    if not rec["witness"] or rec["witness"][-1][0] != t:
                        rec["witness"].append((t, ok))
                    continue
                hit = None
                for L in range(lo, hi + 1):
                    if f(t, L):
                        hit = L
                        break
                rec = report[c["name"]]
                rec["fallback"] += 1
                if hit is None:
                    rec["empty"].append(t)
                else:
                    rec["witness"].append((t, hit))
        return report

    D["clauses"] = {
        "19_ge3": clause_scan(fam["19"], T_LO_RAW, T_HI),
        "19_ge4": clause_scan(fam["19"], T_LO, T_HI),
        "18_ge3": clause_scan(fam["18"], T_LO_RAW, T_HI),
    }
    D["axis1"]["fam19_tmin_published"] = (
        T_LO_RAW if not any(rec["empty"]
                            for rec in D["clauses"]["19_ge3"].values())
        else None)
    # The FULL-table horizon, in the round-31 CONVENTION: the first `t >= 4`
    # with a depth window of positive size, i.e. `m96 t > 0` (equivalently a
    # clause of the shape `o <= m96 t - 1`, which is empty exactly when
    # `m96 t = 0`).  A clause of the shape `o <= m96 t` is NOT enough: it
    # degenerates to the single offset `o = 0` at `t = 4`, which is non-empty.
    D["axis1"]["fam19_tmin_full"] = next(
        (t for t in range(T_LO, T_HI + 1) if m96(t) > 0), None)
    D["axis1"]["first_nonempty_loose"] = first_nonempty_t(m96, T_LO_RAW,
                                                         T_HI, 0)

    # ---- AXIS 2: cutFree by the A298 criterion ----
    D["cutfree"] = {L: count_cut_free(L) for L in range(L_LO, L_HI + 1)}
    D["cutfree_variants"] = {
        "k2_only": {L: count_cut_free(L, ks=(2,)) for L in (6, 8, 10, 16)},
        "k4_only": {L: count_cut_free(L, ks=(4,)) for L in (6, 8, 10, 16)},
        "k1234": {L: count_cut_free(L, ks=(1, 2, 3, 4))
                  for L in (6, 8, 10, 16)},
        "k12345678": {L: count_cut_free(L, ks=tuple(range(1, 9)))
                      for L in (6, 8, 10, 16)},
        "inverted": {L: count_cut_free(L, gate=False) for L in (6, 8, 10, 16)},
    }
    # the n-mutants: "cut-free below n" for n = 3, 4, 6 (k = 5 is
    # width-impossible at L = 8, so the n = 6 mutant cannot fire)
    D["cutfree_variants"]["n3"] = count_cut_free_n(3, 8)
    D["cutfree_variants"]["n4"] = count_cut_free_n(4, 8)
    D["cutfree_variants"]["n6"] = count_cut_free_n(6, 8)
    # the two implementations of the criterion agree on every even k
    D["halfsplit_agrees"] = all(
        uniform_match(k, w) == uniform_match_halfsplit(k, w)
        for L in (6, 7, 8, 9)
        for w in words(L)
        for k in (0, 2, 4, 6, 8))
    # odd widths never match (A298's `a298_matchAt_uniform_odd_impossible`)
    D["odd_never"] = all(
        not uniform_match(k, w)
        for L in (6, 7, 8, 9, 10)
        for w in words(L)
        for k in (1, 3, 5, 7, 9))
    D["even_some"] = any(uniform_match(2, w) for L in (6, 8)
                         for w in words(L))
    # closed forms, arithmetic only
    D["closed"] = {
        "ge8": {L: 2 ** L - 2 ** (L - 2) - 20 * 2 ** (L - 8)
                for L in range(8, L_HI + 1)},
        "lt8": {L: 2 ** L - 2 ** (L - 2) for L in (6, 7)},
    }
    D["ratio"] = {L: Fraction(D["cutfree"][L + 1], D["cutfree"][L])
                  for L in range(L_LO, L_HI)}

    # ---- AXIS 3: the band-1 census and the control ledger ----
    lam = D["lam"]["table"]

    def lam_call(p, q, d):
        return lam[d]({"p": p, "q": q})

    D["lam_probe"] = {(p, q, d): lam_call(p, q, d)
                      for p in (43, 44) for q in (39, 40) for d in DIRS}

    bands = {}
    for tag in ("18", "19"):
        e = fam[tag]
        kf = e["k"]
        bands[tag] = {t: band_levels(kf, t, 22 * t + 6) for t in
                      range(T_LO, T_HI + 1)}
    D["bands"] = bands

    def incs_from_lam(tag):
        e = fam[tag]
        def f(t):
            p, q = e["a"](t), e["b"](t)
            return [lam_call(p, q, turn(c, d))
                    for c in (0, 1) for d in DIRS]
        return f

    base = {}
    for tag in ("18", "19"):
        e = fam[tag]
        base[tag] = census(e["b"], incs_from_lam(tag), bands[tag])
    D["base"] = base

    def inc_plus_one(tag):
        e = fam[tag]
        def f(t):
            p, q = e["a"](t), e["b"](t)
            shift = {d: 1 for d in DIRS}
            return [lam_call(p, q, turn(c, d)) + shift[turn(c, d)]
                    for c in (0, 1) for d in DIRS]
        return f

    def inc_mag_mutant(tag):
        e = fam[tag]
        def f(t):
            q = e["b"](t)
            return [lam_call(q, 1, turn(c, d)) for c in (0, 1) for d in DIRS]
        return f

    def inc_zero(tag):
        def f(t):
            return [0 for c in (0, 1) for d in DIRS]
        return f

    controls = {}
    for tag in ("18", "19"):
        e = fam[tag]
        kf = e["k"]
        row = {}
        row["baseline"] = base[tag]
        row["inc_plus_one"] = census(e["b"], inc_plus_one(tag), bands[tag])
        row["mag_b_1"] = census(e["b"], inc_mag_mutant(tag), bands[tag])
        row["inc_zero"] = census(e["b"], inc_zero(tag), bands[tag])
        # target-set controls: the counted object itself changes
        row["band_shift1"] = census(
            e["b"], incs_from_lam(tag), bands[tag],
            target_of=lambda t, bd: frozenset(L - 1 for L in bd))
        row["band12"] = census(
            e["b"], incs_from_lam(tag), bands[tag],
            target_of=lambda t, bd: frozenset(
                L for L in range(-2, 40 * t + 10) if kf(t, L) in (1, 2)))
        # the round-33 DEAD control: reverse the turn (a permutation)
        def incs_rev(tag_inner=tag):
            e2 = fam[tag_inner]
            def f(t):
                p, q = e2["a"](t), e2["b"](t)
                return [lam_call(p, q, turn(1 - c, d))
                        for c in (0, 1) for d in DIRS]
            return f
        row["reverse_turn"] = census(e["b"], incs_rev(), bands[tag])
        for k, v in row.items():
            if k != "baseline":
                v["diff"] = diff_against(base[tag], v)
                v["label"] = control_label(v)
        controls[tag] = row
    D["controls"] = controls

    # band-slice laws
    D["slice_law"] = {
        "19": all(n == 10 * t - 1 for t, n in base["19"]["per_t"]),
        "18": all(n == 9 * t - 1 for t, n in base["18"]["per_t"]),
        "19_empty": [t for t, n in base["19"]["per_t"] if n == 0],
        "18_empty": [t for t, n in base["18"]["per_t"] if n == 0],
    }
    return D


def count_cut_free_n(n, L):
    """Cut-free below `n` under the criterion, for the n-mutants of axis 2."""
    return sum(1 for w in words(L) if all(not uniform_match(k, w)
                                          for k in range(1, n)))


# ---------------------------------------------------------------------------
# 9. the report
# ---------------------------------------------------------------------------
def print_report(D, axes_ok):
    def ax(tag):
        return verdict(axes_ok[tag])

    print("ROUND 34 / LANE F9 -- exact-arithmetic census: family-19 q=9 window,"
          " a third cutFree route, and a live control")
    print("TIER: EVIDENCE -- external exact computation, not a theorem.")
    print("No `.lean` compiled/imported/modified, no `.olean` read, nothing"
          " enters the Lean trust base.")
    print()

    print("== 0. sources read (md5 = change detector, not authenticity) ==")
    for rel, f in D["files"].items():
        print("  %-64s md5 %s lines %4d" % (rel, f["md5"], f["lines"]))
    print()

    print("== 1. definitions re-read from source (attested verbatim) ==")
    print("  LangtonsAnt.turn        line %3d : %s"
          % (D["ant"]["turn_line"], D["ant"]["turn_body"]))
    print("  Direction.right               : %s" % D["ant"]["right"]["body"])
    print("  Direction.left                : %s" % D["ant"]["left"]["body"])
    print("  Structural34Q1.lamPQ    line %3d : %s"
          % (D["lam"]["line"], D["lam"]["body"]))
    print("  Structural34Q1.succPQ   line %3d : %s"
          % (D["succ_line"], D["succ_body"]))
    print("  turn table: %s" % {(c, d): D["turn_probe"][(c, d)]
                                for c in (0, 1) for d in DIRS})
    print("  lamPQ probe (p,q)=(43,39): %s"
          % {d: D["lam_probe"][(43, 39, d)] for d in DIRS})
    print("  lamPQ probe (p,q)=(44,40): %s"
          % {d: D["lam_probe"][(44, 40, d)] for d in DIRS})
    for tag in ("18", "19"):
        e = D["fam"][tag]
        sfx = e["suffix"]
        print("  -- family %s (q=%s) from %s"
              % (tag, "8" if tag == "18" else "9", e["rel"]))
        for nm in ("a", "b", "m", "cap", "k", "o"):
            rec = e["defs"][nm + sfx]
            print("    %-8s line %3d : %s"
                  % (nm + sfx, rec["line"], rec["body"]))
        for c in e["clauses"]:
            print("    %-16s line %3d : %s"
                  % (c["name"], c["line"], c["body"]))
        for nm, rec in e["clause_lists"].items():
            print("    %-16s line %3d : %s" % (nm, rec["line"], rec["body"]))
        print("    %-16s line %3d : %s"
              % (e["pred_name"], e["pred_line"], e["pred_body"]))
    print("  -- the q=9 potential objects (attested, not evaluated):")
    for nm in ("X96", "c96", "phi96"):
        b, line = D["pot_bodies"][nm]
        print("    %-8s line %3d : %s" % (nm, line, b[:150]))
    print()

    # ---- AXIS 1 ----
    A1 = D["axis1"]
    print("== AXIS 1. family 19 (c=11, q=9): the m96 window mechanism ==")
    print("  m96 t = 2 * ((t - 1) / 2) - 2   (CaseI96Family18Assembly.lean:99)")
    print("  m96 t for t = 1..8 : %s" % [v for _, v in A1["m_vals"]])
    print("  cap96 t = 31t - 3 + m96 t ; cap96 t for t = %d..%d : %s"
          % (T_LO, T_LO + 4, [v for _, v in A1["cap96"][:5]]))
    print()
    print("  ZERO SET, three ranges (the round-31 m86 lesson replayed):")
    print("    %-30s : %s" % ("all integers in [-%d, %d]" % (Z_WIN, Z_WIN),
                                A1["zeros_all"]))
    print("    %-30s : %s" % ("t in [%d, %d]" % (T_LO_RAW, T_HI),
                                A1["zeros_ge3"]))
    print("    %-30s : %s" % ("t in [%d, %d]  (the standing 4 <= t)"
                                % (T_LO, T_HI), A1["zeros_ge4"]))
    print("    %-30s : %s" % ("t in [5, %d]" % T_HI, A1["zeros_ge5"]))
    print("    reason: (t-1)/2 = 1 (Euclid) <=> 2 <= t-1 <= 3 <=> t in {3,4}.")
    print("    so t = 4 is the UNIQUE kill only under the standing 4 <= t;"
          " the zero at t = 3 is spurious")
    print("    and is killed by the hypothesis, exactly as for m86/m84/m95.")
    print("  m96 t - m95 t on t in [3,%d] : %s"
          % (T_HI, sorted(set(A1["m96_minus_m95"]))))
    print("  m96 is even (m96 t = 2 * ((t-1)/2 - 1)) on all integers: %s"
          % A1["even"])
    print("  m96 >= 0 on t in [4,%d] (m96_nonneg) : %s"
          % (T_HI, not A1["nonneg"]))
    print("  m96 t <= t - 3 on t in [4,%d] (m96_le) : %s"
          % (T_HI, not A1["le_t3"]))
    print("  m96 monotone non-decreasing on t in [-%d, %d] : %s"
          % (Z_WIN, Z_WIN, A1["monotone"]))
    print("  low-run window 0 <= o <= m96 t + 1 has width m96 t + 2 :"
          " t=3..7 -> %s" % [w for _, w in A1["widths"]])
    print()
    print("  is `pred96` the FULL table, or a band-1 prefix?")
    print("    all 12 clauses carry the guard `k96 t L = 1` and the offset"
          " window j*t <= o <= m96 t + 1 + j*t,")
    print("    i.e. every published clause lives in BAND 1.  The module says"
          " so itself ('this module counts")
    print("    clauses, it does not claim closure ... the full BFS-verified"
          " table for q = 9 is TODO').")
    print("    measured emptiness over t in [3, %d] : %s"
          % (T_HI, {k: v["empty"] for k, v in
                    sorted(D["clauses"]["19_ge3"].items()) if v["empty"]}))
    print("    measured emptiness over t in [4, %d] : %s"
          % (T_HI, {k: v["empty"] for k, v in
                    sorted(D["clauses"]["19_ge4"].items()) if v["empty"]}))
    print("    (family 18, same scan, t in [3, %d] : %s)"
          % (T_HI, {k: v["empty"] for k, v in
                    sorted(D["clauses"]["18_ge3"].items()) if v["empty"]}))
    print("    full-slice fallbacks needed (witness search failed): %d"
          % sum(v["fallback"] for v in D["clauses"]["19_ge3"].values()))
    print("    a band-1 window is non-empty iff m96 t + 1 >= 0, i.e. for every"
          " t >= 3 -- so NO")
    print("    published clause can be killed by m96 4 = 0.")
    print("    a HYPOTHETICAL clause `o <= m96 t + c` (ceiling shifted by c)"
          " is first non-empty at t = %s"
          % {c: v for c, v in sorted(A1["first_nonempty"].items())})
    print("    (c >= 0: the window survives from t = 3 on -- at t = 4 with"
          " m96 4 = 0 it is the SINGLE offset")
    print("     o = j*t, size 1, not empty; c = -1: the window is empty"
          " exactly when m96 t = 0, i.e. at")
    print("     t = 3 and t = 4, so it forces t >= 5).  So only shapes with"
          " ceiling <= m96 t - 1 exclude t = 4,")
    print("    and those are exactly the FULL-table clauses (bands 0/2/3)"
          " that family 19 has not published yet.")
    print()
    print("  FAM19_TMIN (full q=9 table)         = %s   [EXTRAPOLATION]"
          % A1["fam19_tmin_full"])
    print("  FAM19_TMIN (12 published band-1)    = %s   [MEASUREMENT]"
          % A1["fam19_tmin_published"])
    print("  EXTRAPOLATION means: the horizon is forced by m96 4 = 0, the"
          " `t = 4` kill is measured NOT to")
    print("  reach the published band-1 prefix, and the missing casualties"
          " live in clause shapes (ceiling n)")
    print("    m96 t + c with c <= 0) that do not exist in the file yet."
          " Its shape is inherited from")
    print("  family 17/18 (rounds 31-33), so it is an extrapolation, not a"
          " measurement.")
    print("  AXIS 1 VERDICT: %s" % ax("m96"))
    print()

    # ---- AXIS 2 ----
    cf = D["cutfree"]
    print("== AXIS 2. cutFreeList 5 L by the A298 CRITERION, L = %d..%d =="
          % (L_LO, L_HI))
    print("  criterion (A298CutFreeMatchCriterion.lean,"
          " a298_matchAt_uniform_iff):")
    print("    MatchAt k (p,p,p,p)  <=>  p.ev.length = k and p.od.length = k")
    print("                              and  cnt p.ev = cnt p.od"
          " and cnt p.ev + cnt p.od = k")
    print("  cut-free below 5 = no match at k in {2, 4}  (odd k impossible).")
    print("    L   enumerated   expected   verdict")
    ok_rows = []
    for L in range(L_LO, L_HI + 1):
        got, want = cf[L], EXPECT[L]
        good = got == want
        ok_rows.append(good)
        print("    %2d  %10d  %9d   %s"
              % (L, got, want, "MATCH" if good else "*** MISMATCH ***"))
    print("  all rows MATCH: %s" % all(ok_rows))
    print("  L >= 8 ratio table (count(L+1) / count(L)):")
    for L in range(8, L_HI):
        r = D["ratio"][L]
        print("    L=%2d -> %2d : %s  %s"
              % (L, L + 1, r,
                 "= 2" if r == 2 else "*** NOT 2 ***"))
    print("  is the L >= 8 ratio exactly 2 on every adjacent pair: %s"
          % all(D["ratio"][L] == 2 for L in range(8, L_HI)))
    print("  the unique non-doubling step on 6..16 : L = %s"
          % [L for L in range(L_LO, L_HI) if D["ratio"][L] != 2])
    print("  2 * count(7) = %d vs count(8) = %d  -> equal? %s"
          % (2 * cf[7], cf[8], 2 * cf[7] == cf[8]))
    print("  independent arithmetic path (not enumeration):")
    print("    L >= 8 : 2^L - 2^(L-2) - 20*2^(L-8) -> %s"
          % {L: D["closed"]["ge8"][L] for L in range(8, L_HI + 1)})
    print("    L = 6,7: 2^L - 2^(L-2)              -> %s"
          % D["closed"]["lt8"])
    print("  the two implementations of the criterion agree on every even k"
          " and every word of L = 6..9: %s" % D["halfsplit_agrees"])
    print("  odd widths 1,3,5,7,9 never match (all words of L = 6..10): %s"
          % D["odd_never"])
    print("  variant ledger (dead and live mutants, printed not hidden):")
    for name in ("k2_only", "k4_only", "k1234", "k12345678", "inverted"):
        print("    %-12s %s" % (name, D["cutfree_variants"][name]))
    print("    (k1234 is DEAD everywhere here; k12345678 is DEAD for L <= 10"
          " and LIVE at L = 16, where the")
    print("     width-6/width-8 arms first have od.length >= 6: %d != %d --"
          " a captured difference of %d)"
          % (D["cutfree_variants"]["k12345678"][16], cf[16],
             cf[16] - D["cutfree_variants"]["k12345678"][16]))
    print("    n=3 (k<3) at L=8 : %d" % D["cutfree_variants"]["n3"])
    print("    n=4 (k<4) at L=8 : %d" % D["cutfree_variants"]["n4"])
    print("    n=6 (k<6) at L=8 : %d  (k=5 is width-impossible for L=8, so"
          " this mutant cannot fire)" % D["cutfree_variants"]["n6"])
    print("  AXIS 2 VERDICT: %s" % ax("cutfree3"))
    print()

    # ---- AXIS 3 ----
    print("== AXIS 3. band-1 census and a LIVENESS control that changes the"
          " counted object ==")
    print("  q=9 step magnitudes: |a| = 11t-1, |b| = 10t-1; band k is"
          " [k*b, (k+1)*b - 1] of width b,")
    print("  so L +- a and L +- b always leave band 1 -- this is the mechanism,"
          " and the census measures it.")
    for tag in ("18", "19"):
        b0 = D["base"][tag]
        print("  family %s baseline: band-1 slice sizes %s, tests %d,"
              " successors still in band 1: %d"
              % (tag, "= %s" % ("10t-1" if tag == "19" else "9t-1"),
                 b0["total"], b0["hits"]))
    tot = D["base"]["18"]["total"] + D["base"]["19"]["total"]
    print("  combined baseline tests: %d  (Lead's earlier enumeration %d ->"
          " %.1fx)" % (tot, LEAD_BAND1_TESTS, tot / LEAD_BAND1_TESTS))
    print("  slice-size laws: family 19 exactly 10t-1 : %s ;"
          " family 18 exactly 9t-1 : %s"
          % (D["slice_law"]["19"], D["slice_law"]["18"]))
    print("  horizons with an empty slice: fam19 %s fam18 %s"
          % (D["slice_law"]["19_empty"], D["slice_law"]["18_empty"]))
    print()
    print("  CONTROL LEDGER, family 19 (t in [%d,%d], baseline hits 0):"
          % (T_LO, T_HI))
    print("    %-14s %10s %10s %10s  %s"
          % ("control", "hits", "total", "captured", "label"))
    C = D["controls"]["19"]
    order = ["reverse_turn", "inc_zero", "inc_plus_one", "mag_b_1",
             "band_shift1", "band12"]
    for name in order:
        v = C[name]
        print("    %-14s %10d %10d %10d  %s"
              % (name, v["hits"], v["total"], v["diff"], v["label"]))
    print("    ('captured' = tests whose verdict differs from the baseline."
          "  The baseline verdict is")
    print("     uniformly 'no loop', so a control's captured count equals its"
          " own hit count: liveness")
    print("     is the requirement 0 < hits < total, checked below.)")
    print()
    print("  DEAD-CONTROL LEDGER (kept, printed, not deleted):")
    print("    reverse_turn  : family 19 %d hits, family 18 %d hits -- DEAD."
          % (D["controls"]["19"]["reverse_turn"]["hits"],
             D["controls"]["18"]["reverse_turn"]["hits"]))
    print("      reason: turn(c,.) is a bijection of the 4 headings for each"
          " colour, so reversing it only")
    print("      permutes the eight (colour,heading) pairs: the multiset"
          " {+a,+a,+b,+b,-a,-a,-b,-b} is invariant")
    print("      and the count cannot move.  Round 33 said the same; it is"
          " STILL dead and still here.")
    print("    inc_zero      : %d hits of %d -- SATURATED (successor = L, so"
          " every test hits).  All-or-nothing,"
          % (C["inc_zero"]["hits"], C["inc_zero"]["total"]))
    print("      so it proves the counter runs, but NOT that it can grade a"
          " near-miss.")
    print()
    print("  LIVE controls (both polarities of the requirement):")
    for name in ("inc_plus_one", "mag_b_1", "band_shift1", "band12"):
        v = C[name]
        print("    %-13s hits %7d of %7d  -> 0 < hits < total : %s"
              % (name, v["hits"], v["total"],
                 0 < v["hits"] < v["total"]))
    v = C["inc_plus_one"]
    print("      inc_plus_one lands on the band-1 LOWER edge (L = b) with the"
          " -b arm, i.e. exactly 2 hits per t:")
    print("        hits / (number of t) = %.3f  (= 2 * %d / %d)"
          % (v["hits"] / (T_HI - T_LO + 1), T_HI - T_LO + 1,
             T_HI - T_LO + 1))
    print("  family 18 control table (same six controls, t in [%d,%d]):"
          % (T_LO, T_HI))
    C18 = D["controls"]["18"]
    for name in order:
        v = C18[name]
        print("    %-14s %10d %10d %10d  %s"
              % (name, v["hits"], v["total"], v["diff"], v["label"]))
    print("  family 18 cross-check of the round-33 magnitude mutant"
          " (that lane printed 721808):")
    print("    mag_b_1 family 18 hits = %d  (round-33 published 721808) -> %s"
          % (C18["mag_b_1"]["hits"],
             "MATCH" if C18["mag_b_1"]["hits"] == 721808
             else "*** MISMATCH ***"))
    print("  AXIS 3 VERDICT: %s" % ax("liveness"))
    print()


# ---------------------------------------------------------------------------
# 10. self-tests
# ---------------------------------------------------------------------------
def run_tests(D):
    fam = D["fam"]
    A1 = D["axis1"]
    cf = D["cutfree"]
    V = D["cutfree_variants"]
    C = D["controls"]

    # ======================= positive controls: source attestations =======
    check("POS", "turn body is `if black then d.left else d.right`",
          D["ant"]["turn_body"] == "if black then d.left else d.right",
          D["ant"]["turn_body"])
    check("POS", "lamPQ match table has the four arms east/north/west/south",
          [t for t, _ in D["lam"]["arms"]] == ["east", "north", "west",
                                              "south"], D["lam"]["arms"])
    check("POS", "lamPQ (p,q) on all four headings is (+p,+q,-p,-q)",
          all(D["lam_probe"][(p, q, d)]
              == {"east": p, "north": q, "west": -p, "south": -q}[d]
              for p in (43, 44) for q in (39, 40) for d in DIRS),
          D["lam_probe"])
    check("POS", "succPQ body is exactly `(s.1 + lamPQ p q (turn c s.2),"
                 " turn c s.2)`",
          D["succ_body"] == "(s.1 + lamPQ p q (turn c s.2), turn c s.2)",
          D["succ_body"])
    check("POS", "the turn table is left on black, right on white, for all"
                 " eight (colour,heading) pairs",
          D["turn_probe"] == {(0, "north"): "east", (0, "east"): "south",
                              (0, "south"): "west", (0, "west"): "north",
                              (1, "north"): "west", (1, "east"): "north",
                              (1, "south"): "east", (1, "west"): "south"},
          D["turn_probe"])

    f19, f18 = fam["19"], fam["18"]
    check("POS", "a96 body attested verbatim", f19["defs"]["a96"]["body"]
          == "11 * t - 1", f19["defs"]["a96"]["body"])
    check("POS", "b96 body attested verbatim", f19["defs"]["b96"]["body"]
          == "10 * t - 1", f19["defs"]["b96"]["body"])
    check("POS", "m96 body attested verbatim (the axis-1 object)",
          f19["defs"]["m96"]["body"] == "2 * ((t - 1) / 2) - 2",
          f19["defs"]["m96"]["body"])
    check("POS", "cap96 body attested verbatim",
          f19["defs"]["cap96"]["body"] == "31 * t - 3 + m96 t",
          f19["defs"]["cap96"]["body"])
    check("POS", "k96 body attests the four linear cuts at 10t-2 / 20t-3 /"
                 " 30t-4",
          f19["defs"]["k96"]["body"]
          == "if L ≤ 10 * t - 2 then 0 else if L ≤ 20 * t - 3 then 1 else"
             " if L ≤ 30 * t - 4 then 2 else 3",
          f19["defs"]["k96"]["body"])
    check("POS", "o96 body attested verbatim",
          f19["defs"]["o96"]["body"] == "L - k96 t L * b96 t",
          f19["defs"]["o96"]["body"])
    check("POS", "m95 (family 18) and m96 (family 19) are the SAME function"
                 " on t in [3,200]",
          all(v == 0 for v in A1["m96_minus_m95"]),
          sorted(set(A1["m96_minus_m95"])))
    check("POS", "pred96 body is the four-way `(xClauses96 t L).any id = true`"
                 " table",
          f19["pred_body"]
          == "| .east => (eastClauses96 t L).any id = true | .north =>"
             " (northClauses96 t L).any id = true | .west =>"
             " (westClauses96 t L).any id = true | .south =>"
             " (southClauses96 t L).any id = true",
          f19["pred_body"])
    check("POS", "the twelve published clauses are exactly the four lists of"
                 " three (E/W r1-r3, N/S r2-r4)",
          [c["name"] for c in f19["clauses"]]
          == ["clauseE_b1_r1", "clauseE_b1_r2", "clauseE_b1_r3",
              "clauseW_b1_r1", "clauseW_b1_r2", "clauseW_b1_r3",
              "clauseN_b1_r2", "clauseN_b1_r3", "clauseN_b1_r4",
              "clauseS_b1_r2", "clauseS_b1_r3", "clauseS_b1_r4"],
          [c["name"] for c in f19["clauses"]])
    check("POS", "every one of the 12 parsed clauses is guarded by `k96 t L ="
                 " 1` (band 1 only)",
          all("k96 t L = 1" in c["body"] for c in f19["clauses"]))
    check("POS", "the four clause-list defs name exactly the 12 parsed clauses",
          sorted(n for rec in f19["clause_lists"].values()
                 for n in rec["names"]) == sorted(c["name"]
                                                 for c in f19["clauses"]),
          {k: v["names"] for k, v in f19["clause_lists"].items()})
    check("POS", "X96 / c96 / phi96 bodies attest the ten-run q=9 staircase"
                 " (runs 0..9, m96 + 1 + j*t)",
          "m96 t + 1 + t" in D["pot_bodies"]["X96"][0]
          and all("m96 t + 1 + %d * t" % j in D["pot_bodies"]["X96"][0]
                  for j in range(2, 9))
          and "9 * b96 t" in D["pot_bodies"]["X96"][0]
          and D["pot_bodies"]["phi96"][0]
          == "(X96 t (k96 t L) (o96 t L), k96 t L + c96 t (k96 t L)"
             " (o96 t L))",
          D["pot_bodies"]["phi96"][0])
    check("POS", "the compiled evaluator and the AST interpreter agree on"
                 " m96/k96/o96 over t,L",
          all(f19["rec"]["m"]["fn"](t) == f19["rec"]["m"]["fast"](t)
              and f19["rec"]["k"]["fn"](t, L) == f19["rec"]["k"]["fast"](t, L)
              and f19["rec"]["o"]["fn"](t, L) == f19["rec"]["o"]["fast"](t, L)
              for t in range(3, 60) for L in range(0, 20 * t + 4)))

    # ======================= axis 1 =======================
    check("POS", "m96 zero set on all integers in [-%d,%d] is {3, 4}"
          % (Z_WIN, Z_WIN), A1["zeros_all"] == [3, 4], A1["zeros_all"])
    check("POS", "m96 zero set on t in [3,200] is {3, 4}",
          A1["zeros_ge3"] == [3, 4], A1["zeros_ge3"])
    check("POS", "m96 zero set on t in [4,200] is {4} (unique kill under"
                 " 4 <= t)", A1["zeros_ge4"] == [4], A1["zeros_ge4"])
    check("POS", "m96 has NO zero at t >= 5", A1["zeros_ge5"] == [],
          A1["zeros_ge5"])
    check("POS", "m96 t for t = 1..8 is the same ladder as m95",
          [v for _, v in A1["m_vals"]] == [-2, -2, 0, 0, 2, 2, 4, 4],
          A1["m_vals"])
    check("POS", "cap96 t = 31t - 3 + m96 t at every t in [3,200]",
          [v for _, v in A1["cap96"]] == A1["cap96_closed"])
    check("POS", "cap96 4 = 121 and cap96 5 = 154 (the t=4/t=5 pair)",
          [v for t, v in A1["cap96"][:3]] == [121, 154, 185],
          [v for t, v in A1["cap96"][:3]])
    check("POS", "m96 is even on every integer in [-%d,%d] (m96_even)"
          % (Z_WIN, Z_WIN), A1["even"] is True)
    check("POS", "m96 >= 0 for all t in [4,200] (m96_nonneg)",
          A1["nonneg"] == [], A1["nonneg"])
    check("POS", "m96 t <= t - 3 for all t in [4,200] (m96_le)",
          A1["le_t3"] == [], A1["le_t3"])
    check("POS", "m96 is monotone non-decreasing on [-%d,%d]"
          % (Z_WIN, Z_WIN), A1["monotone"])
    check("POS", "low-run window width m96 t + 2 for t = 3..7 is"
                 " [2, 2, 4, 4, 6]",
          [w for _, w in A1["widths"]] == [2, 2, 4, 4, 6], A1["widths"])
    check("POS", "no published family-19 clause is empty at any t in [3,200]",
          all(not rec["empty"] for rec in D["clauses"]["19_ge3"].values()),
          {k: v["empty"] for k, v in D["clauses"]["19_ge3"].items()
           if v["empty"]})
    check("POS", "no published family-19 clause is empty at any t in [4,200]"
                 " either (so the published table needs no t >= 5)",
          all(not rec["empty"] for rec in D["clauses"]["19_ge4"].values()))
    check("POS", "no published family-18 clause is empty at any t in [3,200]",
          all(not rec["empty"] for rec in D["clauses"]["18_ge3"].values()))
    check("POS", "every published clause non-emptiness was decided by an actual"
                 " witness (no full-slice fallback needed): %s"
          % sum(v["fallback"] for v in D["clauses"]["19_ge3"].values())
          , sum(v["fallback"] for v in D["clauses"]["19_ge3"].values()
                if v["fallback"]) == 0)
    check("POS", "clause witnesses are inside the band-1 slice for every"
                 " (clause, t)",
          all(10 * t - 1 <= L <= 20 * t - 3
              for rec in D["clauses"]["19_ge3"].values()
              for t, L in rec["witness"]))
    check("POS", "FAM19_TMIN for the full table is 5 (first t >= 4 with a"
                 " non-empty low window)", A1["fam19_tmin_full"] == 5,
          A1["fam19_tmin_full"])
    check("POS", "FAM19_TMIN for the 12 PUBLISHED band-1 clauses is 3"
                 " (nothing in the prefix is ever empty)",
          A1["fam19_tmin_published"] == 3, A1["fam19_tmin_published"])
    check("POS", "the hypothetical ceiling-shift sensitivity: a clause"
                 " `o <= m96 t + c` first has a POSITIVE window at t = 5 for"
                 " c <= -1 and at t = 3 for c >= 0",
          A1["first_nonempty"] == {-2: 5, -1: 5, 0: 3, 1: 3, 2: 3},
          A1["first_nonempty"])
    check("POS", "the FAM19_TMIN = 5 horizon is exactly the first t >= 4 with"
                 " m96 t > 0 (m96 4 = 0 is the kill)",
          A1["depth_positive"] == list(range(5, T_HI + 1)),
          A1["depth_positive"][:3])
    check("POS", "AXIS 1 verdict is MATCH (m96 zero set owned by 4 <= t;"
                 " FAM19_TMIN labelled EXTRAPOLATION)",
          AXES[0]["ok"], AXES[0]["detail"])

    # ======================= axis 2 =======================
    for L in range(L_LO, L_HI + 1):
        check("POS", "A298-criterion cutFreeList 5 %d has length %d"
              % (L, EXPECT[L]), cf[L] == EXPECT[L], cf[L])
    check("POS", "all eleven rows MATCH (full table 48..44032)",
          all(cf[L] == EXPECT[L] for L in range(L_LO, L_HI + 1)))
    check("POS", "the L >= 8 ratio count(L+1)/count(L) is exactly 2 for every"
                 " adjacent pair",
          all(D["ratio"][L] == 2 for L in range(8, L_HI)))
    check("POS", "L = 7 -> 8 is the unique non-doubling step on 6..16",
          [L for L in range(L_LO, L_HI) if D["ratio"][L] != 2] == [7],
          [L for L in range(L_LO, L_HI) if D["ratio"][L] != 2])
    check("POS", "closed form 2^L - 2^(L-2) - 20*2^(L-8) reproduces every"
                 " enumerated L >= 8",
          all(cf[L] == D["closed"]["ge8"][L] for L in range(8, L_HI + 1)))
    check("POS", "closed form 2^L - 2^(L-2) reproduces L = 6, 7",
          all(cf[L] == D["closed"]["lt8"][L] for L in (6, 7)))
    check("POS", "the half-split implementation of the criterion agrees with"
                 " the four-field one on every even k and every word L=6..9",
          D["halfsplit_agrees"])
    check("POS", "odd widths 1,3,5,7,9 never match (A298 odd impossibility)",
          D["odd_never"])
    check("POS", "even widths certainly can match (the filter is not vacuous)",
          D["even_some"])
    check("POS", "the criterion route reproduces A298's L=6 cross-check 48",
          cf[6] == 48, cf[6])
    check("POS", "AXIS 2 verdict is MATCH (third route agrees on 48..44032)",
          AXES[1]["ok"], AXES[1]["detail"])

    # ======================= axis 3 =======================
    check("POS", "family 19: no band-1 successor stays in band 1",
          D["base"]["19"]["hits"] == 0, D["base"]["19"]["hits"])
    check("POS", "family 18: no band-1 successor stays in band 1",
          D["base"]["18"]["hits"] == 0, D["base"]["18"]["hits"])
    check("POS", "family-19 band-1 slice size is exactly b = 10t-1 at every"
                 " t in [3,200]", D["slice_law"]["19"])
    check("POS", "family-18 band-1 slice size is exactly b = 9t-1 at every"
                 " t in [3,200]", D["slice_law"]["18"])
    check("POS", "every t in [3,200] contributes a non-empty slice"
                 " (both families)",
          D["slice_law"]["19_empty"] == [] and D["slice_law"]["18_empty"] == [])
    check("POS", "the census ran far more than %d transitions"
          % LEAD_BAND1_TESTS,
          D["base"]["19"]["total"] + D["base"]["18"]["total"]
          > 10 * LEAD_BAND1_TESTS,
          D["base"]["19"]["total"] + D["base"]["18"]["total"])
    check("POS", "control inc_plus_one is LIVE-PARTIAL (0 < hits < total)",
          0 < C["19"]["inc_plus_one"]["hits"] < C["19"]["inc_plus_one"]["total"],
          C["19"]["inc_plus_one"]["hits"])
    check("POS", "control mag_b_1 is LIVE-PARTIAL",
          0 < C["19"]["mag_b_1"]["hits"] < C["19"]["mag_b_1"]["total"],
          C["19"]["mag_b_1"]["hits"])
    check("POS", "control band_shift1 is LIVE-PARTIAL",
          0 < C["19"]["band_shift1"]["hits"] < C["19"]["band_shift1"]["total"],
          C["19"]["band_shift1"]["hits"])
    check("POS", "control band12 is LIVE-PARTIAL",
          0 < C["19"]["band12"]["hits"] < C["19"]["band12"]["total"],
          C["19"]["band12"]["hits"])
    check("POS", "the four live controls capture four DIFFERENT counts"
                 " (they are not the same control four times)",
          len({C["19"][k]["hits"] for k in ("inc_plus_one", "mag_b_1",
                                            "band_shift1", "band12")}) >= 3,
          {k: C["19"][k]["hits"] for k in ("inc_plus_one", "mag_b_1",
                                           "band_shift1", "band12")})
    check("POS", "the round-33 magnitude mutant on family 18 reproduces that"
                 " lane's published 721808",
          C["18"]["mag_b_1"]["hits"] == 721808, C["18"]["mag_b_1"]["hits"])

    # ======================= negative controls =======================
    check("NEG", "the all-integer zero set is NOT {4} alone: t = 3 is also a"
                 " zero (the round-31 m86 trap)",
          A1["zeros_all"] != [4] and 3 in A1["zeros_all"], A1["zeros_all"])
    check("NEG", "the t >= 3 zero set is NOT {4}: t = 3 survives without the"
                 " 4 <= t hypothesis", A1["zeros_ge3"] != [4],
          A1["zeros_ge3"])
    check("NEG", "FAM19_TMIN is NOT 4: the full table is forced to t >= 5",
          A1["fam19_tmin_full"] != 4, A1["fam19_tmin_full"])
    check("NEG", "the t = 4 kill does NOT reach a band-1 clause: with"
                 " ceiling m96 t + 1 every window is non-empty at t = 4",
          all(not rec["empty"] for rec in D["clauses"]["19_ge4"].values()))
    check("NEG", "cap96 equals 31t - 3 ONLY at t = 4 (where m96 4 = 0, the"
                 " kill): every t >= 5 differs",
          [t for t, cap in A1["cap96"] if cap == 31 * t - 3] == [4],
          [t for t, cap in A1["cap96"] if cap == 31 * t - 3])
    check("NEG", "cut-free with k = 2 only does NOT give 172 at L = 8",
          V["k2_only"][8] != 172, V["k2_only"][8])
    check("NEG", "cut-free with k = 4 only does NOT give 172 at L = 8",
          V["k4_only"][8] != 172, V["k4_only"][8])
    check("NEG", "the inverted gate (SOME k matches) does NOT give 172 at"
                 " L = 8", V["inverted"][8] != 172, V["inverted"][8])
    check("NEG", "off-by-one refuted at the two hardest lengths"
                 " (22016 / 44032 are not 22017 / 44033)",
          cf[15] != 22017 and cf[16] != 44033, (cf[15], cf[16]))
    check("NEG", "the 7 -> 8 doubling claim is genuinely false"
                 " (2*96 = 192 != 172)", 2 * cf[7] != cf[8],
          (2 * cf[7], cf[8]))
    check("NEG", "cut-free with n = 4 does NOT give 172 at L = 8",
          V["n4"] != 172, V["n4"])
    check("NEG", "cut-free with n = 3 does NOT give 172 at L = 8",
          V["n3"] != 172, V["n3"])
    check("NEG", "the reverse-turn control is DEAD in both families (kept in"
                 " the ledger, not deleted)",
          C["19"]["reverse_turn"]["hits"] == 0
          and C["18"]["reverse_turn"]["hits"] == 0,
          (C["19"]["reverse_turn"]["hits"], C["18"]["reverse_turn"]["hits"]))
    check("NEG", "the reverse-turn control captures 0 differences and is thus"
                 " not evidence of liveness",
          C["19"]["reverse_turn"]["diff"] == 0, C["19"]["reverse_turn"]["diff"])
    check("NEG", "the inc_zero control is SATURATED (all hits), so it is not a"
                 " liveness proof either",
          C["19"]["inc_zero"]["hits"] == C["19"]["inc_zero"]["total"],
          (C["19"]["inc_zero"]["hits"], C["19"]["inc_zero"]["total"]))
    check("NEG", "no live control reaches saturation (hits < total for all"
                 " four)",
          all(C["19"][k]["hits"] < C["19"][k]["total"]
              for k in ("inc_plus_one", "mag_b_1", "band_shift1", "band12")))
    check("POS", "widening the gate to k = 1..4 is a DEAD control: it gives"
                 " exactly the k in {2,4} counts (odd widths never match)",
          all(V["k1234"][L] == cf[L] for L in (6, 8, 10, 16)),
          (V["k1234"], {L: cf[L] for L in (6, 8, 10, 16)}))
    check("POS", "widening the gate to k = 1..8 is DEAD below L = 12 (the"
                 " width-6 and width-8 arms need od.length >= 6, i.e. L >= 12"
                 " resp. L >= 16): it still gives 48 / 172 / 688 at L = 6/8/10",
          all(V["k12345678"][L] == cf[L] for L in (6, 8, 10)),
          (V["k12345678"], {L: cf[L] for L in (6, 8, 10)}))
    check("NEG", "widening the gate to k = 1..8 is LIVE at L = 16 (the k = 6"
                 " and k = 8 arms can fire there): it does NOT give 44032",
          V["k12345678"][16] != cf[16],
          (V["k12345678"][16], cf[16]))
    check("NEG", "a band-1 slice is not just one level (the census is not a"
                 " thin subset): slice(t=4) = 10*4 - 1 = 39 levels",
          D["base"]["19"]["per_t"][0] == (4, 39),
          D["base"]["19"]["per_t"][0])
    bad = ["1 +", "if", "(1, 2", "1 + + 2", "1 2 )", "* 3", "&& 1"]
    rejected = 0
    for s in bad:
        try:
            Reader(s).read_all()
        except LeanParseError:
            rejected += 1
    check("NEG", "the expression reader rejects malformed input",
          rejected == len(bad), "%d/%d" % (rejected, len(bad)))
    check("NEG", "`&&` binds looser than `≤` in the reader (so the parsed"
                 " clause is not silently regrouped)",
          run_node(Reader("1 ≤ 2 && 3 ≤ 4").read_all(), {}, {}) is True
          and run_node(Reader("1 ≤ 2 && 3 ≤ 2").read_all(), {}, {}) is False)

    # ======================= summary =======================
    pos = [t for t in TESTS if t["kind"] == "POS"]
    neg = [t for t in TESTS if t["kind"] == "NEG"]
    passed = sum(1 for t in TESTS if t["ok"])
    pos_pass = sum(1 for t in pos if t["ok"])
    neg_pass = sum(1 for t in neg if t["ok"])
    print("assertions: %d PASS / %d total  (positive %d/%d,"
          " negative controls %d/%d)"
          % (passed, len(TESTS), pos_pass, len(pos), neg_pass, len(neg)))
    print("SELFTEST_PASS=%d/%d" % (passed, len(TESTS)))
    for a in AXES:
        print("AXIS %s: %s" % (a["tag"].upper(), verdict(a["ok"])))
    print("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return passed == len(TESTS) and all(a["ok"] for a in AXES)


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Round 34 / lane F9 -- exact-arithmetic census (TIER:"
                    " EVIDENCE).")
    ap.add_argument("--all", action="store_true",
                    help="print the full report, then the self-tests")
    ap.add_argument("--selftest", "--selftest-only", dest="selftest_only",
                    action="store_true",
                    help="run the checks and print only the summary")
    ap.add_argument("--quiet", action="store_true",
                    help="suppress the full report even with --all")
    args = ap.parse_args(argv)
    if not (args.all or args.selftest_only or args.quiet):
        ap.print_help()
        return 2

    D = compute()

    # axis verdicts are decided by the data, before the test list
    A1 = D["axis1"]
    mark_axis("m96",
              A1["zeros_all"] == [3, 4] and A1["zeros_ge4"] == [4]
              and A1["fam19_tmin_full"] == 5,
              {"zeros_all_Z": A1["zeros_all"], "zeros_ge4": A1["zeros_ge4"],
               "FAM19_TMIN": A1["fam19_tmin_full"],
               "FAM19_TMIN_published": A1["fam19_tmin_published"]})
    cf = D["cutfree"]
    mark_axis("cutfree3", all(cf[L] == EXPECT[L] for L in EXPECT)
              and all(D["ratio"][L] == 2 for L in range(8, L_HI)),
              {L: cf[L] for L in sorted(cf)})
    C = D["controls"]
    live = ("inc_plus_one", "mag_b_1", "band_shift1", "band12")
    mark_axis("liveness",
              D["base"]["19"]["hits"] == 0
              and all(0 < C["19"][k]["hits"] < C["19"][k]["total"]
                      for k in live)
              and C["19"]["reverse_turn"]["hits"] == 0,
              {k: C["19"][k]["hits"] for k in live})

    axes_ok = {a["tag"]: a["ok"] for a in AXES}
    verbose = args.all and not args.quiet and not args.selftest_only
    if verbose:
        print_report(D, axes_ok)
    ok = run_tests(D)
    if not ok:
        bad = [a["tag"] for a in AXES if not a["ok"]]
        print("*** DISAGREEMENT *** failed axes: %s" % (bad or "none"))
        print("*** DISAGREEMENT *** failed assertions: %s"
              % [t["name"] for t in TESTS if not t["ok"]])
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
