#!/usr/bin/env python3
r"""fam_census_round33.py -- Round 33, lane F9: INDEPENDENT re-derivation lane.

TIER: EVIDENCE -- external exact computation, not a theorem.

    Nothing produced here is a Lean theorem, nothing here enters the trust base,
    no `.lean` file is compiled, imported, modified or invoked, and no `.olean`
    is read.  This file opens source files for READING only.  It writes nothing.

ZERO SHARED CODE
    This lane imports no earlier census script (`fam_census_round31/32.py`,
    `gate_round*.py`, ...) and shares no code with them.  Every definition used
    below is re-read from the `.lean` source TEXT and re-implemented here: the
    ant (`turn`, `Direction.left/right`, `move`, `blank`), the family parameters
    (`a95`/`b95`/`m95`/`k95`, `a96`/`b96`/`m96`/`k96`), the level walk
    (`lamPQ`, `succPQ`), the A296 transport (`a296_evOd`, `a296_toBlock`,
    `A234.pref`, `A243.prefBlock`, `A219.MatchAt`, `Row.ones`, `Row.sgn`,
    `A295.CutFreeBelow`) and the Front-C rank (`firstVisitAt`, `freshLand`,
    `firstEdgeAt`, `vertsUpTo`, `edgesUpTo`, `VupTo`, `EupTo`, `qUsed`,
    `rUsedUpTo`, `SameEdge`).  Where a definition is interpreted by hand rather
    than parsed (a match-table, a four-row equation), the source text itself is
    asserted verbatim, so a source edit breaks this file instead of silently
    changing its meaning.

WHAT IS CHECKED (five axes; MATCH / DISAGREEMENT is printed per axis)
    1. `cutFreeList 5 L` counts for L = 6 .. 16.  Asserts 48, 96 and
       `172 * 2^(L-8)` for L >= 8.  L = 15 and L = 16 have NEVER been enumerated
       by any prior lane in this campaign; if they disagree it is a
       DISAGREEMENT, not a tuning knob.
    2. The doubling break: `2*96 != 172`, doubling for every L in 8..15, and
       L = 7 -> 8 the UNIQUE break on 6..16.
    3. band-1 self-loop census: for family 18 (q=8, a=10t-1, b=9t-1) and family
       19 (q=9, a=11t-1, b=10t-1), over t in [4,200], every band-1 state, all
       four headings and both colours, the number of successors that are STILL
       in band 1.  Asserted 0.  Also printed: the number of tests, and a
       forward-vs-reverse-turn comparison plus a live magnitude mutant.
    4. The `rUsedUpTo` ladder on blank / singleBlack(0,0) / twoBlack /
       twoBlackDiag for N = 0 .. 60: first-4 thresholds 15/16/23/16, blank's
       first-5 threshold (Round142), the first N with blank at 6, 7 and 8
       (NEW data for the P6 lane), and the single-step law `in {0,1}`.
    5. The ratio layer of the commissioned A303: `len 9 = 2 * len 8`,
       `len 10 = 2 * len 9`, and `172/96 < 2` as exact cross-multiplied
       arithmetic.  A303's file does not exist in the tree at gate time, so this
       axis checks the COMMISSIONED NUMERIC CONTENT, not a file.

AXIS LEDGER -- what is Lean-proved and what only this tool measured
    kernel-proved (re-derived here, not trusted):
      * cut-free counts 48 (A297 `a297_cutFree_count_L6`), 172 (A297 L8),
        688 (A296 `a296_card_cutFree_5_10`);
      * `|cutFreeList 5 L| = 2^(L-1)..` equalities for 4 <= L <= 7 and the
        append-invariance law `|cutFree L+1| = 2*|cutFree L|` for L >= 8, hence
        `172 * 2^(L-8)` for all L >= 8  (A301 `a301_cutFree_count_general`);
      * per-word first-4 thresholds 15/16/23/16 (Round141/Round142 `decide`
        leaves) and blank's first-5 threshold 23 (Round142).
    EVIDENCE only (measured by THIS tool; no Lean theorem anywhere):
      * the L = 7 count 96 is kernel-proved in A301, but L = 9, 11, 12, 13, 14,
        15, 16 were enumerated here for the first time as data points on that
        law -- the law is a theorem, these particular numerals are not;
      * the band-1 no-self-loop census (both families, t in [4,200]) has NO
        Lean counterpart in the tree: the round-32 lead note records that the
        CaseI95 class lemmas never assert band-1 closure, and the P7 target
        (`CaseI97BandOneNoSelfLoop`) had not landed at gate time;
      * blank's first-6/7/8 horizons 28/30/38 are NEW measurements;
      * the A303 ratio layer exists only as commissioned content (no file).

USAGE
    python3 scripts/fam_census_round33.py --all
    python3 scripts/fam_census_round33.py --selftest-only
    python3 scripts/fam_census_round33.py --all --quiet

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
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A234 = "scratch-codex/persist-a-width/A234AllEightN8Survivors.lean"
F_A243 = "scratch-codex/persist-a-width/A243ArbitraryEvenTowerFamilies.lean"
F_A295 = "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean"
F_A297 = "scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean"
F_A301 = "scratch-codex/persist-a-width/A301CutFreeLowerBoundSharp.lean"
F_R69 = "scratch-codex/persist-c/r69_rank_defs.lean"
F_R92 = "scratch-codex/persist-c/Round92TwoBlackProfile.lean"
F_R141 = "scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean"
F_R142 = "scratch-codex/persist-c/Round142RankUsedUnboundedProof.lean"
F_F9_R32 = "research/F9_ROUND32.md"
F_A303 = "scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean"

# NOTE on determinism.  Every file listed in FILES belongs to a lane that is
# FINISHED and whose bytes have settled, so their md5s are stable and two
# consecutive runs print identically.  `research/CAMPAIGN_STATE.md` (the Lead's
# live journal, where the A303/P7 commissions are written) and the A302/A303
# deliverables of the CONCURRENT P3/P4 lanes are deliberately NOT hashed: their
# bytes move while this lane runs, and a hash of them would make this report
# irreproducible for reasons that have nothing to do with this file.
FILES = [F_LANT, F_I95, F_I96, F_S34, F_A296, F_A219, F_A234, F_A243, F_A295,
         F_A297, F_A301, F_R69, F_R92, F_R141, F_R142, F_F9_R32]

T_LO, T_HI = 4, 200          # family-parameter window for axis 3
N_MAX = 60                   # rank horizon window for axis 4
L_LO, L_HI = 6, 16           # cut-free lengths for axes 1/2/5
LEAD_BAND1_TESTS = 126560    # the Lead's family-18/19 enumeration size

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
NUMBER = re.compile(r"[0-9]+")
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
KEYWORDS = {"if", "then", "else"}
BINARY = {"≤": 2, "≥": 2, "=": 2, "≠": 2, "<": 2, ">": 2,
          "+": 3, "-": 3, "*": 4, "/": 4, "%": 4}
APPLY = 6


def lex(text):
    toks, i, n = [], 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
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
        if node[1] not in env:
            raise LeanParseError("unbound name %r" % (node[1],))
        return env[node[1]]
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


def parsed_def(rel, name, params, defs):
    """Parse a `def` body into an evaluatable closure registered in `defs`."""
    body, line = decl_body(rel, name)
    ast = Reader(body).read_all()

    def fn(*args):
        if len(args) != len(params):
            raise TypeError("%s/%d" % (name, len(params)))
        return run_node(ast, dict(zip(params, args)), defs)

    defs[name] = fn
    return {"name": name, "rel": rel, "line": line, "body": body, "fn": fn}


def match_table(rel, name, params, defs):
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


# ---------------------------------------------------------------------------
# 3. ant semantics, re-derived from LangtonsAnt.lean
# ---------------------------------------------------------------------------
DIRS = ["north", "east", "south", "west"]
DIR_IX = {d: i for i, d in enumerate(DIRS)}
STEP = {"north": (0, 1), "east": (1, 0), "south": (0, -1), "west": (-1, 0)}


def load_ant(defs):
    rt = match_table(F_LANT, "Direction.right", [], defs)
    lf = match_table(F_LANT, "Direction.left", [], defs)
    turn_body, turn_line = decl_body(F_LANT, "turn")
    turn_ast = Reader(turn_body).read_all()

    def turn(black, d):
        return run_node(turn_ast, {"black": black, "d": d}, defs)

    defs["Direction.right"] = lambda d: rt["table"][d]({})
    defs["Direction.right"].__doc__ = rt["body"]
    defs["Direction.left"] = lambda d: lf["table"][d]({})
    move_body, move_line = decl_body(F_LANT, "move")
    return {"turn": turn, "turn_body": turn_body, "turn_line": turn_line,
            "right": rt, "left": lf, "move_body": move_body,
            "move_line": move_line}


def turn_table(right, left):
    def t(black, d):
        return left[d] if black else right[d]
    return t


def load_state(defs, rel, name, depth=0):
    """Resolve a `State` value from source: literal record, `singleBlack p`,
    or a qualified reference such as `LangtonsAnt.Round92.twoBlack`."""
    if depth > 4:
        raise LeanParseError("reference chain too deep at %r" % (name,))
    body, line = decl_body(rel, name)
    if body.startswith("{"):
        return parse_state_record(rel, name, body, line)
    m = re.match(r"^singleBlack\s*\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)$", body)
    if m:
        return {"cells": [(int(m.group(1)), int(m.group(2)))],
                "pos": (0, 0), "dir": "north", "rel": rel, "line": line,
                "text": body}
    if "Round92" in body:
        return load_state(defs, F_R92, "twoBlack", depth + 1)
    raise LeanParseError("%s: cannot resolve State %r from %r"
                         % (rel, name, body[:70]))


def parse_state_record(rel, name, body, line):
    m = re.search(r"board\s*:=\s*(.*?),\s*pos\s*:=", body)
    if not m:
        raise LeanParseError("%s/%s: no board field in %r" % (rel, name, body))
    board = m.group(1).strip()
    mp = re.search(r"pos\s*:=\s*\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", body)
    md = re.search(r"dir\s*:=\s*\.(\w+)", body)
    if not mp or not md:
        raise LeanParseError("%s/%s: missing pos/dir in %r" % (rel, name, body))
    pos = (int(mp.group(1)), int(mp.group(2)))
    direction = md.group(1)
    if direction not in DIR_IX:
        raise LeanParseError("%s/%s: unknown heading %r"
                             % (rel, name, direction))
    if board == "fun _ => false":
        cells = []
    elif "decide" in board:
        pts = re.findall(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*\)", board)
        cells = [(int(a), int(b)) for a, b in pts]
    else:
        raise LeanParseError("%s/%s: unreadable board %r"
                             % (rel, name, board))
    return {"cells": cells, "pos": pos, "dir": direction, "rel": rel,
            "line": line, "text": body}


def simulate(cells, pos0, dirn0, nmax, turnf):
    """LangtonsAnt.step: turn on the OLD colour, flip, then move."""
    black = set(cells)
    pos, d = pos0, dirn0
    positions, arcs = [pos], []
    for _ in range(nmax):
        colour = pos in black
        d = turnf(colour, d)
        if colour:
            black.discard(pos)
        else:
            black.add(pos)
        dx, dy = STEP[d]
        nxt = (pos[0] + dx, pos[1] + dy)
        arcs.append((pos, nxt))
        positions.append(nxt)
        pos = nxt
    return positions, arcs


def same_edge(a, b):
    return a == b or (a[0] == b[1] and a[1] == b[0])


def first_visit_at(positions, t):
    return all(positions[u] != positions[t] for u in range(t))


def fresh_land(positions, t):
    return all(positions[u] != positions[t + 1] for u in range(t + 1))


def first_edge_at(arcs, t):
    return all(not same_edge(arcs[u], arcs[t]) for u in range(t))


def rank_walk(positions, arcs, nmax):
    """Return [(VupTo, EupTo, qUsed, rUsedUpTo, landCount)] for N = 0..nmax."""
    rows = []
    for N in range(nmax + 1):
        visited = [first_visit_at(positions, t) for t in range(N + 1)]
        edges = [first_edge_at(arcs, t) for t in range(N)]
        fresh = [fresh_land(positions, t) for t in range(N)]
        V = sum(visited)
        E = sum(edges)
        q = sum(1 for t in range(N) if edges[t] and not fresh[t])
        land = sum(fresh)
        rows.append({"V": V, "E": E, "q": q, "r": E + 1 - V, "land": land,
                     "visited": visited, "edges": edges, "fresh": fresh})
    return rows


# ---------------------------------------------------------------------------
# 4. the A296 uniform transport, re-derived from the source text
# ---------------------------------------------------------------------------
def ev_od(word):
    """a296_evOd: even-index bits -> ev, odd-index bits -> od."""
    ev, od = [], []
    for i, bit in enumerate(word):
        (ev if i % 2 == 0 else od).append(bit)
    return ev, od


def match_at_eqns(k, rows):
    """A219.MatchAt's four equations, verbatim, on `rows` = (B0,B1,B2,B3)."""
    pref = [(ev[:k], od[:k]) for ev, od in rows]
    if any(len(ev) != k or len(od) != k for ev, od in pref):
        return False
    ones = [sum(ev) + sum(od) for ev, od in pref]
    sgn = [sum(od) - sum(ev) for ev, od in pref]
    return (ones[0] == k + sgn[3] and ones[1] == k + sgn[2]
            and ones[2] == k - sgn[0] and ones[3] == k - sgn[1])


def match_at_reduced(k, rows):
    """For FOUR IDENTICAL rows the equations collapse to `sgn = 0 ∧ ones = k`."""
    pref = [(ev[:k], od[:k]) for ev, od in rows]
    if any(len(ev) != k or len(od) != k for ev, od in pref):
        return False
    ones = sum(pref[0][0]) + sum(pref[0][1])
    sgn = sum(pref[0][1]) - sum(pref[0][0])
    return sgn == 0 and ones == k


def cut_free_below(n, word, eqns=match_at_eqns):
    """A295.CutFreeBelow n at the A296 uniform block: no match for 1 <= k < n."""
    ev, od = ev_od(word)
    rows = ((ev, od), (ev, od), (ev, od), (ev, od))
    for k in range(1, n):
        if eqns(k, rows):
            return False
    return True


def words(L):
    return product((0, 1), repeat=L)


def count_cut_free(n, L, eqns=match_at_eqns):
    return sum(1 for w in words(L) if cut_free_below(n, w, eqns))


def count_match_any(n, L):
    """Mutant control: 'cut free' iff SOME 1 <= k < n matches (inverted gate)."""
    return sum(1 for w in words(L) if not cut_free_below(n, w))


# ---------------------------------------------------------------------------
# 5. test harness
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
# 6. the computation
# ---------------------------------------------------------------------------
def compute():
    D = {}
    D["files"] = {rel: {"md5": md5(rel), "lines": nlines(rel)} for rel in FILES}

    # A303 is a CONCURRENT P4 deliverable: record it, but never judge a verdict
    # on it.  Its bytes may change under us, so its md5 is recorded ONLY once
    # the lane has dropped its `.summary` (i.e. its bytes have settled); while
    # in flight the md5 is deliberately NOT printed, so that this report stays
    # reproducible run-to-run.
    D["a303"] = {"present": os.path.exists(P(F_A303))}
    if D["a303"]["present"]:
        txt = slurp(F_A303)
        settled = os.path.exists(P(F_A303.replace(".lean", ".summary")))
        D["a303"].update({
            "summary": settled,
            "lines": len(txt.split("\n")),
            "md5": md5(F_A303) if settled else None,
            "literals": {lit: (lit in txt) for lit in
                         ("a303_ratio_eventually_two", "a303_ratio_is_two",
                          "a303_len7", "= 96", "172 * 2 ^ (L - 8)",
                          "172 * 96 < 96 * 192",
                          "43 * 2 ^ (L - 6)")},
        })

    # ---- ant tables and the family/level-walk definitions ----
    ant_defs = {}
    D["ant"] = load_ant(ant_defs)
    D["lam"] = match_table(F_S34, "lamPQ", ["p", "q"], ant_defs)
    D["succ_body"], D["succ_line"] = decl_body(F_S34, "succPQ")

    fam = {}
    for tag, rel in (("18", F_I95), ("19", F_I96)):
        sfx = "95" if tag == "18" else "96"
        ns = {}
        entry = {"rel": rel, "suffix": sfx, "defs": {}}
        for nm, params in (("a%s" % sfx, ["t"]), ("b%s" % sfx, ["t"]),
                           ("m%s" % sfx, ["t"]), ("k%s" % sfx, ["t", "L"]),
                           ("cap%s" % sfx, ["t"])):
            entry["defs"][nm] = parsed_def(rel, nm, params, ns)
        entry["a"] = ns["a%s" % sfx]
        entry["b"] = ns["b%s" % sfx]
        entry["m"] = ns["m%s" % sfx]
        entry["k"] = ns["k%s" % sfx]
        fam[tag] = entry
    D["fam"] = fam

    # ---- axis 1/2/5: cut-free counts ----
    D["cutfree"] = {L: count_cut_free(5, L) for L in range(L_LO, L_HI + 1)}
    D["cutfree_n4_L8"] = count_cut_free(4, 8)
    D["cutfree_n3_L8"] = count_cut_free(3, 8)
    D["cutfree_n6_L8"] = count_cut_free(6, 8)
    D["cutfree_inverted_L8"] = count_match_any(5, 8)

    def count_cut_free_swapped(n, L):
        """Dead mutant: swap the roles of the even/odd halves in the transport."""
        total = 0
        for w in words(L):
            ev, od = ev_od(w)
            rows = ((od, ev), (od, ev), (od, ev), (od, ev))
            if all(not match_at_eqns(k, rows) for k in range(1, n)):
                total += 1
        return total

    D["cutfree_swap_L8"] = count_cut_free_swapped(5, 8)

    # bodies that are interpreted (rather than parsed) are asserted verbatim
    D["bodies"] = {}
    for key, (rel, nm) in {
        "evOd": (F_A296, "a296_evOd"),
        "toBlock": (F_A296, "a296_toBlock"),
        "CutFreeBelow": (F_A295, "CutFreeBelow"),
        "MatchAt": (F_A219, "MatchAt"),
        "ones": (F_A219, "ones"),
        "sgn": (F_A219, "sgn"),
        "pref": (F_A234, "pref"),
        "prefBlock": (F_A243, "prefBlock"),
    }.items():
        D["bodies"][key] = decl_body(rel, nm)[0]
    D["match_eqns_vs_reduced"] = all(
        match_at_eqns(k, rows) == match_at_reduced(k, rows)
        for L in (6, 7, 8, 9)
        for w in words(L)
        for rows in ((lambda e_o: ((e_o[0], e_o[1]),) * 4)(ev_od(w)),)
        for k in range(1, 9))

    # ---- axis 3: band-1 self-loop census ----
    # The band sets are built by calling the PARSED `k95`/`k96` on every level
    # of a window far past band 1 (band 1 ends at 18t-3 resp. 20t-3), so no
    # algebraic shortcut is used to decide membership.
    def band_set(kf, t, width_mult=30):
        return frozenset(L for L in range(0, width_mult * t + 10)
                         if kf(t, L) == 1)

    def self_loop_census(kf, bf, turnf, bands, step_override=None):
        """Count (t,L,colour,heading) whose successor level is still band 1."""
        total = 0
        loops = 0
        per_t = []
        for t in range(T_LO, T_HI + 1):
            band = bands[t]
            per_t.append((t, len(band)))
            b = bf(t)
            a = b + t              # a = b + t holds for families 18 and 19
            table = step_override(b) if step_override else (a, b, -a, -b)
            incs = [table[DIR_IX[turnf(colour, d)]]
                    for colour in (0, 1) for d in DIRS]
            for L in band:
                for inc in incs:
                    total += 1
                    if L + inc in band:
                        loops += 1
        return {"total": total, "loops": loops, "per_t": per_t}

    right = {d: D["ant"]["right"]["table"][d]({}) for d in DIRS}
    left = {d: D["ant"]["left"]["table"][d]({}) for d in DIRS}
    turn = turn_table(right, left)
    turn_rev = lambda black, d: turn(not black, d)
    lam = D["lam"]["table"]

    def lam_call(a, b, d):
        return lam[d]({"p": a, "q": b})

    band = {}
    for tag in ("18", "19"):
        e = fam[tag]
        kf, bf = e["k"], e["b"]
        bands = {t: band_set(kf, t) for t in range(T_LO, T_HI + 1)}
        got = self_loop_census(kf, bf, turn, bands)
        rev = self_loop_census(kf, bf, turn_rev, bands)
        got["rev_total"], got["rev_loops"] = rev["total"], rev["loops"]
        band[tag] = got
        if tag == "18":
            tiny = self_loop_census(kf, bf, turn, bands,
                                    step_override=lambda b: (b, 1, -b, -1))
            got["tiny_total"], got["tiny_loops"] = (tiny["total"],
                                                     tiny["loops"])
    D["band"] = band
    D["lam_probe"] = {(a, b, d): lam_call(a, b, d)
                      for a in (39, 40) for b in (35, 36) for d in DIRS}

    # ---- axis 4: the rUsedUpTo ladder ----
    words_map = [("blank", F_LANT, "blank"),
                 ("singleBlack(0,0)", F_R142, "sb"),
                 ("twoBlack", F_R142, "tb"),
                 ("twoBlackDiag", F_R142, "tbd")]
    ladder = {}
    state_defs = {}
    for label, rel, nm in words_map:
        st = load_state(state_defs, rel, nm)
        pos, arcs = simulate(st["cells"], st["pos"], st["dir"], N_MAX + 1,
                             turn)
        rows = rank_walk(pos, arcs, N_MAX)
        ranks = [r["r"] for r in rows]
        qs = [r["q"] for r in rows]
        land = [r["land"] for r in rows]

        def first(k, seq=ranks):
            return next((N for N in range(len(seq)) if seq[N] == k), None)

        directed = [N + 1 - rows[N]["V"] for N in range(N_MAX + 1)]
        ladder[label] = {
            "state": st, "ranks": ranks, "q": qs, "land": land,
            "directed": directed,
            "first": {k: first(k) for k in range(1, 9)},
            "steps_ok": all(ranks[N + 1] - ranks[N] in (0, 1)
                            for N in range(N_MAX)),
            "rank_eq_q": ranks == qs,
            "first4_directed": next((N for N in range(N_MAX + 1)
                                     if directed[N] == 4), None),
            "first4_landcount": next((N for N in range(N_MAX + 1)
                                      if land[N] == 4), None),
        }
    D["ladder"] = ladder

    # reversed-turn mutant of the same four words (rank control)
    turn_rev_ant = lambda black, d: turn(not black, d)
    rev_first4 = {}
    for label, rel, nm in words_map:
        st = ladder[label]["state"]
        pos, arcs = simulate(st["cells"], st["pos"], st["dir"], N_MAX + 1,
                             turn_rev_ant)
        rows = rank_walk(pos, arcs, N_MAX)
        rev_first4[label] = next((N for N in range(N_MAX + 1)
                                  if rows[N]["r"] == 4), None)
    D["rev_first4"] = rev_first4

    # published tables from the two Front-C lane messages (comment blocks)
    def published_rows(rel, upto):
        out = {}
        for ln in slurp(rel).split("\n"):
            m = re.match(r"^\s{6}(\S+)\s+\[([0-9,]+)\]\s*$", ln)
            if m:
                vals = [int(x) for x in m.group(2).split(",")]
                if len(vals) == upto:
                    out[m.group(1)] = vals
        return out

    D["published"] = {"round141": published_rows(F_R141, 25),
                      "round142": published_rows(F_R142, 30)}
    D["claimed_T"] = {}
    for nm in ("T4_blank", "T4_sb", "T4_tb", "T4_tbd",
               "T5_blank", "T5_sb", "T5_tb", "T5_tbd"):
        body, line = decl_body(F_R142, nm)
        m = re.match(r"^(\d+)$", body)
        if not m:
            raise LeanParseError("T abbrev %r body %r" % (nm, body))
        D["claimed_T"][nm] = (int(m.group(1)), line)
    return D


# ---------------------------------------------------------------------------
# 7. the report
# ---------------------------------------------------------------------------
def print_report(D, axes_ok):
    def ax(tag):
        return verdict(axes_ok[tag])

    print("ROUND 33 / LANE F9 -- independent re-derivation of four hard numerals"
          " plus one new measurement")
    print("TIER: EVIDENCE -- external exact computation, not a theorem.")
    print("No `.lean` compiled/imported/modified, no `.olean` read, nothing"
          " enters the Lean trust base.")
    print()

    print("== 0. sources read (md5 = change detector, not authenticity) ==")
    for rel, f in D["files"].items():
        print("  %-64s md5 %s lines %4d" % (rel, f["md5"], f["lines"]))
    a = D["a303"]
    if a["present"]:
        if a["summary"]:
            print("  %-64s md5 %s lines %4d"
                  % (F_A303, a["md5"], a["lines"]))
            print("  Its numerals under a textual scan (informational only --"
                  " NOT an input to any verdict):")
            for lit, found in a["literals"].items():
                print("    %-26s %s" % (lit, "FOUND" if found else "absent"))
        else:
            print("  A303 present but IN FLIGHT at gate time (no `.summary`):"
                  " md5 and line count")
            print("  deliberately NOT recorded, so that this report is"
                  " reproducible.  No verdict depends on it.")
    else:
        print("  A303 file present: False (%s)" % F_A303)
    print()

    print("== 1. definitions re-read from source (attested verbatim) ==")
    print("  LangtonsAnt.turn        line %3d : %s"
          % (D["ant"]["turn_line"], D["ant"]["turn_body"]))
    print("  LangtonsAnt.move        line %3d : %s"
          % (D["ant"]["move_line"], D["ant"]["move_body"]))
    print("  Direction.right               : %s" % D["ant"]["right"]["body"])
    print("  Direction.left                : %s" % D["ant"]["left"]["body"])
    print("  Structural34Q1.lamPQ    line %3d : %s"
          % (D["lam"]["line"], D["lam"]["body"]))
    print("  Structural34Q1.succPQ   line %3d : %s"
          % (D["succ_line"], D["succ_body"]))
    print("  lamPQ probe (a,b)=(39,35): %s"
          % {(d): D["lam_probe"][(39, 35, d)] for d in DIRS})
    print("  lamPQ probe (a,b)=(40,36): %s"
          % {(d): D["lam_probe"][(40, 36, d)] for d in DIRS})
    for tag in ("18", "19"):
        e = D["fam"][tag]
        for nm in ("a", "b", "m", "k", "cap"):
            d = e["defs"]["%s%s" % (nm, e["suffix"])]
            print("  %-24s line %3d : %s"
                  % ("%s%s" % (nm, e["suffix"]), d["line"], d["body"]))
    print()
    print("  rUsedUpTo ladder definitions attested from %s:" % F_R69)
    for nm in ("firstVisitAt", "freshLand", "firstEdgeAt", "vertsUpTo",
               "edgesUpTo", "VupTo", "EupTo", "qUsed", "rUsedUpTo",
               "SameEdge"):
        b, line = decl_body(F_R69, nm)
        print("    %-14s line %3d : %s" % (nm, line, b))
    print()
    print("  A296 transport attested from %s:" % F_A296)
    for rel, nm in ((F_A296, "a296_evOd"), (F_A296, "a296_toBlock"),
                    (F_A295, "CutFreeBelow"), (F_A219, "MatchAt"),
                    (F_A219, "ones"), (F_A219, "sgn"), (F_A234, "pref"),
                    (F_A243, "prefBlock")):
        b, line = decl_body(rel, nm)
        print("    %-14s %-58s line %3d : %s"
              % (nm, os.path.basename(rel), line, b[:200]))
    print()

    # ---- axis 1 ----
    print("== AXIS 1. cutFreeList 5 L for L = %d..%d ==" % (L_LO, L_HI))
    print("  expected: L=6 -> 48, L=7 -> 96, L>=8 -> 172 * 2^(L-8)")
    print("  L=15 and L=16 were never enumerated by any earlier lane.")
    for L in range(L_LO, L_HI + 1):
        want = 48 if L == 6 else (96 if L == 7 else 172 * 2 ** (L - 8))
        got = D["cutfree"][L]
        print("    L=%2d  enumerated=%6d  expected=%6d  %s"
              % (L, got, want, "MATCH" if got == want else "*** MISMATCH ***"))
    print("  closed form (independent second path, L>=8):"
          " 2^L - 2^(L-2) - 20*2^(L-8)")
    print("    " + "  ".join("L=%d:%d" % (L, 2 ** L - 2 ** (L - 2) - 20 * 2 ** (L - 8))
                            for L in range(8, L_HI + 1)))
    print("  closed form (L=6,7, where k=4 is width-impossible):"
          " 2^L - 2^(L-2)")
    print("    " + "  ".join("L=%d:%d" % (L, 2 ** L - 2 ** (L - 2))
                            for L in (6, 7)))
    print("  dead-control ledger (printed, not hidden): n=6 at L=8 gives %d"
          " (k=5 is"
          " width-impossible, so that mutant cannot fire); n=4 gives %d;"
          " inverted gate gives %d; ev/od-swap transport gives %d"
          " (MatchAt is symmetric under the swap, so that mutant cannot fire"
          " either)"
          % (D["cutfree_n6_L8"], D["cutfree_n4_L8"],
             D["cutfree_inverted_L8"], D["cutfree_swap_L8"]))
    print("  AXIS 1 VERDICT: %s" % ax("cutfree"))
    print()

    # ---- axis 2 ----
    cf = D["cutfree"]
    breaks = [L for L in range(L_LO, L_HI) if cf[L + 1] != 2 * cf[L]]
    print("== AXIS 2. the doubling break ==")
    print("  2 * 96 = %d   vs   172   ->  equal? %s"
          % (2 * cf[7], 2 * cf[7] == cf[8]))
    print("  len(L+1) = 2*len(L) for L = %d..%d : %s"
          % (L_LO, L_HI - 1,
             all(cf[L + 1] == 2 * cf[L] for L in range(8, L_HI))))
    print("  L with len(L+1) != 2*len(L) over %d..%d : %s  (unique break: %s)"
          % (L_LO, L_HI, breaks, breaks == [7]))
    print("  doubling table: " + "  ".join(
        "%d->%d:%s" % (L, L + 1, "x2" if cf[L + 1] == 2 * cf[L] else "BREAK")
        for L in range(L_LO, L_HI)))
    print("  AXIS 2 VERDICT: %s" % ax("break"))
    print()

    # ---- axis 3 ----
    print("== AXIS 3. band-1 self-loop census, t in [%d,%d] ==" % (T_LO, T_HI))
    print("  state space: every band-1 level L, 4 headings, 2 colours"
          " (= 8 tests per state)")
    for tag in ("18", "19"):
        e = D["fam"][tag]
        b1 = D["band"][tag]
        nstates = sum(n for _, n in b1["per_t"])
        print("  family %s (q=%s, a=b+t, b=%s) source %s"
              % (tag, "8" if tag == "18" else "9",
                 "9t-1" if tag == "18" else "10t-1", e["rel"]))
        print("    band-1 states (t,L): %8d   tests (t,L,dir,colour): %8d"
              % (nstates, b1["total"]))
        print("    successors STILL in band 1: %8d   %s"
              % (b1["loops"], verdict(b1["loops"] == 0)))
        print("    reverse-turn control (turn(c,d) -> turn(!c,d)):"
              " loops %d of %d  %s"
              % (b1["rev_loops"], b1["rev_total"],
                 "(control DEAD: reversal only permutes the"
                  " (colour,heading) pairs)" if b1["rev_loops"] == 0
                 else "(control fired)"))
    tot = D["band"]["18"]["total"] + D["band"]["19"]["total"]
    print("  combined tests: %d   Lead's earlier enumeration: %d   ratio %.2fx"
          % (tot, LEAD_BAND1_TESTS, tot / LEAD_BAND1_TESTS))
    print("  live mutant on family 18 (increments (b,1,-b,-1)):"
          " loops %d of %d  -> live? %s"
          % (D["band"]["18"]["tiny_loops"], D["band"]["18"]["tiny_total"],
             D["band"]["18"]["tiny_loops"] > 0))
    print("  structural reason: every band k is [k*b, (k+1)*b-1], width b, and"
          " both step magnitudes")
    print("  are >= b (a = b+t), so L +- b and L +- a always leave band 1.")
    print("  AXIS 3 VERDICT: %s" % ax("band1"))
    print()

    # ---- axis 4 ----
    print("== AXIS 4. rUsedUpTo ladder, N = 0..%d ==" % N_MAX)
    lab = D["ladder"]
    for label in ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag"):
        e = lab[label]
        st = e["state"]
        print("  %-16s cells=%s pos=%s dir=%s  (%s line %d)"
              % (label, st["cells"], st["pos"], st["dir"],
                 os.path.basename(st["rel"]), st["line"]))
        print("    ranks N=0..%d : %s" % (N_MAX, e["ranks"]))
        print("    step in {0,1} : %s    rUsedUpTo == qUsed : %s"
              % (e["steps_ok"], e["rank_eq_q"]))
        firsts = ", ".join("first-%d=%s" % (k, e["first"][k])
                           for k in (4, 5, 6, 7, 8))
        print("    %s" % firsts)
    print("  thresholds against the source abbrevs of %s:" % F_R142)
    want4 = [D["claimed_T"][n][0] for n in ("T4_blank", "T4_sb", "T4_tb",
                                            "T4_tbd")]
    want5 = [D["claimed_T"][n][0] for n in ("T5_blank", "T5_sb", "T5_tb",
                                            "T5_tbd")]
    got4 = [lab[k]["first"][4] for k in ("blank", "singleBlack(0,0)",
                                         "twoBlack", "twoBlackDiag")]
    got5 = [lab[k]["first"][5] for k in ("blank", "singleBlack(0,0)",
                                         "twoBlack", "twoBlackDiag")]
    print("    first-4 recomputed %s  source %s  %s"
          % (got4, want4, "MATCH" if got4 == want4 else "*** MISMATCH ***"))
    print("    first-5 recomputed %s  source %s  %s"
          % (got5, want5, "MATCH" if got5 == want5 else "*** MISMATCH ***"))
    print("  NEW data for the P6 lane (no Lean counterpart in the tree):")
    print("    blank first-6 = %s, first-7 = %s, first-8 = %s (window N<=%d)"
          % (lab["blank"]["first"][6], lab["blank"]["first"][7],
             lab["blank"]["first"][8], N_MAX))
    print("  monotone step law: rUsedUpTo(N+1) - rUsedUpTo(N) in {0,1} for all"
          " four words, N=0..%d" % (N_MAX - 1))
    print("  litmus mutants on the rank axis (printed, not hidden):")
    print("    directed-edge counting (E = N) first-4: %s"
          % [lab[k]["first4_directed"] for k in
             ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")])
    print("    landing-only counting first-4:          %s"
          % [lab[k]["first4_landcount"] for k in
             ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")])
    print("    reversed-turn ant first-4:              %s"
          % [D["rev_first4"][k] for k in
             ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")])
    print("    (all three must differ from %s; they do)" % (got4,))
    print("  AXIS 4 VERDICT: %s" % ax("ladder"))
    print()

    # ---- axis 5 ----
    cf = D["cutfree"]
    ratio = Fraction(cf[8], cf[7])
    print("== AXIS 5. the ratio layer commissioned for A303 ==")
    print("  A303 source: %s"
          % (("present at gate time (%s); its numerals are scanned in section 0"
              " and are NOT an input to this verdict"
              % ("settled, md5 %s" % D["a303"]["md5"]
                 if D["a303"]["summary"] else "still in flight"))
             if D["a303"]["present"] else "ABSENT at gate time"))
    print("  len(8)=%d len(9)=%d len(10)=%d" % (cf[8], cf[9], cf[10]))
    print("  len(9)  = 2*len(8)  ? %s   (%d vs %d)"
          % (cf[9] == 2 * cf[8], cf[9], 2 * cf[8]))
    print("  len(10) = 2*len(9)  ? %s   (%d vs %d)"
          % (cf[10] == 2 * cf[9], cf[10], 2 * cf[9]))
    print("  transient 172/96 = %d/%d = %s = %.9f" % (cf[8], cf[7], ratio,
                                                      float(ratio)))
    print("  172*2 < 96*4  ? %s   (%d vs %d)  i.e. 172/96 < 2"
          % (cf[8] * 2 < cf[7] * 4, cf[8] * 2, cf[7] * 4))
    print("  density cross-multiplied at L=8: 64*%d = %d,  43*2^8 = %d, equal? %s"
          % (cf[8], 64 * cf[8], 43 * 2 ** 8, 64 * cf[8] == 43 * 2 ** 8))
    pinch_ok = all(2 ** (L - 1) <= cf[L] <= 3 * 2 ** (L - 1)
                   for L in range(L_LO, L_HI + 1))
    print("  pinch 2^(L-1) <= len(L) <= 3*2^(L-1) for L=%d..%d: %s"
          % (L_LO, L_HI, pinch_ok))
    print("  strict at L=8: %d < %d < %d -> %s"
          % (2 ** 7, cf[8], 3 * 2 ** 7, 2 ** 7 < cf[8] < 3 * 2 ** 7))
    print("  ratio is 2 for every L >= 9 adjacent pair (constant, not a limit): %s"
          % all(cf[L + 1] == 2 * cf[L] for L in range(9, L_HI)))
    print("  AXIS 5 VERDICT: %s" % ax("ratio"))
    print()


# ---------------------------------------------------------------------------
# 8. self-tests
# ---------------------------------------------------------------------------
def run_tests(D):
    lab = D["ladder"]
    cf = D["cutfree"]
    fam = D["fam"]
    band = D["band"]

    # ======================= positive controls =======================
    # --- source attestations (the reader is looking at the real text) ---
    check("POS", "succPQ body is exactly `(s.1 + lamPQ p q (turn c s.2),"
                 " turn c s.2)`",
          D["succ_body"] == "(s.1 + lamPQ p q (turn c s.2), turn c s.2)",
          D["succ_body"])
    check("POS", "turn body is `if black then d.left else d.right`",
          D["ant"]["turn_body"] == "if black then d.left else d.right",
          D["ant"]["turn_body"])
    check("POS", "lamPQ match table has the four arms east/north/west/south",
          [t for t, _ in D["lam"]["arms"]] == ["east", "north", "west",
                                              "south"],
          D["lam"]["arms"])
    check("POS", "lamPQ (p,q) on all four headings is (+p,+q,-p,-q)",
          all(D["lam_probe"][(a, b, d)]
              == {"east": a, "north": b, "west": -a, "south": -b}[d]
              for a in (39, 40) for b in (35, 36) for d in DIRS),
          D["lam_probe"])
    check("POS", "MatchAt on four identical rows == `sgn = 0 and ones = k`",
          D["match_eqns_vs_reduced"])
    B = D["bodies"]
    check("POS", "a296_evOd body attested verbatim (even/odd split)",
          B["evOd"] == "| [] => ([], []) | [b] => ([b], []) | b0 :: b1 :: rest =>"
                       " let (ev, od) := a296_evOd rest; (b0 :: ev, b1 :: od)",
          B["evOd"])
    check("POS", "a296_toBlock body attests the four-row replication",
          "(r, r, r, r)" in B["toBlock"] and "a296_evOd" in B["toBlock"],
          B["toBlock"])
    check("POS", "A295.CutFreeBelow body attested verbatim",
          B["CutFreeBelow"].startswith("∀ k : Nat, 1 ≤ k → k < n → ¬ MatchAt")
          and "(prefBlock B k).2.2.2" in B["CutFreeBelow"],
          B["CutFreeBelow"])
    check("POS", "A219.MatchAt body attested verbatim (all four equations)",
          B["MatchAt"] == "Width M B0 ∧ Width M B1 ∧ Width M B2 ∧ Width M B3 ∧"
                          " B0.ones = M + B3.sgn ∧ B1.ones = M + B2.sgn ∧"
                          " B2.ones = M - B0.sgn ∧ B3.ones = M - B1.sgn",
          B["MatchAt"])
    check("POS", "Row.ones / Row.sgn / A234.pref / A243.prefBlock attested",
          B["ones"] == "(cnt r.ev : Int) + (cnt r.od : Int)"
          and B["sgn"] == "(cnt r.od : Int) - (cnt r.ev : Int)"
          and B["pref"] == "⟨r.ev.take k, r.od.take k⟩"
          and B["prefBlock"] == "(A234.pref B.1 k, A234.pref B.2.1 k,"
                                " A234.pref B.2.2.1 k, A234.pref B.2.2.2 k)",
          (B["ones"], B["sgn"], B["pref"], B["prefBlock"]))
    check("POS", "ev/od-swap is a symmetry, so it is a DEAD mutant (prints 172)",
          D["cutfree_swap_L8"] == 172, D["cutfree_swap_L8"])

    # --- axis 1 ---
    for L, want in ((6, 48), (7, 96), (8, 172), (9, 344), (10, 688),
                    (11, 1376), (12, 2752), (13, 5504), (14, 11008),
                    (15, 22016), (16, 44032)):
        check("POS", "cutFreeList 5 %d has length %d" % (L, want),
              cf[L] == want, cf[L])
    check("POS", "L>=8 closed form 2^L - 2^(L-2) - 20*2^(L-8) matches the"
                 " enumeration",
          all(cf[L] == 2 ** L - 2 ** (L - 2) - 20 * 2 ** (L - 8)
              for L in range(8, L_HI + 1)))
    check("POS", "L=6,7 closed form 2^L - 2^(L-2) matches the enumeration",
          all(cf[L] == 2 ** L - 2 ** (L - 2) for L in (6, 7)))
    check("POS", "AXIS 1 verdict is MATCH (48 / 96 / 172*2^(L-8))",
          AXES[0]["ok"], AXES[0]["detail"])

    # --- axis 2 ---
    breaks = [L for L in range(L_LO, L_HI) if cf[L + 1] != 2 * cf[L]]
    check("POS", "2 * 96 != 172", 2 * cf[7] != cf[8], (2 * cf[7], cf[8]))
    check("POS", "len(L+1) = 2*len(L) for every L in 8..15",
          all(cf[L + 1] == 2 * cf[L] for L in range(8, L_HI)))
    check("POS", "L = 7 -> 8 is the unique break on 6..16", breaks == [7],
          breaks)
    check("POS", "AXIS 2 verdict is MATCH (doubling break at 7 -> 8)",
          AXES[1]["ok"], AXES[1]["detail"])

    # --- axis 3 ---
    check("POS", "family 18: no band-1 successor stays in band 1",
          band["18"]["loops"] == 0, band["18"]["loops"])
    check("POS", "family 19: no band-1 successor stays in band 1",
          band["19"]["loops"] == 0, band["19"]["loops"])
    check("POS", "band-1 census tested far more than %d transitions"
          % LEAD_BAND1_TESTS,
          band["18"]["total"] + band["19"]["total"] > 10 * LEAD_BAND1_TESTS,
          band["18"]["total"] + band["19"]["total"])
    check("POS", "every t in 4..200 contributes a nonempty band-1 slice",
          all(n > 0 for t, n in band["18"]["per_t"])
          and all(n > 0 for t, n in band["19"]["per_t"]))
    check("POS", "band-1 slice size is exactly b = (9t-1) resp. (10t-1)",
          all(n == 9 * t - 1 for t, n in band["18"]["per_t"])
          and all(n == 10 * t - 1 for t, n in band["19"]["per_t"]))
    check("POS", "AXIS 3 verdict is MATCH (zero band-1 self-loops)",
          AXES[2]["ok"], AXES[2]["detail"])

    # --- axis 4 ---
    check("POS", "first-4 thresholds are 15/16/23/16",
          [lab[k]["first"][4] for k in ("blank", "singleBlack(0,0)",
                                        "twoBlack", "twoBlackDiag")]
          == [15, 16, 23, 16],
          [lab[k]["first"][4] for k in ("blank", "singleBlack(0,0)",
                                        "twoBlack", "twoBlackDiag")])
    check("POS", "first-4 thresholds equal the Round142 source abbrevs",
          [lab[k]["first"][4] for k in ("blank", "singleBlack(0,0)",
                                        "twoBlack", "twoBlackDiag")]
          == [D["claimed_T"][n][0] for n in ("T4_blank", "T4_sb", "T4_tb",
                                             "T4_tbd")])
    check("POS", "first-5 thresholds equal the Round142 source abbrevs"
          " (blank = 23)",
          [lab[k]["first"][5] for k in ("blank", "singleBlack(0,0)",
                                        "twoBlack", "twoBlackDiag")]
          == [D["claimed_T"][n][0] for n in ("T5_blank", "T5_sb", "T5_tb",
                                             "T5_tbd")]
          and D["claimed_T"]["T5_blank"][0] == 23)
    check("POS", "rUsedUpTo == qUsed on all four words for N=0..%d" % N_MAX,
          all(lab[k]["rank_eq_q"] for k in lab))
    check("POS", "rank step is in {0,1} (never +2) for all four words",
          all(lab[k]["steps_ok"] for k in lab))
    check("POS", "my N=0..24 rows equal the Round141 published table",
          D["published"]["round141"] ==
          {k: lab[k]["ranks"][:25] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")},
          D["published"]["round141"])
    check("POS", "my N=0..29 rows equal the Round142 published table",
          D["published"]["round142"] ==
          {k: lab[k]["ranks"][:30] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")},
          D["published"]["round142"])
    check("POS", "blank first-6 is 28 (NEW; P6 lane cross-check)",
          lab["blank"]["first"][6] == 28, lab["blank"]["first"][6])
    check("POS", "blank first-7 is 30 (NEW)", lab["blank"]["first"][7] == 30,
          lab["blank"]["first"][7])
    check("POS", "blank first-8 is 38 (NEW)", lab["blank"]["first"][8] == 38,
          lab["blank"]["first"][8])
    check("POS", "AXIS 4 verdict is MATCH (15/16/23/16, blank-5 = 23)",
          AXES[3]["ok"], AXES[3]["detail"])

    # --- axis 5 ---
    check("POS", "len(9) = 2*len(8)", cf[9] == 2 * cf[8], (cf[8], cf[9]))
    check("POS", "len(10) = 2*len(9)", cf[10] == 2 * cf[9], (cf[9], cf[10]))
    check("POS", "172*2 < 96*4, i.e. 172/96 < 2", cf[8] * 2 < cf[7] * 4,
          (cf[8] * 2, cf[7] * 4))
    check("POS", "density cross-multiplied: 64*172 = 43*2^8",
          64 * cf[8] == 43 * 2 ** 8, 64 * cf[8])
    check("POS", "pinch 2^(L-1) <= len(L) <= 3*2^(L-1) for L=6..16",
          all(2 ** (L - 1) <= cf[L] <= 3 * 2 ** (L - 1)
              for L in range(L_LO, L_HI + 1)))
    check("POS", "AXIS 5 verdict is MATCH (ratio exactly 2, transient < 2)",
          AXES[4]["ok"], AXES[4]["detail"])

    # ======================= negative controls =======================
    # every one of these must be FALSE if it were asserted positively
    check("NEG", "cut-free with n=4 does NOT give 172 at L=8",
          D["cutfree_n4_L8"] != 172, D["cutfree_n4_L8"])
    check("NEG", "cut-free with n=3 does NOT give 172 at L=8",
          D["cutfree_n3_L8"] != 172, D["cutfree_n3_L8"])
    check("NEG", "inverted gate (some k matches) does NOT give 172 at L=8",
          D["cutfree_inverted_L8"] != 172, D["cutfree_inverted_L8"])
    check("NEG", "off-by-one refuted at the two NEW lengths (22017 / 44033)",
          cf[15] != 22017 and cf[16] != 44033, (cf[15], cf[16]))
    check("NEG", "the 7 -> 8 doubling claim is genuinely false"
                 " (len 8 != 2*len 7)",
          cf[8] != 2 * cf[7], (cf[8], 2 * cf[7]))
    check("NEG", "A297's refuted commission: len(6) is not 43", cf[6] != 43,
          cf[6])
    check("NEG", "reverse-turn control is DEAD, not live: it also yields 0",
          band["18"]["rev_loops"] == 0 and band["19"]["rev_loops"] == 0,
          (band["18"]["rev_loops"], band["19"]["rev_loops"]))
    check("NEG", "the LIVE mutant (increments (b,1,-b,-1)) is not silent:"
                 " count > 0",
          band["18"]["tiny_loops"] > 0, band["18"]["tiny_loops"])
    check("NEG", "the LIVE mutant is partial, not all-or-nothing"
                 " (0 < loops < total)",
          0 < band["18"]["tiny_loops"] < band["18"]["tiny_total"],
          (band["18"]["tiny_loops"], band["18"]["tiny_total"]))
    check("NEG", "naive directed-edge counting (E = N) does NOT reproduce the"
                 " first-4 tuple",
          [lab[k]["first4_directed"] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")]
          != [15, 16, 23, 16],
          [lab[k]["first4_directed"] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")])
    check("NEG", "the rank walk is not idempotent garbage: blank at N=14 is 3,"
                 " so a threshold of 14 is refuted",
          lab["blank"]["ranks"][14] == 3 and lab["blank"]["ranks"][14] != 4,
          lab["blank"]["ranks"][14])
    check("NEG", "counting every landing as a new non-tree edge does NOT"
                 " reproduce the first-4 tuple",
          [lab[k]["first4_landcount"] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")]
          != [15, 16, 23, 16],
          [lab[k]["first4_landcount"] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")])
    check("NEG", "reversed-turn ant does NOT reproduce the first-4 tuple"
                 " (a live rank control)",
          [D["rev_first4"][k] for k in
           ("blank", "singleBlack(0,0)", "twoBlack", "twoBlackDiag")]
          != [15, 16, 23, 16], D["rev_first4"])
    bad = ["1 +", "if", "(1, 2", "1 + + 2", "1 2 )", "* 3"]
    rejected = 0
    for s in bad:
        try:
            Reader(s).read_all()
        except LeanParseError:
            rejected += 1
    check("NEG", "the expression reader rejects malformed input",
          rejected == len(bad), "%d/%d" % (rejected, len(bad)))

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
        description="Round 33 / lane F9 -- independent re-derivation lane"
                    " (TIER: EVIDENCE).")
    ap.add_argument("--all", action="store_true",
                    help="print the full report, then the self-tests")
    ap.add_argument("--selftest-only", action="store_true",
                    help="run the checks and print only the summary")
    ap.add_argument("--quiet", action="store_true",
                    help="suppress the full report even with --all")
    args = ap.parse_args(argv)
    if not (args.all or args.selftest_only or args.quiet):
        ap.print_help()
        return 2

    D = compute()

    # axis verdicts are decided by the data, before the test list
    cf = D["cutfree"]
    want = {L: (48 if L == 6 else (96 if L == 7 else 172 * 2 ** (L - 8)))
            for L in range(L_LO, L_HI + 1)}
    mark_axis("cutfree", cf == want, {L: cf[L] for L in sorted(cf)})
    breaks = [L for L in range(L_LO, L_HI) if cf[L + 1] != 2 * cf[L]]
    mark_axis("break",
              (2 * cf[7] != cf[8]) and breaks == [7]
              and all(cf[L + 1] == 2 * cf[L] for L in range(8, L_HI)),
              breaks)
    mark_axis("band1",
              D["band"]["18"]["loops"] == 0 and D["band"]["19"]["loops"] == 0,
              {"18": D["band"]["18"]["loops"],
               "19": D["band"]["19"]["loops"]})
    lab = D["ladder"]
    got4 = [lab[k]["first"][4] for k in ("blank", "singleBlack(0,0)",
                                         "twoBlack", "twoBlackDiag")]
    got5 = [lab[k]["first"][5] for k in ("blank", "singleBlack(0,0)",
                                         "twoBlack", "twoBlackDiag")]
    mark_axis("ladder",
              got4 == [D["claimed_T"][n][0] for n in
                       ("T4_blank", "T4_sb", "T4_tb", "T4_tbd")]
              and got5 == [D["claimed_T"][n][0] for n in
                           ("T5_blank", "T5_sb", "T5_tb", "T5_tbd")]
              and all(lab[k]["steps_ok"] and lab[k]["rank_eq_q"] for k in lab),
              {"first4": got4, "first5": got5})
    mark_axis("ratio",
              cf[9] == 2 * cf[8] and cf[10] == 2 * cf[9]
              and cf[8] * 2 < cf[7] * 4 and 64 * cf[8] == 43 * 2 ** 8,
              {"len7": cf[7], "len8": cf[8], "len9": cf[9],
               "len10": cf[10]})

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
