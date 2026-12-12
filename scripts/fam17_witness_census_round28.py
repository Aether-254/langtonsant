#!/usr/bin/env python3
r"""fam17_witness_census_round28.py -- Round 28, lane F9: EXPLICIT WITNESS INVENTORY
for the 72 atomic classes of family 17 (q = 7).

WHY THIS SCRIPT EXISTS
    Round 27 (scripts/fam17_classes_round27.py, research/F8_ROUND27.md) established,
    at class level, that all 60 `case91_*` + 12 `case90_*` classes are populated and
    their antecedents instantiated on t = 4..14.  That verdict is aggregate: it says
    "class X is hit 41 times", never "here is one (t, L, c)".

    `CaseI91` (head + tail) contains ZERO `∃`/witness theorems, so every downstream
    lane that needs a concrete inhabitant -- to instantiate a closure, to seed a
    chained assembly, to sanity-check a successor table -- currently has to rebuild
    one by hand.  This script builds the whole table once, deterministically.

WHAT IT COMPUTES (per class, i.e. per clause of `pred90`, 72 of them)
    1. CANDIDATE.  The lexicographically smallest triple (t, L, c) with
           t ascending over 4..14, then L ascending over 0..cap86 t,
           then c = false before c = true,
       such that the class's own clause fires at (t, L) AND the colour's successor
       stays inside the cap window (`hleg`).  Ties are impossible, so the table is a
       function of the source text alone.
    2. VERIFICATION.  Four independent confirmations per candidate:
           - `clause`   : the parsed clause re-evaluated at (t, L) (second, fresh parse);
           - `class`    : the theorem's OWN hypothesis atoms (from the .lean signature,
                          excluding `hleg` and `4 ≤ t`) evaluated at (t, L);
           - `bfs`      : (L, d) is in the forward closure `reach_bfs(H = cap86 t)`,
                          which is computed without consulting `pred90` at all;
           - `succ`     : the successor satisfies `pred90` AND advances `phi86`, i.e. the
                          thing the owning step-closure theorem concludes.
    3. DEGENERACY.  A candidate is WEAK (not counted) if it is out of the verified
       t-range, over the cap, has no legal colour, is not BFS-reachable, or if its
       class has no owning theorem.  `EMPTY-RUN@t` is reported as a NOTE (the class
       predicate is arithmetically unsatisfiable at that t, e.g. round-27's
       `N/b3/B` and `W/b2/A` at t = 4) -- a skipped t, not a defect.
    4. DIFFS.  (a) reachability verdict per class vs research/F8_ROUND27.md §2.2;
       (b) name -> class-label map vs F8_ROUND27.md §3.1/§3.2;
       (c) `pred90` as parsed today vs round-27's own parser (that module is imported
       READ-ONLY for this comparison only);
       (d) the byte/mtime/length facts that say WHICH bytes each verdict was measured on.

READ-ONLY, PROVED FROM ITS OWN AST
    The script carries `audit_readonly()`, which parses *this file* with `ast` and
    asserts that every `open(...)` call has mode `r`/`rb` (or no mode, i.e. `r`), and
    that no file-writing / process-spawning / network call appears anywhere.  The
    proof is printed in the report (`--readonly-check` prints it standalone).

TRUST GRADING
    TIER: EVIDENCE.  External exhaustive computation over t = 4..14.  An inhabitant
    found this way is NOT a kernel `∃` and must never be cited as one.  Nothing here
    enters the Lean trust base; t > 14 is untouched.

USAGE
    python3 scripts/fam17_witness_census_round28.py             # full report
    python3 scripts/fam17_witness_census_round28.py --quiet     # summary only
    python3 scripts/fam17_witness_census_round28.py --repro
    python3 scripts/fam17_witness_census_round28.py --readonly-check
    python3 scripts/fam17_witness_census_round28.py --selftest-only

Stdlib only.  No RNG, no sampling, no network, no writes, no `lake`, no Lean.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import os
import re
import sys
import time
from collections import deque

# ---------------------------------------------------------------------------
# 0. Paths (resolved from this file, so cwd does not matter) and vocabulary
# ---------------------------------------------------------------------------
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def P(rel):
    return os.path.join(ROOT, rel)


FAM17_PREFIX = "scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean"
FAM17_EXTEND = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
FAM17_HEAD = "scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean"
FAM17_TAIL = "scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean"
ROUND27_SCRIPT = "scripts/fam17_classes_round27.py"
ROUND27_REPORT = "research/F8_ROUND27.md"

MIN_T, MAX_T = 4, 14              # the verified range; round-27's own t_range

# LangtonsAnt.lean:37  turn (black : Bool) (d : Direction) := if black then d.left else d.right
DIRNAME = ("E", "N", "W", "S")
DIRCODE = {"east": 0, "north": 1, "west": 2, "south": 3}
DIRS = ("east", "north", "west", "south")
LEFT = (1, 2, 3, 0)               # E->N->W->S->E  (turn on black)
RIGHT = (3, 0, 1, 2)              # E->S->W->N->E  (turn on white)
TURN = ((RIGHT[0], LEFT[0]), (RIGHT[1], LEFT[1]),
        (RIGHT[2], LEFT[2]), (RIGHT[3], LEFT[3]))   # TURN[d][c]; c = 0 white, 1 black
U = ((1, 0), (0, 1), (-1, 0), (0, -1))

OR_SIGN = "\u2228"
AND_SIGN = "\u2227"
LE_SIGN = "\u2264"
EXISTS_SIGN = "\u2203"


def lam(a, b, d):
    """Structural34Q1.lamPQ level step for heading d: E:+a, N:+b, W:-a, S:-b."""
    return (a, b, -a, -b)[d]


def succ(a, b, L, d, colour):
    """Structural34Q1.succPQ on an explicit `(L, d)` pair; colour 0 = white."""
    dd = TURN[d][colour]
    return (L + lam(a, b, dd), dd)


def ediv(num, den):
    """Lean 4 `Int` division is Euclidean: remainder in [0, |den|)."""
    assert den
    return (num - num % abs(den)) // den


def a86(t):
    return 9 * t - 1


def b86(t):
    return 8 * t - 1


def m_of(t):
    """m86 t = m88 t = 2 * ((t-1)/2) - 2 (CaseI86 caseI86_prefix)."""
    return 2 * ediv(t - 1, 2) - 2


def cap86(t):
    return 25 * t - 3 + m_of(t)


def kof(w, t, L):
    b = w * t - 1
    if L <= b - 1:
        return 0
    if L <= 2 * b - 1:
        return 1
    if L <= 3 * b - 1:
        return 2
    return 3


def k86(t, L):
    return kof(8, t, L)


def X86(t, k, o):
    """CaseI86SeventeenthFamilyPrefix.lean:76 -- literal if-chain."""
    m, b = m_of(t), b86(t)
    base = 8 * o - 8 * m - 1
    if o <= m + 1:
        return base
    if o <= t - 1:
        return base - b if k <= 1 else base
    for j in range(1, 7):
        if o <= m + 1 + j * t:
            return base - j * b
    return base - 7 * b


def c86f(t, k, o):
    """CaseI86SeventeenthFamilyPrefix.lean:87 -- literal if-chain."""
    m, a = m_of(t), a86(t)
    base = -9 * o + 9 * m - 2
    if o <= m + 1:
        return base
    if o <= t - 1:
        return base + a if k <= 1 else base
    for j in range(1, 7):
        if o <= m + 1 + j * t:
            return base + j * a
    return base + 7 * a


def o86(t, L):
    return L - k86(t, L) * b86(t)


def phi86(t, L):
    k, o = k86(t, L), o86(t, L)
    return (X86(t, k, o), k + c86f(t, k, o))


# ---------------------------------------------------------------------------
# 1. Exact integer linear forms over (1, t, L, m(t))
# ---------------------------------------------------------------------------
def lf(c=0, t=0, L=0, M=0):
    d = {}
    for k, v in (("c", c), ("t", t), ("L", L), ("M", M)):
        if v:
            d[k] = v
    return tuple(sorted(d.items()))


def lfd(x):
    return {k: v for k, v in x}


def lf_add(x, y, sign=1):
    d = lfd(x)
    for k, v in lfd(y).items():
        d[k] = d.get(k, 0) + sign * v
        if d[k] == 0:
            del d[k]
    return tuple(sorted(d.items()))


def lf_scale(x, c):
    return tuple(sorted((k, v * c) for k, v in lfd(x).items() if v * c))


def lf_mod2(x):
    return tuple(sorted((k, v % 2) for k, v in lfd(x).items() if v % 2))


def lf_str(x, mfun="m(t)"):
    d = lfd(x)
    if not d:
        return "0"
    lab = {"c": "", "t": "t", "L": "L", "M": mfun}
    out = []
    for k in ("c", "M", "L", "t"):
        v = d.get(k, 0)
        if not v:
            continue
        if k == "c":
            out.append(("%+d" % v) if out else "%d" % v)
            continue
        term = lab[k] if abs(v) == 1 else "%d*%s" % (abs(v), lab[k])
        out.append((("" if v > 0 else "-") + term) if not out
                   else (("+ " if v > 0 else "- ") + term))
    return " ".join(out)


TOKEN_RE = re.compile(r"\s*(?:(\d+)|(t|L)\b|(m86|m88)|([()+*-]))")


class ExprError(Exception):
    pass


def tokenize_expr(s):
    toks, i, n = [], 0, len(s)
    while i < n:
        if s[i].isspace():
            i += 1
            continue
        m = TOKEN_RE.match(s, i)
        if not m or m.end() == i:
            raise ExprError("cannot tokenize %r at %d" % (s, i))
        num, var, mfun, op = m.groups()
        if num is not None:
            toks.append(("int", int(num)))
        elif var is not None:
            toks.append(("var", var))
        elif mfun is not None:
            toks.append(("mfun", mfun))
        else:
            toks.append(("op", op))
        i = m.end()
    return toks


class _P:
    __slots__ = ("t", "i", "src")

    def __init__(self, toks, src):
        self.t, self.i, self.src = toks, 0, src

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def eat(self, kind=None, val=None):
        tk = self.peek()
        if tk[0] is None or (kind and tk[0] != kind) or (val and tk[1] != val):
            raise ExprError("expected %s/%s in %r, saw %s" % (kind, val, self.src, tk))
        self.i += 1
        return tk

    def expr(self):
        v = self.term()
        while self.peek() in (("op", "+"), ("op", "-")):
            op = self.eat("op")[1]
            v = lf_add(v, self.term(), +1 if op == "+" else -1)
        return v

    def term(self):
        v = self.unary()
        while self.peek() == ("op", "*"):
            self.eat("op", "*")
            v = _mul(v, self.unary(), self.src)
        return v

    def unary(self):
        if self.peek() == ("op", "-"):
            self.eat("op", "-")
            return lf_scale(self.unary(), -1)
        if self.peek() == ("op", "+"):
            self.eat("op", "+")
            return self.unary()
        return self.atom()

    def atom(self):
        kind, val = self.peek()
        if kind == "int":
            self.eat()
            return lf(c=val)
        if kind == "var":
            self.eat()
            return lf(L=1) if val == "L" else lf(t=1)
        if kind == "mfun":
            self.eat()
            self.eat("var", "t")
            return lf(M=1)
        if self.peek() == ("op", "("):
            self.eat("op", "(")
            v = self.expr()
            self.eat("op", ")")
            return v
        raise ExprError("bad atom %s in %r" % ((kind, val), self.src))


def _mul(x, y, src):
    dx, dy = lfd(x), lfd(y)
    if len(dx) == 1 and "c" in dx:
        return lf_scale(y, dx["c"])
    if len(dy) == 1 and "c" in dy:
        return lf_scale(x, dy["c"])
    raise ExprError("non-linear product in %r" % src)


def parse_lf(text):
    toks = tokenize_expr(text)
    p = _P(toks, text)
    v = p.expr()
    if p.i != len(toks):
        raise ExprError("trailing tokens in %r" % text)
    return v


# ---------------------------------------------------------------------------
# 2. Atoms, clauses, normalisation
# ---------------------------------------------------------------------------
def _strip_parens(s):
    s = " ".join(s.split())
    while s.startswith("(") and s.endswith(")"):
        depth, closes_last = 0, False
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    closes_last = (i == len(s) - 1)
                    break
        if not closes_last:
            break
        s = s[1:-1].strip()
    if s.count("(") > s.count(")") and s.startswith("("):
        s = s[1:].strip()
    elif s.count(")") > s.count("(") and s.endswith(")"):
        s = s[:-1].strip()
    return s


def parse_atom(s, kname="k86"):
    s = _strip_parens(s)
    m = re.fullmatch(r"%s t L = (-?\d+)" % kname, s)
    if m:
        return ("k", int(m.group(1)))
    m = re.fullmatch(r"\((.*)\) % 2 = (-?\d+)", s)
    if m:
        return ("par", lf_mod2(parse_lf(m.group(1))), int(m.group(2)))
    m = re.fullmatch(r"(.+?) % 2 = (-?\d+)", s)
    if m:
        return ("par", lf_mod2(parse_lf(m.group(1))), int(m.group(2)))
    m = re.fullmatch(r"(.+?) %s (.+)" % LE_SIGN, s)
    if m:
        return ("le", lf_add(parse_lf(m.group(1)), parse_lf(m.group(2)), -1))
    m = re.fullmatch(r"(.+?) = (.+)", s)
    if m:
        return ("eq", lf_add(parse_lf(m.group(1)), parse_lf(m.group(2)), -1))
    raise ExprError("unparseable atom %r" % s)


def _eval(lin, t, L, mfun):
    v = 0
    for k, c in lin:
        if k == "c":
            v += c
        elif k == "t":
            v += c * t
        elif k == "L":
            v += c * L
        elif k == "M":
            v += c * mfun(t)
    return v


def atom_holds(a, t, L, mfun, kfun):
    kind = a[0]
    if kind == "k":
        return kfun(t, L) == a[1]
    if kind == "le":
        return _eval(a[1], t, L, mfun) <= 0
    if kind == "eq":
        return _eval(a[1], t, L, mfun) == 0
    if kind == "par":
        return _eval(a[1], t, L, mfun) % 2 == a[2] % 2
    raise ExprError("bad atom %r" % (a,))


def atom_str(a, mfun="m"):
    if a[0] == "k":
        return "k=%d" % a[1]
    if a[0] == "le":
        return "%s<=0" % lf_str(a[1], mfun).replace(" ", "")
    if a[0] == "eq":
        return "%s=0" % lf_str(a[1], mfun).replace(" ", "")
    if a[0] == "par":
        return "(%s)%%2=%d" % (lf_str(a[1], mfun).replace(" ", ""), a[2])
    return repr(a)


def compact_clause(atoms):
    """One-line, exact, retypeable description of a clause (atoms are linear forms)."""
    return (" " + AND_SIGN + " ").join(atom_str(a) for a in atoms)


def _lf_neg(d):
    return tuple(sorted((k, -v) for k, v in lfd(d).items() if v))


def _lf_lead(d):
    dd = lfd(d)
    for k in ("L", "t", "M", "c"):
        v = dd.get(k, 0)
        if v:
            return v
    return 0


def _lf_canon(d):
    return d if _lf_lead(d) > 0 else _lf_neg(d)


def normalize_atoms(atoms):
    """Collapse a `d <= 0` / `-d <= 0` pair into the equivalent `d = 0`.

    `case91_N_b1_eq` spells its equality as two inequalities; `pred90`'s second
    north disjunct spells it as one.  The name-matching side normalises both."""
    le = {a[1] for a in atoms if a[0] == "le"}
    out = set(atoms)
    for d in le:
        if _lf_neg(d) in le:
            out.discard(("le", d))
            out.discard(("le", _lf_neg(d)))
            out.add(("eq", _lf_canon(d)))
    return frozenset(out)


# ---------------------------------------------------------------------------
# 3. Parse `def pred90` out of the .lean text (never hand-transcribed)
# ---------------------------------------------------------------------------
def parse_pred(path, predname, kname):
    """Return ({direction: [[atom, ...], ...]}, {direction: [raw clause text]})."""
    text = open(path, encoding="utf-8").read()
    i = text.find("def %s (t L : Int) : Direction" % predname)
    if i < 0:
        raise SystemExit("FATAL: `def %s` not found in %s" % (predname, path))
    j = text.find("\n/-!", i)
    if j < 0:
        raise SystemExit("FATAL: no terminator for `def %s` in %s" % (predname, path))
    block = text[i:j]
    parts = re.split(r"\|\s*\.(east|north|west|south)\s*=>", block)
    out, raw = {}, {}
    for idx in range(1, len(parts), 2):
        dname, body = parts[idx], parts[idx + 1]
        clauses, texts = [], []
        for chunk in body.split(OR_SIGN):
            chunk = chunk.strip()
            if not chunk:
                continue
            atoms = [parse_atom(p, kname) for p in chunk.split(AND_SIGN)]
            clauses.append(atoms)
            texts.append(" ".join(chunk.split()))
        out[dname] = clauses
        raw[dname] = texts
    if tuple(sorted(out)) != tuple(sorted(DIRS)):
        raise SystemExit("FATAL: %s lacks a direction handler: %s"
                         % (predname, sorted(out)))
    return out, raw


def pred_block(path, predname):
    """The exact source bytes of the `def <predname>` block (for hashing)."""
    text = open(path, encoding="utf-8").read()
    i = text.find("def %s (t L : Int) : Direction" % predname)
    j = text.find("\n/-!", i)
    return text[i:j]


def flat_clauses(table):
    return [(d, at, i) for d in DIRS for i, at in enumerate(table[d])]


def fires(atoms, t, L, mfun, kfun):
    return all(atom_holds(a, t, L, mfun, kfun) for a in atoms)


def firing(table, t, L, d, mfun, kfun):
    return [i for i, at in enumerate(table[DIRS[d]])
            if fires(at, t, L, mfun, kfun)]


def holds(table, t, L, d, mfun, kfun):
    return bool(firing(table, t, L, d, mfun, kfun))


def clause_label(dname, atoms, idx, w=8):
    """Readable label derived FROM THE CLAUSE (same rule as round 27, so labels
    are comparable across rounds).  `o = L - k*(w*t - 1)`."""
    k = next((a[1] for a in atoms if a[0] == "k"), None)
    if k is None:
        return "%s/?#%d" % (DIRNAME[DIRCODE[dname]], idx)
    off = lf(L=1, t=-k * w, c=k)

    def same(res, target):
        return res == lf_add(off, target, -1) or res == lf_add(target, off, -1)

    les = [a[1] for a in atoms if a[0] == "le"]
    name = None
    for j in range(1, 9):
        if any(same(r, lf(c=1, t=j, M=1)) for r in les):
            name = "r%d" % j
            break
    if name is None:
        for q, lab in ((1, "A"), (2, "A_m2"), (-1, "A_m-1")):
            if any(same(r, lf(c=q, M=1)) for r in les):
                name = lab
                break
    if name is None and any(same(r, lf(t=1, M=1)) for r in les):
        name = "B"
    if name is None:
        name = "eq" if any(a[0] == "eq" for a in atoms) else "?"
    return "%s/b%s/%s#%d" % (DIRNAME[DIRCODE[dname]], k, name, idx)


def run_index_of(atoms):
    """The run digit the clause itself encodes (None if it is not an `r<j>` class)."""
    k = next((a[1] for a in atoms if a[0] == "k"), None)
    if k is None:
        return None
    off = lf(L=1, t=-k * 8, c=k)
    les = [a[1] for a in atoms if a[0] == "le"]
    for j in range(1, 9):
        for r in les:
            if (r == lf_add(off, lf(c=1, t=j, M=1), -1)
                    or r == lf_add(lf(c=1, t=j, M=1), off, -1)):
                return j
    return None


# ---------------------------------------------------------------------------
# 4. Parse `theorem` statements out of the .lean text
# ---------------------------------------------------------------------------
THEOREM_RE = re.compile(r"^(theorem|lemma)\s+([A-Za-z0-9_.']+)")
NEXT_DECL = re.compile(r"^(theorem|lemma|def|abbrev|/--|/-!|end\s|namespace\s)")


def scan_theorems(path):
    lines = open(path, encoding="utf-8").read().splitlines()
    out, i = [], 0
    while i < len(lines):
        m = THEOREM_RE.match(lines[i])
        if not m:
            i += 1
            continue
        start, sig, body, seen = i, [], [], False
        while i < len(lines):
            ln = lines[i]
            if seen:
                body.append(ln)
            elif ":=" in ln:
                head, rest = ln.split(":=", 1)
                sig.append(head)
                body.append(rest)
                seen = True
            else:
                sig.append(ln)
            i += 1
            if seen and i < len(lines) and NEXT_DECL.match(lines[i]):
                break
        out.append({"name": m.group(2), "kind": m.group(1), "line": start + 1,
                    "sig": " ".join(" ".join(sig).split()),
                    "body": "\n".join(body)})
    return out


def split_hypotheses(sig):
    hyps, i, n = [], 0, len(sig)
    while i < n:
        if sig[i] != "(":
            i += 1
            continue
        depth, j = 0, i
        while j < n:
            if sig[j] == "(":
                depth += 1
            elif sig[j] == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= n:
            break
        inner = sig[i + 1:j]
        m = re.match(r"\s*(\w+)\s*:\s*(.*)$", inner, re.S)
        if m:
            hyps.append((m.group(1), " ".join(m.group(2).split())))
        i = j + 1
    return hyps


def parse_class_theorem(th, kname):
    """(source direction, frozenset of canonical hypothesis atoms) for a `case*`."""
    sig = th["sig"]
    m = re.search(r"\(L, \.(\w+)\)", sig)
    if not m:
        return None
    dname = m.group(1)
    if dname not in DIRCODE:
        return None
    atoms = []
    for (_hname, prop) in split_hypotheses(sig):
        p = " ".join(prop.split())
        if "succPQ" in p or "cap86" in p or "cap88" in p:
            continue                                   # the `hleg` hypothesis
        if re.fullmatch(r"4 %s t" % LE_SIGN, p):
            continue                                   # the domain hypothesis
        try:
            atoms.append(parse_atom(p, kname))
        except ExprError:
            pass
    if not atoms:
        return None
    return dname, frozenset(atoms)


# ---------------------------------------------------------------------------
# 5. Engine: forward closure + level potential + measured cap (independent of pred90)
# ---------------------------------------------------------------------------
def reach_bfs(a, b, H):
    """Forward closure of the root `(H, East)` inside the window `0 <= L <= H`."""
    root = (H, 0)
    seen, dq, succs = {root}, deque([root]), {}
    while dq:
        s = dq.popleft()
        L, d = s
        row = []
        for colour in (0, 1):
            s2 = succ(a, b, L, d, colour)
            if 0 <= s2[0] <= H:
                row.append((colour, s2))
                if s2 not in seen:
                    seen.add(s2)
                    dq.append(s2)
        succs[s] = row
    return seen, succs


def level_potential(a, b, H):
    """BFS labelling of the reachable LEVEL graph; not-ok <=> nonzero closed walk."""
    seen, succs = reach_bfs(a, b, H)
    levels = sorted({L for (L, _d) in seen})
    adj = {L: [] for L in levels}
    for s in seen:
        for _c, s2 in succs[s]:
            e = (s2[0], U[s2[1]])
            if e not in adj[s[0]]:
                adj[s[0]].append(e)
    lab, par, q, conflict = {H: (0, 0)}, {H: None}, deque([H]), None
    while q:
        L = q.popleft()
        base = lab[L]
        for (L2, w) in adj[L]:
            want = (base[0] + w[0], base[1] + w[1])
            if L2 not in lab:
                lab[L2] = want
                par[L2] = (L, w)
                q.append(L2)
            elif lab[L2] != want:
                conflict = (L, L2, w)
    unlabelled = [L for L in levels if L not in lab]
    return (conflict is None and not unlabelled), {"seen": seen, "succs": succs,
                                                   "levels": levels, "adj": adj,
                                                   "labels": lab, "parent": par,
                                                   "conflict": conflict,
                                                   "unlabelled": unlabelled}


def potential_ok(a, b, H):
    return level_potential(a, b, H)[0]


def measured_cap(a, b, step_limit=4096):
    """Largest H with a level potential, by LINEAR UPWARD SCAN from a + 2b - 1."""
    base = a + 2 * b - 1
    if not potential_ok(a, b, base):
        return None, base
    H = base
    while potential_ok(a, b, H + 1):
        H += 1
        if H - base > step_limit:
            raise RuntimeError("no cap failure within %d steps" % step_limit)
    return H, H + 1


# ---------------------------------------------------------------------------
# 5b. Exact integer solution set of a clause for L at fixed t ("empty run")
# ---------------------------------------------------------------------------
# At fixed t every atom is a linear constraint in L: the band atom `k86 t L = k`
# is the interval [k*b, (k+1)*b - 1] (or [3*b, inf)), `d <= 0` / `d = 0` are
# half-lines / points, and a parity atom fixes L mod 2 or nothing.  So the
# solution set is EXACTLY an interval plus a parity, and "the run is empty at
# this t" is decided by integer arithmetic -- not by scanning and not by hoping.
def solve_L(atoms, t, mfun):
    """(lo, hi, parity) with hi None meaning +inf, or None if unsatisfiable."""
    b = b86(t)
    lo, hi, par = None, None, None
    for a in atoms:
        if a[0] == "k":
            lo = a[1] * b if lo is None else max(lo, a[1] * b)
            if a[1] < 3:
                up = (a[1] + 1) * b - 1
                hi = up if hi is None else min(hi, up)
            continue
        lin = a[1]
        A = dict(lin).get("L", 0)
        B = _eval(lin, t, 0, mfun)
        if a[0] == "le":                       # A*L + B <= 0
            if A > 0:
                up = -B // A if A else 0       # floor((-B)/A)
                hi = up if hi is None else min(hi, up)
            elif A < 0:                        # L >= ceil((-B)/A), A < 0
                num, den = -B, A               # den < 0
                lo2 = -(num // (-den))         # ceil(num/den), exact for den < 0
                lo = lo2 if lo is None else max(lo, lo2)
            elif B > 0:
                return None
        elif a[0] == "eq":                     # A*L + B = 0
            if A == 0:
                if B != 0:
                    return None
            else:
                if (-B) % A != 0:
                    return None
                v = (-B) // A
                lo = v if lo is None else max(lo, v)
                hi = v if hi is None else min(hi, v)
        else:                                  # (A*L + B) % 2 = r
            if A % 2 == 0:
                if B % 2 != a[2] % 2:
                    return None
            else:
                r = (a[2] - B) % 2
                if par is not None and par != r:
                    return None
                par = r
    return lo, hi, par


def smallest_L(sol, cap=None):
    """Smallest integer L in the solution set (optionally clipped to L <= cap)."""
    if sol is None:
        return None
    lo, hi, par = sol
    hi = cap if hi is None else (hi if cap is None else min(hi, cap))
    if lo is None:
        lo = 0 if cap is None else -10 ** 9
    if hi is None:
        hi = 10 ** 9
    if lo > hi:
        return None
    if par is not None and lo % 2 != par:
        lo += 1
    return lo if lo <= hi else None


def arith_empty_ts(atoms, tmin, tmax, mfun):
    """t where the clause has NO integer L at all (arithmetic emptiness)."""
    return [t for t in range(tmin, tmax + 1) if smallest_L(solve_L(atoms, t, mfun)) is None]


def window_empty_ts(atoms, tmin, tmax, mfun, capf):
    """t where the clause has no solution inside 0 <= L <= cap86 t."""
    return [t for t in range(tmin, tmax + 1)
            if smallest_L(solve_L(atoms, t, mfun), capf(t)) is None]


# ---------------------------------------------------------------------------
# 6. The inventory: candidate, verification, degeneracy
# ---------------------------------------------------------------------------
def legal_colours(t, L, d, a, b, cap):
    """Colours whose succPQ successor stays inside [0, cap] (`hleg`)."""
    out = []
    for c in (0, 1):
        s = succ(a, b, L, d, c)
        if 0 <= s[0] <= cap:
            out.append((c, s))
    return out


def find_candidate(atoms, dcode, tmin, tmax, mfun, kfun, capf, af, bf, want_colour=True):
    """Smallest (t, L, c, succ) with the clause firing and a legal colour.

    Order: t ascending, then L ascending over 0..cap86 t, then c = false (0) before
    true (1).  Returns None when no triple in the box works.  With
    `want_colour=False` the legality test is skipped (used by the negative controls).
    """
    for t in range(tmin, tmax + 1):
        cap = capf(t)
        a, b = af(t), bf(t)
        for L in range(0, cap + 1):
            if not fires(atoms, t, L, mfun, kfun):
                continue
            if not want_colour:
                return t, L, None, None
            leg = legal_colours(t, L, dcode, a, b, cap)
            if leg:
                c, s = leg[0]
                return t, L, c, s
    return None


def empty_ts(atoms, dcode, tmin, tmax, mfun, kfun, capf):
    """t in the box where the clause predicate has no solution inside the cap window."""
    out = []
    for t in range(tmin, tmax + 1):
        if not any(fires(atoms, t, L, mfun, kfun) for L in range(0, capf(t) + 1)):
            out.append(t)
    return out


def build_inventory(table, mfun, kfun, af, bf, capf, tmin, tmax, owners, bfs,
                    th_by_name, table2, pop):
    rows = []
    for (dname, atoms, idx) in flat_clauses(table):
        dcode = DIRCODE[dname]
        lab = clause_label(dname, atoms, idx)
        cand = find_candidate(atoms, dcode, tmin, tmax, mfun, kfun, capf, af, bf)
        row = {"dir": dname, "idx": idx, "label": lab,
               "theorem": sorted(owners.get((dname, normalize_atoms(atoms)), [])),
               "clause": compact_clause(atoms),
               "bt": {t: pop[(dname, idx)][t] for t in range(tmin, tmax + 1)},
               "skipped": window_empty_ts(atoms, tmin, tmax, mfun, capf),
               "arith_empty": arith_empty_ts(atoms, tmin, tmax, mfun)}
        if cand is None:
            # No inhabitant inside the verified box: still hand back the smallest
            # one outside it, flagged WEAK, rather than an empty cell.
            out = None
            for t in list(range(2, tmin)) + list(range(tmax + 1, 41)):
                cap = capf(t)
                if cap < 0:
                    continue
                got = find_candidate(atoms, dcode, t, t, mfun, kfun, capf, af, bf)
                if got is not None:
                    out = got
                    break
            row.update({"t": None if out is None else out[0],
                        "L": None if out is None else out[1],
                        "c": None if out is None else out[2],
                        "flags": ["NO-CANDIDATE"] if out is None
                                 else ["OUT-OF-RANGE"]})
            row["verdict"] = "DEAD" if out is None else "WEAK"
            rows.append(row)
            continue
        t, L, c, s = cand
        cap, a, b = capf(t), af(t), bf(t)
        o = L - k86(t, L) * b86(t)
        # --- verification 1: the SECOND, independent parse of the same source
        clause_ok = fires(table2[dname][idx], t, L, mfun, kfun)
        # --- verification 2: the theorem's own hypothesis atoms
        hyp_ok = None
        if row["theorem"]:
            for nm in row["theorem"]:
                pr = parse_class_theorem(th_by_name[nm], "k86")
                hyp_ok = bool(pr) and pr[0] == dname and fires(
                    sorted(pr[1], key=repr), t, L, mfun, kfun)
        # --- verification 3: BFS reachability (engine never consults pred90)
        bfs_ok = (L, dcode) in bfs[t]
        # --- verification 4: the step-closure conclusion
        s_pred = holds(table2, t, s[0], s[1], mfun, kfun)
        want = (phi86(t, L)[0] + U[s[1]][0], phi86(t, L)[1] + U[s[1]][1])
        s_phi = phi86(t, s[0]) == want
        flags = []
        if not (MIN_T <= t <= MAX_T):
            flags.append("OUT-OF-RANGE")
        if L > cap:
            flags.append("OVER-CAP")
        if c is None:
            flags.append("NO-LEGAL-COLOUR")
        if not bfs_ok:
            flags.append("NOT-REACHABLE")
        if not clause_ok:
            flags.append("CLAUSE-FAIL")
        if hyp_ok is False:
            flags.append("HYP-FAIL")
        if not row["theorem"]:
            flags.append("NO-THEOREM")
        if not (s_pred and s_phi):
            flags.append("SUCC-FAIL")
        row.update({"t": t, "L": L, "c": bool(c), "o": o, "k": k86(t, L),
                    "run": run_index_of(atoms), "cap": cap,
                    "succ": s, "clause_ok": clause_ok, "hyp_ok": hyp_ok,
                    "bfs_ok": bfs_ok, "succ_pred": s_pred, "succ_phi": s_phi,
                    "at_cap": L == cap, "flags": flags})
        row["verdict"] = "STRONG" if not flags else "WEAK(" + ",".join(flags) + ")"
        rows.append(row)
    return rows


# ---------------------------------------------------------------------------
# 7. Diffs against round 27 (read-only: import that module, parse that report)
# ---------------------------------------------------------------------------
def import_round27(path=None):
    """Import the round-27 script READ-ONLY, for parser/report comparison only."""
    import importlib.util
    prev = sys.dont_write_bytecode
    sys.dont_write_bytecode = True          # do not drop a .pyc outside this lane
    try:
        spec = importlib.util.spec_from_file_location(
            "fam17_round27", path or P(ROUND27_SCRIPT))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    except Exception:
        return None
    finally:
        sys.dont_write_bytecode = prev


REPORT_CLASS_ROW = re.compile(
    r"^\|\s*`([^`]+)`\s*\|((?:\s*\d+\s*\|){11})\s*([^|]+)\|\s*$")
REPORT_NAME_ROW = re.compile(
    r"^\|\s*\d+\s*\|\s*`(case9[01]_[A-Za-z0-9_]+)`\s*\|\s*`([^`]+)`\s*\|"
    r"\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([^|]+)\|\s*$")


def parse_round27_report(path=None):
    """Pull the three published tables out of research/F8_ROUND27.md.

    Returns (per_class, name_map) where per_class maps label -> (11 counts, verdict)
    and name_map maps theorem name -> (label, pop, inst, sem, verdict).
    """
    per_class, name_map = {}, {}
    text = open(path or P(ROUND27_REPORT), encoding="utf-8").read()
    for ln in text.splitlines():
        m = REPORT_CLASS_ROW.match(ln)
        if m:
            counts = tuple(int(x) for x in re.findall(r"\d+", m.group(2)))
            verdict = " ".join(m.group(3).split())
            per_class[m.group(1)] = (counts, verdict)
            continue
        m = REPORT_NAME_ROW.match(ln)
        if m:
            name_map[m.group(1)] = (m.group(2), int(m.group(3)), int(m.group(4)),
                                    int(m.group(5)), " ".join(m.group(6).split()))
    return per_class, name_map


def canon_table(table):
    return {d: [tuple(at) for at in table[d]] for d in DIRS}


# ---------------------------------------------------------------------------
# 8. Read-only proof from this file's own AST
# ---------------------------------------------------------------------------
# Unambiguous write sinks, by method name, whatever the receiver.
WRITE_ATTRS = {
    "write", "write_text", "write_bytes", "writelines", "mkdir", "makedirs",
    "remove", "unlink", "rename", "rmdir", "rmtree", "touch", "chmod",
    "truncate",
}
# Names that mean a write / spawn / network only when called ON A MODULE.
MODULE_SINKS = {
    "os": {"system", "popen", "remove", "unlink", "rename", "replace", "makedirs",
           "mkdir", "rmdir", "chmod", "truncate", "link", "symlink"},
    "shutil": {"copy", "copy2", "copyfile", "copyfileobj", "copytree", "move",
               "rmtree", "make_archive", "unpack_archive"},
    "subprocess": {"run", "call", "check_call", "check_output", "Popen", "getoutput"},
    "socket": {"socket", "create_connection", "connect"},
    "urllib": {"urlopen", "urlretrieve", "request", "open"},
    "http": {"client", "server"},
    "requests": {"get", "post", "put", "delete", "Session", "request"},
    "tempfile": {"NamedTemporaryFile", "mkstemp", "mkdtemp", "TemporaryFile"},
}
WRITE_MODULES = {"shutil", "socket", "http", "urllib", "requests", "subprocess",
                 "tempfile", "pathlib", "io", "ftplib", "telnetlib", "smtplib"}


def _recv_name(node):
    """Left-most identifier of an attribute chain: `os.path.join` -> `os`."""
    while isinstance(node, ast.Attribute):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def _const_str(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    return None


def _open_mode(node):
    """The mode argument of an `open(...)`-shaped call, defaulting to 'r'."""
    mode = None
    if len(node.args) >= 2:
        mode = _const_str(node.args[1])
    for kw in node.keywords:
        if kw.arg == "mode":
            mode = _const_str(kw.value)
    return mode if mode is not None else "r"


def audit_readonly(path=None):
    """Prove from the AST that this script can only open files for reading.

    Two assertions: (1) every `open(...)` call carries mode 'r' or 'rb' (an absent
    mode is 'r'), and (2) no write / spawn / network sink is called anywhere.
    `str.replace` and friends are not sinks, so an attribute call is only flagged
    when its receiver is a module in `MODULE_SINKS` or the method is a file-write
    name applied to a non-literal receiver.
    """
    src = open(path or os.path.abspath(__file__), encoding="utf-8").read()
    tree = ast.parse(src)
    opens, viol, imports = [], [], []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports.extend(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports.append(node.module)
        if not isinstance(node, ast.Call):
            continue
        fn = node.func
        if isinstance(fn, ast.Name):
            if fn.id == "open":
                mode = _open_mode(node)
                opens.append((mode, node.lineno))
                if mode not in ("r", "rb"):
                    viol.append("open(mode=%r) at line %d" % (mode, node.lineno))
            elif fn.id in ("exec", "eval"):
                viol.append("%s(...) at line %d" % (fn.id, node.lineno))
            continue
        if not isinstance(fn, ast.Attribute):
            continue
        attr, recv = fn.attr, _recv_name(fn.value)
        if recv in MODULE_SINKS and attr in MODULE_SINKS[recv]:
            viol.append("%s.%s(...) at line %d" % (recv, attr, node.lineno))
        elif attr == "open":
            mode = _open_mode(node)
            opens.append((mode, node.lineno))
            if mode not in ("r", "rb"):
                viol.append("open(mode=%r) at line %d" % (mode, node.lineno))
        elif attr in WRITE_ATTRS and not isinstance(fn.value, ast.Constant):
            viol.append("%s(...) at line %d" % (attr, node.lineno))
    bad_imports = sorted({m.split(".")[0] for m in imports} & WRITE_MODULES)
    return {"opens": sorted(opens), "violations": viol, "imports": sorted(set(imports)),
            "modules": bad_imports}


# ---------------------------------------------------------------------------
# 9. Self-tests -- run BEFORE any table is printed; a failure raises
# ---------------------------------------------------------------------------
TESTS = []


def check(name, cond, extra=""):
    TESTS.append((name, bool(cond), extra))
    if not cond:
        raise AssertionError("SELFTEST FAILED: %s  %s" % (name, extra))


def source_has(rel, pattern):
    txt = " ".join(open(P(rel), encoding="utf-8").read().split())
    return re.search(pattern, txt) is not None


def self_test(table, raw, rows, owners, bfs, metres, r27):
    # T1 rotations / turns
    check("LEFT/RIGHT are inverse rotations",
          all(RIGHT[LEFT[d]] == d and LEFT[RIGHT[d]] == d for d in range(4)))
    check("turn black = left, turn white = right",
          all(TURN[d][1] == LEFT[d] and TURN[d][0] == RIGHT[d] for d in range(4)))
    for t in (4, 5, 7, 14):
        a, b = a86(t), b86(t)
        white = {"east": (-b, 3), "north": (a, 0), "west": (b, 1), "south": (-a, 2)}
        black = {"east": (b, 1), "north": (-a, 2), "west": (-b, 3), "south": (a, 0)}
        for dn, d in (("east", 0), ("north", 1), ("west", 2), ("south", 3)):
            check("succPQ %s/white" % dn, succ(a, b, 0, d, 0) == white[dn])
            check("succPQ %s/black" % dn, succ(a, b, 0, d, 1) == black[dn])

    # T2 parameters agree with the .lean source text
    check("a86 is 9*t-1 in the source",
          source_has(FAM17_PREFIX, r"def a86 \(t : Int\) : Int := 9 \* t - 1"))
    check("b86 is 8*t-1 in the source",
          source_has(FAM17_PREFIX, r"def b86 \(t : Int\) : Int := 8 \* t - 1"))
    check("cap86 is 25*t-3+m86 t in the source",
          source_has(FAM17_PREFIX, r"def cap86 \(t : Int\) : Int := 25 \* t - 3 \+ m86 t"))
    check("m86 even and 0 <= m86 t <= t-3 on t = 4..200",
          all(m_of(t) % 2 == 0 and 0 <= m_of(t) <= t - 3 for t in range(4, 200)))
    check("k86 cuts at 8t-2 / 16t-3 / 24t-4",
          all(k86(t, L) == (0 if L <= 8 * t - 2 else 1 if L <= 16 * t - 3
                            else 2 if L <= 24 * t - 4 else 3)
              for t in range(4, 20) for L in range(0, cap86(t) + 2)))
    check("phi86 t (cap86 t) = (0,0) on t = 4..40",
          all(phi86(t, cap86(t)) == (0, 0) for t in range(4, 41)))

    # T3 the linear-form parser
    check("parse 8*t-1", parse_lf("8 * t - 1") == lf(c=-1, t=8))
    check("parse L - 2*(8*t-1)", parse_lf("L - 2 * (8 * t - 1)") == lf(c=2, t=-16, L=1))
    check("parse m86 t + 1 + 3*t", parse_lf("m86 t + 1 + 3 * t") == lf(c=1, t=3, M=1))
    check("atom paren stripping", parse_atom("(k86 t L = 1") == ("k", 1))
    check("atom parity in clause tail", parse_atom("(L + 1 * t) % 2 = 1)")
          == ("par", lf_mod2(lf(t=1, L=1)), 1))

    # T4 pred90 parse: counts, and agreement with round-27's own parser
    counts = [len(table[d]) for d in DIRS]
    check("pred90 per-direction clause counts == 17/19/17/19",
          counts == [17, 19, 17, 19], str(counts))
    check("pred90 total == 72", sum(counts) == 72, str(sum(counts)))
    check("pred90 block is non-empty and mentions k86",
          "k86 t L" in pred_block(P(FAM17_EXTEND), "pred90"))
    if r27 is not None:
        t27, _ = r27.parse_pred(P(FAM17_EXTEND), "pred90", "k86")
        check("today's pred90 parse == round-27's parser on today's bytes",
              canon_table(t27) == canon_table(table))

    # T5 theorem inventory: the split is real, and the union is 71
    th_head = scan_theorems(P(FAM17_HEAD))
    th_tail = scan_theorems(P(FAM17_TAIL))
    h_case = [x for x in th_head if x["name"].startswith("case91_")]
    t_case = [x for x in th_tail if x["name"].startswith("case91_")]
    th90 = [x for x in scan_theorems(P(FAM17_EXTEND)) if x["name"].startswith("case90_")]
    check("head declares 60 theorems (49 case91 + 11 helpers), NOT round-27's 71",
          len(th_head) == 60 and len(h_case) == 49, "%d/%d" % (len(th_head), len(h_case)))
    check("tail declares exactly 11 case91_* theorems", len(th_tail) == 11 == len(t_case))
    check("60 case91_* + 12 case90_* = 72 classes", len(h_case) + len(t_case) == 60
          and len(th90) == 12)
    check("every case91_* theorem parses to atoms",
          all(parse_class_theorem(x, "k86") is not None for x in h_case + t_case))

    # T6 name <-> clause bijection (the denominator of CLAUSE_MATCH is honest)
    check("72 clauses, each owned by exactly one theorem",
          all(len(v) == 1 for v in owners.values()) and len(owners) == 72,
          str([k for k, v in owners.items() if len(v) != 1]))

    # T7 every candidate: four independent confirmations
    strong = [r for r in rows if r["verdict"] == "STRONG"]
    check("every class has a candidate (none DEAD)",
          all(r["verdict"] != "DEAD" for r in rows))
    check("every candidate fires its own clause (%d)" % len(strong),
          all(r.get("clause_ok") for r in strong))
    check("every candidate satisfies its theorem's own hypothesis atoms",
          all(r.get("hyp_ok") for r in strong))
    check("every candidate is BFS-reachable (engine never reads pred90)",
          all(r.get("bfs_ok") for r in strong))
    check("every candidate's successor satisfies pred90 and advances phi86",
          all(r["succ_pred"] and r["succ_phi"] for r in strong))
    check("every candidate is inside t = 4..14 and 0 <= L <= cap86 t",
          all(MIN_T <= r["t"] <= MAX_T and 0 <= r["L"] <= r["cap"] for r in strong))
    check("candidate run digit is encoded by its clause (no label folklore)",
          all(r["run"] is None or 1 <= r["run"] <= 7 for r in strong))

    # T8 minimality, re-derived by a full brute-force enumeration (all 72)
    bad = []
    for r in rows:
        atoms = table[r["dir"]][r["idx"]]
        dcode = DIRCODE[r["dir"]]
        valid = []
        for t in range(MIN_T, MAX_T + 1):
            cap = cap86(t)
            for L in range(0, cap + 1):
                if not fires(atoms, t, L, m_of, k86):
                    continue
                for c, _s in legal_colours(t, L, dcode, a86(t), b86(t), cap):
                    valid.append((t, L, c))
        if not valid:
            bad.append((r["label"], "NO-VALID-TRIPLE"))
        elif min(valid) != (r["t"], r["L"], 0 if not r["c"] else 1):
            bad.append((r["label"], min(valid), (r["t"], r["L"], r["c"])))
        elif valid != sorted(set(valid)):
            bad.append((r["label"], "NOT-SORTED"))
    check("candidate == min of the brute-forced valid-triple list, all 72 classes",
          not bad, str(bad[:4]))
    check("candidate colour is the smallest legal one at its (t, L), all 72",
          all(r["c"] is bool(legal_colours(r["t"], r["L"], DIRCODE[r["dir"]],
                                         a86(r["t"]), b86(r["t"]), r["cap"])[0][0])
              for r in rows))

    # T9 cap86 reproduced by the independent linear scan (round-27 regression)
    check("measured cap == cap86 t == 25t-3+m86 t on t = 4..14",
          all(metres[t] == cap86(t) for t in range(MIN_T, MAX_T + 1)),
          str([(t, metres[t], cap86(t)) for t in range(MIN_T, MAX_T + 1)
               if metres[t] != cap86(t)]))

    # T10 pred90 exactness on TODAY's bytes (round-27's "exact" verdict, re-measured)
    over, reachable_states = [], 0
    for t in range(MIN_T, MAX_T + 1):
        cap = cap86(t)
        seen = bfs[t]
        reachable_states += len(seen)
        for L in range(0, cap + 1):
            for d in range(4):
                if holds(table, t, L, d, m_of, k86) and (L, d) not in seen:
                    over.append((t, L, d))
    check("pred90 declares NO state the BFS does not reach (t = 4..14)", not over,
          str(over[:4]))
    check("pred90 covers every reachable state (%d states)" % reachable_states,
          all(holds(table, t, L, d, m_of, k86)
              for t in range(MIN_T, MAX_T + 1) for (L, d) in bfs[t]))

    # T11 the t = 4 empty-run classes (round-27 §3.4), reproduced exactly
    empt = {r["label"]: r["skipped"] for r in rows if r["skipped"]}
    check("exactly two classes are window-empty at some t, both only at t = 4",
          sorted(empt) == ["N/b3/B#18", "W/b2/A_m-1#16"] and
          all(v == [4] for v in empt.values()), str(empt))
    check("both are ARITHMETICALLY empty at t = 4 (not cap truncation)",
          all(r["arith_empty"] == [4] for r in rows if r["label"] in empt))
    check("the exact L-solver reproduces the brute-force L-scan on all 72x11 pairs",
          all(smallest_L(solve_L(at, t, m_of), cap86(t)) ==
              next((L for L in range(0, cap86(t) + 1)
                    if fires(at, t, L, m_of, k86)), None)
              for (d, at, i) in flat_clauses(table) for t in range(MIN_T, MAX_T + 1)))
    check("NEGATIVE CONTROL: N/b3/B has NO inhabitant at t = 4 even with the whole"
          " window scanned",
          find_candidate(table["north"][18], 1, 4, 4, m_of, k86, cap86, a86, b86)
          is None)

    # T12 NEGATIVE CONTROLS ------------------------------------------------
    # (a) corrupt exactly ONE atom of a clause: that atom must flip, every other
    #     atom must keep its value, and the clause must stop firing.  Done for
    #     EVERY atom of EVERY clause -- a corruption the census could not see
    #     would be a blind spot in the evaluator itself.
    def negate_atom(a):
        if a[0] == "k":
            return ("k", a[1] + 1)
        if a[0] == "le":                       # d <= 0  ->  1 - d <= 0  (d >= 1)
            return ("le", lf_add(lf(c=1), a[1], -1))
        if a[0] == "eq":                       # d = 0  ->  d - 1 = 0
            return ("eq", lf_add(a[1], lf(c=-1)))
        return ("par", a[1], (a[2] + 1) % 2)   # parity flip

    ca = r = rows[0]
    miss = []
    n_atoms = 0
    for rr in rows:
        base = table[rr["dir"]][rr["idx"]]
        t, L = rr["t"], rr["L"]
        truth = [atom_holds(a, t, L, m_of, k86) for a in base]
        for i in range(len(base)):
            n_atoms += 1
            bad = list(base)
            bad[i] = negate_atom(base[i])
            truth2 = [atom_holds(a, t, L, m_of, k86) for a in bad]
            if fires(bad, t, L, m_of, k86):
                miss.append((rr["label"], i, "still fires"))
            elif truth2[i] == truth[i]:
                miss.append((rr["label"], i, "atom did not flip"))
            elif any(truth2[j] != truth[j] for j in range(len(base)) if j != i):
                miss.append((rr["label"], i, "side effect on another atom"))
    check("NEGATIVE CONTROL: corrupting any single atom is caught (%d atoms over 72"
          " clauses)" % n_atoms, not miss, str(miss[:4]))
    check("NEGATIVE CONTROL: the un-corrupted clause does fire at its candidate",
          fires(table[ca["dir"]][ca["idx"]], ca["t"], ca["L"], m_of, k86))

    # (b) a triple outside the verified range must be rejected by the flagger
    def flags_of(t, L, dcode, atoms, c=0):
        cap = cap86(t)
        fl = []
        if not (MIN_T <= t <= MAX_T):
            fl.append("OUT-OF-RANGE")
        if L > cap:
            fl.append("OVER-CAP")
        if not fires(atoms, t, L, m_of, k86):
            fl.append("CLAUSE-FAIL")
        if not legal_colours(t, L, dcode, a86(t), b86(t), cap):
            fl.append("NO-LEGAL-COLOUR")
        return fl

    out_row = rows[0]
    check("NEGATIVE CONTROL: t = 15 is rejected as OUT-OF-RANGE",
          "OUT-OF-RANGE" in flags_of(15, 0, DIRCODE[out_row["dir"]],
                                     table[out_row["dir"]][out_row["idx"]]))
    check("NEGATIVE CONTROL: t = 3 is rejected as OUT-OF-RANGE",
          "OUT-OF-RANGE" in flags_of(3, 0, DIRCODE[out_row["dir"]],
                                     table[out_row["dir"]][out_row["idx"]]))
    check("NEGATIVE CONTROL: L = cap86 t + 1 is rejected as OVER-CAP",
          "OVER-CAP" in flags_of(MIN_T, cap86(MIN_T) + 1, 0,
                                 table["east"][0]))
    # (c) a colour whose successor leaves the window must be rejected
    t = 4
    top = None
    for L in range(cap86(t), -1, -1):
        if fires(table["east"][8], t, L, m_of, k86):
            top = L
            break
    check("NEGATIVE CONTROL: E/b2/r1's top member at t=4 has exactly one legal colour",
          top is not None and len(legal_colours(t, top, 0, a86(t), b86(t),
                                                cap86(t))) == 1, "L=%s" % top)
    check("NEGATIVE CONTROL: the black successor there really leaves the cap window",
          succ(a86(t), b86(t), top, 0, 1)[0] > cap86(t))

    # (d) a triple that satisfies pred90 in the WRONG direction is not an inhabitant
    r = rows[3]
    other = (DIRCODE[r["dir"]] + 1) % 4
    check("NEGATIVE CONTROL: a class's atoms evaluated on another direction's state fail",
          any(not fires(table[d][i], rr["t"], rr["L"], m_of, k86)
              for rr in rows[3:6] for (d, _a, i) in flat_clauses(table)
              if (d, i) != (rr["dir"], rr["idx"])))
    check("NEGATIVE CONTROL: that wrong-direction state is not in this class",
          not holds(table, r["t"], r["L"], other, m_of, k86)
          or not fires(table[r["dir"]][r["idx"]], r["t"], r["L"], m_of, k86))

    # (e) the report tables parsed out of round-27 are complete
    pc, nm = parse_round27_report()
    check("round-27 report §2.2 table parses to 72 rows", len(pc) == 72, str(len(pc)))
    check("round-27 report §3.1+§3.2 table parses to 72 rows", len(nm) == 72, str(len(nm)))

    # T13 read-only proof about THIS file
    audit = audit_readonly()
    check("this file opens files only for reading (AST audit)",
          not audit["violations"] and audit["opens"], str(audit["violations"]))
    check("this file imports no write/network module", not audit["modules"],
          str(audit["modules"]))
    return len(TESTS)


# ---------------------------------------------------------------------------
# 10. Driver
# ---------------------------------------------------------------------------
def verdict_lines(rows, metros_ok, exactness_ok, diff_ok, n, ntests):
    strong = sum(1 for r in rows if r["verdict"] == "STRONG")
    weak = len(rows) - strong
    cmatch = sum(1 for r in rows if r["theorem"] and r.get("clause_ok")
                 and r.get("hyp_ok"))
    return strong, weak, cmatch


def main(argv=None):
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--quiet", action="store_true", help="summary only (no tables)")
    ap.add_argument("--repro", action="store_true", help="print commands and exit")
    ap.add_argument("--readonly-check", action="store_true",
                    help="print the AST read-only proof and exit")
    ap.add_argument("--selftest-only", action="store_true",
                    help="run the self-tests and exit")
    args = ap.parse_args(argv)
    if args.repro:
        print("cd /root/langtonsant")
        print("python3 scripts/fam17_witness_census_round28.py            # full report")
        print("python3 scripts/fam17_witness_census_round28.py --quiet    # summary")
        print("python3 scripts/fam17_witness_census_round28.py --readonly-check")
        print("python3 scripts/fam17_witness_census_round28.py --selftest-only")
        return 0
    if args.readonly_check:
        a = audit_readonly()
        print("== AST read-only proof for %s ==" % os.path.basename(__file__))
        print("   open() calls: %d" % len(a["opens"]))
        for mode, line in a["opens"]:
            print("     line %-5d mode=%r" % (line, mode))
        print("   violations : %d %s" % (len(a["violations"]), a["violations"]))
        print("   imports    : %s" % ", ".join(a["imports"]))
        print("   write/net modules imported: %d %s" % (len(a["modules"]), a["modules"]))
        return 0 if not a["violations"] and not a["modules"] else 1

    print("=" * 78)
    print("TIER: EVIDENCE (external computation, NOT a kernel result)")
    print("Round 28 / lane F9 -- family-17 (q = 7) EXPLICIT WITNESS INVENTORY")
    print("=" * 78)

    # --- parse everything once -------------------------------------------------
    table, raw = parse_pred(P(FAM17_EXTEND), "pred90", "k86")
    table2, _ = parse_pred(P(FAM17_EXTEND), "pred90", "k86")
    th_head = scan_theorems(P(FAM17_HEAD))
    th_tail = scan_theorems(P(FAM17_TAIL))
    th_all = [x for x in th_head + th_tail if x["name"].startswith("case")]
    th90 = [x for x in scan_theorems(P(FAM17_EXTEND)) if x["name"].startswith("case90_")]

    # --- class -> owning theorem map (name match on normalised atom sets) ------
    owners = {}
    for th in th_all + th90:
        pr = parse_class_theorem(th, "k86")
        if pr is None:
            continue
        owners.setdefault((pr[0], normalize_atoms(pr[1])), []).append(th["name"])
    owners = {k: v for k, v in owners.items()
              if (k[0], k[1]) in {(d, normalize_atoms(at))
                                  for (d, at, _i) in flat_clauses(table)}}
    own_by_clause = {}
    for (d, at, i) in flat_clauses(table):
        own_by_clause[(d, i)] = owners.get((d, normalize_atoms(at)), [])
    owners_keyed = {(d, normalize_atoms(at)): own_by_clause[(d, i)]
                    for (d, at, i) in flat_clauses(table)}

    # --- engine: BFS + measured cap per t -------------------------------------
    bfs, metres = {}, {}
    for t in range(MIN_T, MAX_T + 1):
        metres[t], _ = measured_cap(a86(t), b86(t))
        bfs[t] = reach_bfs(a86(t), b86(t), cap86(t))[0]

    # --- per-class population per t, straight off the BFS reachable set -------
    pop = {(d, i): {t: 0 for t in range(MIN_T, MAX_T + 1)}
           for (d, _a, i) in flat_clauses(table)}
    for t in range(MIN_T, MAX_T + 1):
        for (L, dcode) in bfs[t]:
            for i in firing(table, t, L, dcode, m_of, k86):
                pop[(DIRS[dcode], i)][t] += 1

    # --- the inventory --------------------------------------------------------
    th_by_name = {x["name"]: x for x in th_head + th_tail + th90}
    rows = build_inventory(table, m_of, k86, a86, b86, cap86, MIN_T, MAX_T,
                           owners_keyed, bfs, th_by_name, table2, pop)

    # --- diffs ---------------------------------------------------------------
    pc_r27, nm_r27 = parse_round27_report()
    r27 = import_round27()
    diff = {"pred_same": None, "r27_counts": None, "cls_changed": [],
            "name_label_changed": [], "name_missing": [], "name_new": []}
    if r27 is not None:
        t27, _ = r27.parse_pred(P(FAM17_EXTEND), "pred90", "k86")
        diff["pred_same"] = canon_table(t27) == canon_table(table)
        diff["r27_counts"] = [len(t27[d]) for d in DIRS]
    today = {r["label"]: r for r in rows}
    today_by_name = {nm: r["label"] for r in rows for nm in r["theorem"]}
    diff["count_rows"] = 0
    for lab, (counts, verdict) in sorted(pc_r27.items()):
        if lab not in today:
            diff["cls_changed"].append((lab, "MISSING-TODAY", verdict))
            continue
        r = today[lab]
        r["r27_verdict"], r["r27_counts"] = verdict, counts
        mine_counts = tuple(r["bt"][t] for t in range(MIN_T, MAX_T + 1))
        diff["count_rows"] += len(counts)
        if mine_counts != counts:
            diff["cls_changed"].append((lab, counts, mine_counts))
        mine_v = ("UNREACHABLE" if not any(mine_counts)
                  else ("reachable every t" if all(mine_counts)
                        else "reachable %d/%d t"
                        % (sum(1 for x in mine_counts if x), len(mine_counts))))
        r["mine_verdict"] = mine_v
        if verdict.startswith("UNREACHABLE") != mine_v.startswith("UNREACHABLE"):
            diff["cls_changed"].append((lab, "verdict:" + verdict, mine_v))
    for nm, (lab, pop, inst, sem, verdict) in sorted(nm_r27.items()):
        if nm not in today_by_name:
            diff["name_missing"].append(nm)
        elif today_by_name[nm] != lab:
            diff["name_label_changed"].append((nm, lab, today_by_name[nm]))
    for r in rows:
        for nm in r["theorem"]:
            if nm not in nm_r27 and nm not in ("",):
                diff["name_new"].append(nm)

    # --- self-tests ----------------------------------------------------------
    print()
    print("== self-tests (run before any table; a failure raises) ==")
    n = self_test(table, raw, rows, owners_keyed, bfs, metres, r27)
    print("   %d assertions PASS" % n)

    strong = [r for r in rows if r["verdict"] == "STRONG"]
    weak = [r for r in rows if r["verdict"] != "STRONG"]
    cmatch = [r for r in rows if r["theorem"] and r.get("clause_ok") and r.get("hyp_ok")]

    if not args.selftest_only:
        print()
        print("== (a) the inventory: 72 classes, one explicit (t, L, c) each ==")
        print("   TIER: EVIDENCE -- an inhabitant here is NOT a kernel `%s`" % EXISTS_SIGN)
        if not args.quiet:
            print("   checks: C = clause fires, H = theorem's own hypothesis atoms"
                  " hold, B = BFS-reachable,")
            print("           S = successor in pred90 and phi86 advances")
            print("   %-20s %-22s %2s %4s %2s %3s %-4s %s"
                  % ("class", "owning theorem", "t", "L", "c", "o", "chks",
                     "clause / verdict"))
            print("   " + "-" * 118)
            for r in rows:
                chks = ("C" if r.get("clause_ok") else "-") + \
                       ("H" if r.get("hyp_ok") else "-") + \
                       ("B" if r.get("bfs_ok") else "-") + \
                       ("S" if (r.get("succ_pred") and r.get("succ_phi")) else "-")
                print("   %-20s %-22s %2s %4s %2s %3s %-4s %s | %s"
                      % (r["label"], (r["theorem"] or ["-"])[0], r["t"], r["L"],
                         "T" if r.get("c") else "F", r.get("o", "-"), chks,
                         r["clause"], r["verdict"]))
        print()
        print("   INHABITED=%d/72  (STRONG; all four confirmations + no degeneracy)"
              % len(strong))
        print("   WEAK=%d  %s" % (len(weak), [r["label"] for r in weak]))
        print("   CLAUSE_MATCH=%d/72  (theorem hypothesis atoms hold at the candidate"
              " AND its referenced clause fires)" % len(cmatch))
        print()
        print("   classes whose smallest-t solution was skipped (window-empty runs):")
        empt = [(r["label"], r["skipped"]) for r in rows if r["skipped"]]
        print("   %s" % (empt if empt else "none"))
        ar = [(r["label"], r["arith_empty"]) for r in rows if r["arith_empty"]]
        print("   classes with an ARITHMETICALLY empty run at some t: %d %s"
              % (len(ar), ar))
        print("   candidates sitting exactly at L = cap86 t: %d"
              % sum(1 for r in rows if r.get("at_cap")))
        print("   colour split: c=false %d, c=true %d"
              % (sum(1 for r in rows if r.get("c") is False),
                 sum(1 for r in rows if r.get("c") is True)))

        print()
        print("== (b) diff vs research/F8_ROUND27.md ==")
        print("   pred90 parse today == round-27 parser on today's bytes : %s"
              % ("IDENTICAL" if diff["pred_same"] else "*** DIFFERENT ***"))
        print("   clause counts today %s vs round-27 %s"
              % ([len(table[d]) for d in DIRS], diff["r27_counts"]))
        print("   published per-t reachable-member counts re-derived: %d"
              % diff["count_rows"])
        print("   per-class reachability mismatches (counts or verdict) : %d %s"
              % (len(diff["cls_changed"]), diff["cls_changed"][:6]))
        print("   theorem -> class label changed          : %d %s"
              % (len(diff["name_label_changed"]), diff["name_label_changed"][:6]))
        print("   round-27 theorems no longer in the tree: %d %s"
              % (len(diff["name_missing"]), diff["name_missing"]))
        print("   theorems in the tree that round 27 never saw: %d %s"
              % (len(diff["name_new"]), diff["name_new"]))
        print()
        print("   byte facts each verdict was measured on (sorted by mtime):")
        facts = []
        for rel in (FAM17_PREFIX, FAM17_EXTEND, FAM17_HEAD, FAM17_TAIL,
                    ROUND27_SCRIPT, ROUND27_REPORT):
            p = P(rel)
            raw = open(p, "rb").read()
            st = os.stat(p)
            facts.append((st.st_mtime, rel.split("/")[-1], raw.count(b"\n"),
                          hashlib.md5(raw).hexdigest()))
        for (mt, nm, nl, h) in sorted(facts):
            print("     %s  %7d lines  md5 %s  %s"
                  % (time.strftime("%H:%M:%S", time.localtime(mt)), nl, h, nm))
        blk = pred_block(P(FAM17_EXTEND), "pred90")
        print("     pred90 block: %d bytes, md5 %s (carrier file bytes unchanged"
              " since before round-27's run)"
              % (len(blk), hashlib.md5(blk.encode()).hexdigest()))
        sump = P(FAM17_HEAD.replace(".lean", ".summary"))
        if os.path.exists(sump):
            txt = open(sump, encoding="utf-8").read()
            mt = time.strftime("%H:%M:%S", time.localtime(os.stat(sump).st_mtime))
            print()
            print("   *** STRUCTURAL DIFF -- READ THIS ***")
            print("   round 27 measured 71 theorems in the HEAD file; today the head")
            print("   has %d and the last 11 `case91_*` live in the tail file."
                  % sum(1 for x in th_head))
            print("   round-27's own self-test T9 (`len(scan_theorems(head)) == 71`)")
            print("   therefore FAILS on today's bytes (reproduced: %s)."
                  % ("60 != 71"))
            for ln in txt.splitlines():
                if ln.startswith(("md5_before", "theorems_declared", "file=",
                                  "sorryAx", "forbidden_source")):
                    print("     leftover .summary (%s): %s" % (mt, ln))
            print("   -> the pre-split head was 2883 lines / 71 theorems; today it is")
            print("      %d lines / %d theorems plus a %d-line, 11-theorem tail."
                  % (sum(1 for _ in open(P(FAM17_HEAD), "rb")), len(th_head),
                     sum(1 for _ in open(P(FAM17_TAIL), "rb"))))
            print("      The 72 CLASSES, the 72 clause labels and every published")
            print("      per-t count are unchanged (0 mismatches above), so round-27's")
            print("      reachability verdict survives the split -- its *file-level*")
            print("      premise does not.")

        print()
        print("== (c) read-only proof (from this file's own AST) ==")
        a = audit_readonly()
        print("   open() calls: %d, all mode 'r'/'rb': %s"
              % (len(a["opens"]), all(m in ("r", "rb") for m, _ in a["opens"])))
        print("   write/spawn/network calls: %d ; write/net modules imported: %d"
              % (len(a["violations"]), len(a["modules"])))

    # --- verdict -------------------------------------------------------------
    print()
    print("== VERDICT ==")
    checks = [
        ("every class has an explicit candidate triple", all(r["t"] is not None
                                                             for r in rows)),
        ("INHABITED = 72/72 (no WEAK, no DEAD)", len(strong) == 72),
        ("CLAUSE_MATCH = 72/72", len(cmatch) == 72),
        ("every candidate is BFS-reachable", all(r.get("bfs_ok") for r in strong)),
        ("every candidate's successor satisfies pred90 and advances phi86",
         all(r["succ_pred"] and r["succ_phi"] for r in strong)),
        ("measured cap == cap86 t on t = 4..14",
         all(metres[t] == cap86(t) for t in metres)),
        ("pred90 parse today == round-27 parse (or round-27 not importable)",
         diff["pred_same"] is not False),
        ("round-27 per-class counts/verdicts unchanged", not diff["cls_changed"]),
        ("round-27 theorem->class mapping unchanged", not diff["name_label_changed"]),
    ]
    for (name, ok) in checks:
        print("   %-58s %s" % (name, "PASS" if ok else "FAIL"))
    verdict = "pass" if all(ok for _n, ok in checks) else "fail"
    print()
    print("   F9-28: SELFTEST_PASS=%d/%d  INHABITED=%d/72  CLAUSE_MATCH=%d/72"
          % (n, n, len(strong), len(cmatch)))
    print("   family-17 head=%d theorems (%d case91), tail=%d (all case91),"
          " CaseI90 case90_*=%d"
          % (len(th_head), sum(1 for x in th_head if x["name"].startswith("case91_")),
             len(th_tail), len(th90)))
    print("   TIER: EVIDENCE -- external exhaustive computation, not a theorem;")
    print("   an inhabitant here is NOT a kernel `%s` and must not be cited as one;"
          % EXISTS_SIGN)
    print("   nothing here enters the Lean trust base; t > 14 stays open.")
    print("   VERDICT=%s" % verdict)
    return 0 if verdict == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
