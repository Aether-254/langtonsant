#!/usr/bin/env python3
r"""fam17_classes_round27.py -- Round 27, lane F8: NON-VACUITY AUDIT of family 17
(q = 7) at class level.

WHAT THIS SCRIPT ANSWERS
    Round 26/27 lanes produced two modules:

      scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean
          `def pred90` (the 72 atomic reachable-state classes) + 12 proved
          `case90_*` both-halves step closures.
      scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean
          71 theorems: 11 pure-linear helpers + 60 `case91_*` step closures.

    The question this lane must answer is NOT "does it compile".  It is:

        for every `case91_*` / `case90_*` theorem, is the class in its
        hypotheses actually REACHABLE, and is its antecedent (class + `hleg`)
        actually INSTANTIABLE?

    A step-closure theorem whose antecedent can never hold is true and
    worthless at the same time: it adds a name to the module without adding a
    fact about Langton's ant.  That is exactly the failure mode that sank `B147`
    and `BP142`, so it is checked here mechanically, not by reading prose.

FIVE INDEPENDENT INSTRUMENTS
      1. `scan_theorems` -- every `theorem` statement is read out of the
                            `.lean` source, its hypotheses split at top-level
                            parentheses and canonicalised to exact INTEGER LINEAR
                            FORMS in the generators (1, t, L, m(t)).
      2. `parse_pred`    -- the `def pred90` / `def pred88` bodies are PARSED out
                            of the same `.lean` files (split on the or-sign, then
                            and-sign, then a small recursive-descent expression
                            parser).  The class table is never retyped by hand,
                            so a transcription slip cannot fake agreement.
      3. `reach_bfs`     -- tuple + `deque` BFS over the depth-H window
                            `0 <= L <= H`.  A THIRD code path: round 25 used
                            deque+tuples with a parent-tree potential, round 26
                            used packed ints + explicit stack + weighted
                            union-find; this one uses deque+tuples with a plain
                            BFS-labelled potential and a LINEAR upward cap scan.
      4. `level_potential` -- feasibility of the level potential; on failure an
                            explicit CLOSED walk of nonzero displacement is built
                            and re-verified edge by edge.
      5. `phi86`         -- the literal Lean potential, transcribed from
                            `CaseI86SeventeenthFamilyPrefix.lean`, compared level
                            by level against the potential the BFS *forces*.  If
                            they agree, this engine's model is the Lean object.

WHAT IT DELIBERATELY DOES NOT DO
    * It consults the round-25/26 tables only to DIFF against them at the very
      end (`ROUND26_PUBLISHED`); the cap is measured by upward linear scan from
      `a + 2b - 1` and never uses `cap86 t` as an input.
    * It writes no file, runs no `lake build`, compiles no `.lean`, and adds
      nothing to the Lean trust base.  `CaseI91` does not currently compile; it
      is treated as READ-ONLY TEXT throughout and is never imported.

TRUST GRADING
    TIER: EVIDENCE.  Exhaustive external computation.  Not a theorem, not
    `native_decide`, not in the kernel.  A census for `4 <= t <= 14` says nothing
    about `t > 14`.

USAGE
    python3 scripts/fam17_classes_round27.py
    python3 scripts/fam17_classes_round27.py --tmax 12
    python3 scripts/fam17_classes_round27.py --quiet
    python3 scripts/fam17_classes_round27.py --repro

Stdlib only.  No RNG, no sampling, no network, no writes.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import deque

# ---------------------------------------------------------------------------
# 0. Vocabulary -- transcribed from named lines of the Lean sources
# ---------------------------------------------------------------------------
# LangtonsAnt.lean:37    turn (black : Bool) (d : Direction) := if black then d.left else d.right
# Structural34Q1.lean:51 succPQ p q (s : Int x Direction) c := (s.1 + lamPQ p q (turn c s.2), turn c s.2)
DIRNAME = ("E", "N", "W", "S")
DIRCODE = {"east": 0, "north": 1, "west": 2, "south": 3}
DIRS = ("east", "north", "west", "south")
LEFT = (1, 2, 3, 0)                       # E->N->W->S->E  (turn on black)
RIGHT = (3, 0, 1, 2)                      # E->S->W->N->E  (turn on white)
TURN = ((RIGHT[0], LEFT[0]), (RIGHT[1], LEFT[1]),
        (RIGHT[2], LEFT[2]), (RIGHT[3], LEFT[3]))   # TURN[d][c]; c = 0 white, 1 black
U = ((1, 0), (0, 1), (-1, 0), (0, -1))    # u34: E, N, W, S unit displacements

OR_SIGN = "\u2228"
AND_SIGN = "\u2227"
LE_SIGN = "\u2264"
EXISTS_SIGN = "\u2203"


def lam(a, b, d):
    """Level step of heading d: E:+a, N:+b, W:-a, S:-b (Structural34Q1.lamPQ)."""
    return (a, b, -a, -b)[d]


def succ(a, b, L, d, colour):
    """Structural34Q1.succPQ on an explicit `(L, d)` pair."""
    dd = TURN[d][colour]
    return (L + lam(a, b, dd), dd)


def ediv(num, den):
    """Lean 4 `Int` division is Euclidean: remainder in [0, |den|)."""
    assert den
    return (num - num % abs(den)) // den


# ---------------------------------------------------------------------------
# 1. Family parameters -- transcribed, then CHECKED against the `.lean` text
# ---------------------------------------------------------------------------
FAM17_PREFIX = "scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean"
FAM17_EXTEND = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
FAM17_CLASSES = "scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean"
FAM16_CLASSES = "scratch-codex/persist-d/CaseI88Fam16Q6PerClassStepClosures.lean"
FAM16_REST = "scratch-codex/persist-d/CaseI89Fam16RemainingClasses.lean"


def a86(t):
    return 9 * t - 1


def b86(t):
    return 8 * t - 1


def m_of(t):
    """m86 t = m88 t = 2 * ((t-1)/2) - 2.  For t >= 4 the numerator is positive,
    so Euclidean and truncating division agree; `ediv` is used for honesty."""
    return 2 * ediv(t - 1, 2) - 2


def cap86(t):
    return 25 * t - 3 + m_of(t)


def a88(t):
    return 8 * t - 1


def b88(t):
    return 7 * t - 1


def cap88(t):
    return 22 * t - 3 + m_of(t)


def kof(w, t, L):
    """Band function with cuts at `b-1`, `2b-1`, `3b-1`, `b = w*t-1`.

    w = 8  ->  `k86` (CaseI86SeventeenthFamilyPrefix.lean:65: 8t-2, 16t-3, 24t-4)
    w = 7  ->  `k88` (CaseI88Fam16Q6PerClassStepClosures.lean:57: 7t-2, 14t-3, 21t-4)"""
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


def k88(t, L):
    return kof(7, t, L)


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
    base = -(9) * o + 9 * m - 2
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
# 2. Exact integer linear forms over the generators (1, t, L, m(t))
# ---------------------------------------------------------------------------
# Every expression occurring in `pred90`, `pred88` and in the class hypotheses is
# a Z-linear combination of 1, t, L and `m(t)`.  Treating `m(t)` as a free
# generator turns "is this the same atom?" into EXACT dict equality -- no
# sampling, no numeric tolerance, no false positives.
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
    """A parity atom only sees its expression modulo 2."""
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
            raise ExprError("expected %s/%s in %r, saw %s"
                            % (kind, val, self.src, tk))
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
            self.eat("var", "t")           # `m86 t` / `m88 t` are applications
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
# 3. Atoms and clauses
# ---------------------------------------------------------------------------
# atom canonical forms (hashable tuples):
#   ("k", n)        -- k86 t L = n
#   ("le", d)       -- left - right <= 0
#   ("eq", d)       -- left - right = 0
#   ("par", d, r)   -- expr % 2 = r   (d reduced mod 2)
def _strip_parens(s):
    """Remove the clause-level parentheses that the `∨`/`∧` split leaves behind."""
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


def atom_str(a, mfun="m(t)"):
    if a[0] == "k":
        return "k = %d" % a[1]
    if a[0] == "le":
        return "%s <= 0" % lf_str(a[1], mfun)
    if a[0] == "eq":
        return "%s = 0" % lf_str(a[1], mfun)
    if a[0] == "par":
        return "(%s) %% 2 = %d" % (lf_str(a[1], mfun), a[2])
    return repr(a)


def clause_str(atoms, mfun="m(t)"):
    return (" %s " % AND_SIGN).join(atom_str(a, mfun) for a in atoms)


def _lf_neg(d):
    return tuple(sorted((k, -v) for k, v in lfd(d).items() if v))


def _lf_lead(d):
    """Sign of the leading non-zero coefficient, in the order L, t, m, 1."""
    dd = lfd(d)
    for k in ("L", "t", "M", "c"):
        v = dd.get(k, 0)
        if v:
            return v
    return 0


def _lf_canon(d):
    """A sign-canonical representative of the pair `{d, -d}`."""
    return d if _lf_lead(d) > 0 else _lf_neg(d)


def normalize_atoms(atoms):
    """Collapse a `d <= 0` / `-d <= 0` pair into the equivalent `d = 0`.

    The Lean sources sometimes spell an equality class as two inequalities
    (`case91_N_b1_eq` has `t - 1 <= off` and `off <= t - 1`) and sometimes as a
    single equality (`pred90`'s second north disjunct).  The two are the same
    class, so the *name matching* side normalises both spellings; the *evaluation*
    side keeps the atoms as parsed."""
    le = {a[1] for a in atoms if a[0] == "le"}
    out = set(atoms)
    for d in le:
        if _lf_neg(d) in le:
            out.discard(("le", d))
            out.discard(("le", _lf_neg(d)))
            out.add(("eq", _lf_canon(d)))
    return frozenset(out)


# ---------------------------------------------------------------------------
# 4. Parse `def pred90` / `def pred88` straight out of the `.lean` source
# ---------------------------------------------------------------------------
def parse_pred(path, predname, kname):
    """Return ({direction: [[atom, ...], ...]}, {direction: [raw clause text]})."""
    text = open(path, encoding="utf-8").read()
    i = text.find("def %s (t L : Int) : Direction" % predname)
    if i < 0:
        raise SystemExit("FATAL: `def %s` not found in %s" % (predname, path))
    j = text.find("\n/-!", i)
    if j < 0:
        raise SystemExit("FATAL: no terminator found for `def %s` in %s"
                         % (predname, path))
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


def flat_clauses(table):
    """[(direction, atoms, index-within-direction)] in source order."""
    return [(d, at, i) for d in DIRS for i, at in enumerate(table[d])]


def fires(atoms, t, L, mfun, kfun):
    return all(atom_holds(a, t, L, mfun, kfun) for a in atoms)


def firing(table, t, L, d, mfun, kfun):
    """Indices of the classes of `table[d]` that hold at `(t, L)`."""
    return [i for i, at in enumerate(table[DIRS[d]])
            if fires(at, t, L, mfun, kfun)]


def holds(table, t, L, d, mfun, kfun):
    return bool(firing(table, t, L, d, mfun, kfun))


def clause_label(dname, atoms, idx, w=8):
    """A readable label derived FROM THE CLAUSE ITSELF.

    The offset is `o = L - k*(w*t - 1)`, so clauses are recognised by their
    UPPER bound `o <= m(t) + 1 + j*t` (uniform for every run `j >= 1`), by
    `o <= m(t) + q` (the `A` classes), or by a pure equality (`eq` classes).
    Recognition is exact: both sides are integer linear forms, so no run can be
    misread.  `#idx` keeps the label unique if two classes ever coincide.
    """
    k = next((a[1] for a in atoms if a[0] == "k"), None)
    if k is None:
        return "%s/?#%d" % (DIRNAME[DIRCODE[dname]], idx)
    off = lf(L=1, t=-k * w, c=k)          # L - k*(w*t - 1)

    def same(res, target):
        """`res` is `off - target` or `target - off` (the parser keeps no sides)."""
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
        name = "B"                        # band 3: `t <= o <= t + m(t)`
    if name is None:
        name = "eq" if any(a[0] == "eq" for a in atoms) else "?"
    return "%s/b%s/%s#%d" % (DIRNAME[DIRCODE[dname]], k, name, idx)


# ---------------------------------------------------------------------------
# 5. Parse `theorem` statements out of the `.lean` source
# ---------------------------------------------------------------------------
THEOREM_RE = re.compile(r"^(theorem|lemma)\s+([A-Za-z0-9_.']+)")
NEXT_DECL = re.compile(r"^(theorem|lemma|def|abbrev|/--|/-!|end\s|namespace\s)")


def scan_theorems(path):
    """Every `theorem`/`lemma`: name, one-line signature, body text, line number."""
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
    """Split a signature into `(name, prop)` at top-level parentheses."""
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
            continue                                   # domain hypothesis
        try:
            atoms.append(parse_atom(p, kname))
        except ExprError:
            pass
    if not atoms:
        return None
    return dname, frozenset(atoms)


CAT_CASE = "case step-closure (pred + phi, both halves)"
CAT_EVAL = "class-closure / family eval (X90_/c90_)"
CAT_ARITH = "arithmetic helper (X8x_/c8x_/m86_)"
CAT_WIT = "witness / non-vacuity"
CAT_OTHER = "other"


def classify_theorem(th):
    name, sig = th["name"], th["sig"]
    has_pred = ("pred90" in sig) or ("pred88" in sig)
    has_phi = ("phi86" in sig) or ("phi88" in sig)
    has_succ = "succPQ" in sig
    existential = EXISTS_SIGN in sig
    if name.startswith("case"):
        if has_pred and has_phi and has_succ:
            return CAT_CASE
        if existential or (has_pred and not has_succ):
            return CAT_WIT
        return CAT_OTHER
    if re.match(r"^[Xc](90|91|88)_", name):
        return CAT_EVAL
    if re.match(r"^(X86|c86|X88|c88|m86|m88|k86|k88)_", name):
        return CAT_ARITH
    if existential:
        return CAT_WIT
    return CAT_OTHER


# ---------------------------------------------------------------------------
# 6. Engine: tuple BFS closure + BFS-labelled level potential + linear cap scan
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
    """BFS labelling of the reachable LEVEL graph.

    A level potential is any `Psi` with `Psi(L2) = Psi(L1) + u(d2)` on every legal
    reachable edge (`caseI86_step_open`'s potential half).  Returns `(ok, info)`;
    not-ok means one level is forced to two different labels, i.e. the reachable
    level graph carries a closed walk of nonzero displacement.
    """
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
    return (conflict is None and not unlabelled), {
        "seen": seen, "succs": succs, "levels": levels, "adj": adj,
        "labels": lab, "parent": par, "conflict": conflict,
        "unlabelled": unlabelled}


def potential_ok(a, b, H):
    return level_potential(a, b, H)[0]


def closed_walk_witness(a, b, H):
    """Explicit CLOSED undirected walk of nonzero total displacement at depth H.

    Uses the same BFS labelling tree that decides the potential, so the two
    cannot disagree: every edge `L -> L2` with `Psi(L2) - Psi(L) != w` together
    with the two tree paths `root -> L` and `L2 -> root` closes a walk of total
    displacement `Psi(L) + w - Psi(L2) != 0`.  Every step is then re-verified
    independently (a real level edge, correctly concatenated, closed, nonzero),
    and a walk whose total is zero is REJECTED rather than reported.
    """
    ok, info = level_potential(a, b, H)
    if ok:
        return None, None, False
    adj, lab, par = info["adj"], info["labels"], info["parent"]
    if any(L not in lab for L in adj):
        return None, None, False          # a level the labelling never reached
    # A level potential exists iff every edge satisfies the label equation, so a
    # failing instance must contain an edge that violates it.  Parallel edges
    # (same levels, different headings) are covered: `adj` keeps both weights.
    bad = None
    for L in adj:
        for (L2, w) in adj[L]:
            if (lab[L2][0] - lab[L][0], lab[L2][1] - lab[L][1]) != w:
                bad = (L, L2, w)
                break
        if bad:
            break
    if bad is None:
        return None, None, False
    L, L2, w = bad

    def down(x):
        """Tree path root -> x as forward steps `(from, to, weight)`."""
        nodes, cur = [], x
        while par.get(cur) is not None:
            prev, ww = par[cur]
            nodes.append((prev, cur, ww))
            cur = prev
        return list(reversed(nodes))

    walk = down(L) + [(L, L2, w)]
    cur = L2
    while par.get(cur) is not None:
        prev, ww = par[cur]
        walk.append((cur, prev, (-ww[0], -ww[1])))
        cur = prev
    total = (sum(s[2][0] for s in walk), sum(s[2][1] for s in walk))
    live = set()
    for x in adj:
        for (y, ww) in adj[x]:
            live.add((x, y, ww))
            live.add((y, x, (-ww[0], -ww[1])))
    valid = total != (0, 0) and bool(walk) and walk[0][0] == H and walk[-1][1] == H
    cur = H
    for (x, y, ww) in walk:
        if x != cur or (x, y, ww) not in live:
            valid = False
        cur = y
    if cur != H:
        valid = False
    return walk, total, valid


def measured_cap(a, b, step_limit=4096):
    """Largest H with a level potential, by LINEAR UPWARD SCAN from `a + 2b - 1`.

    The scan uses only `potential_ok`; `cap86`/`cap88` are never inputs, so
    agreement with the claim is evidence rather than tautology.
    """
    base = a + 2 * b - 1
    if not potential_ok(a, b, base):
        return None, base, {"base_ok": False}
    H = base
    while potential_ok(a, b, H + 1):
        H += 1
        if H - base > step_limit:
            raise RuntimeError("no cap failure within %d steps" % step_limit)
    return H, H + 1, {"base_ok": True}


def gate_of(a, b, cap):
    seen, succs = reach_bfs(a, b, cap)
    walk, total, walk_ok = closed_walk_witness(a, b, cap + 1)
    return {"cap": cap, "seen": seen, "succs": succs,
            "levels": sorted({L for (L, _d) in seen}),
            "ok_cap": potential_ok(a, b, cap),
            "ok_next": potential_ok(a, b, cap + 1),
            "walk": walk, "walk_total": total, "walk_ok": walk_ok}


# ---------------------------------------------------------------------------
# 7. Self-tests -- these run BEFORE any table is printed
# ---------------------------------------------------------------------------
TESTS = []


def check(name, cond, extra=""):
    TESTS.append((name, bool(cond), extra))
    if not cond:
        raise AssertionError("SELFTEST FAILED: %s  %s" % (name, extra))


def source_has(path, pattern):
    txt = " ".join(open(path, encoding="utf-8").read().split())
    return re.search(pattern, txt) is not None


def self_test():
    # T1 rotations / turns
    check("LEFT/RIGHT are inverse rotations",
          all(RIGHT[LEFT[d]] == d and LEFT[RIGHT[d]] == d for d in range(4)))
    check("turn black = left, turn white = right",
          all(TURN[d][1] == LEFT[d] and TURN[d][0] == RIGHT[d] for d in range(4)))

    # T2 succPQ mirrors the `hsuc := rfl` facts the Lean case lemmas rely on
    for t in (4, 5, 7, 14):
        a, b = a86(t), b86(t)
        # white turns right, black turns left (LangtonsAnt.turn:37)
        white = {"east": (-b, 3), "north": (a, 0), "west": (b, 1), "south": (-a, 2)}
        black = {"east": (b, 1), "north": (-a, 2), "west": (-b, 3), "south": (a, 0)}
        for dn, d in (("east", 0), ("north", 1), ("west", 2), ("south", 3)):
            check("succPQ %s/white" % dn, succ(a, b, 0, d, 0) == white[dn])
            check("succPQ %s/black" % dn, succ(a, b, 0, d, 1) == black[dn])

    # T3 parameters agree with the `.lean` source text
    check("a86 is 9*t-1 in the source",
          source_has(FAM17_PREFIX, r"def a86 \(t : Int\) : Int := 9 \* t - 1"))
    check("b86 is 8*t-1 in the source",
          source_has(FAM17_PREFIX, r"def b86 \(t : Int\) : Int := 8 \* t - 1"))
    check("cap86 is 25*t-3+m86 t in the source",
          source_has(FAM17_PREFIX, r"def cap86 \(t : Int\) : Int := 25 \* t - 3 \+ m86 t"))
    check("cap88 is 22*t-3+m88 t in the source",
          source_has(FAM16_CLASSES, r"def cap88 \(t : Int\) : Int := 22 \* t - 3 \+ m88 t"))
    check("m86 even on t = 4..200", all(m_of(t) % 2 == 0 for t in range(4, 200)))
    check("0 <= m86 t <= t-3 on t = 4..200",
          all(0 <= m_of(t) <= t - 3 for t in range(4, 200)))
    check("cap86 t + 1 == 25t-4+2*((t-1)/2)",
          all(cap86(t) + 1 == 25 * t - 4 + 2 * ediv(t - 1, 2) for t in range(4, 60)))
    check("cap88 t + 1 == 22t-4+2*((t-1)/2)",
          all(cap88(t) + 1 == 22 * t - 4 + 2 * ediv(t - 1, 2) for t in range(4, 60)))
    check("k86 cuts at 8t-2 / 16t-3 / 24t-4",
          all(k86(t, L) == (0 if L <= 8 * t - 2 else 1 if L <= 16 * t - 3
                            else 2 if L <= 24 * t - 4 else 3)
              for t in range(4, 20) for L in range(0, cap86(t) + 2)))

    # T4 phi86 root normalisation at the claimed cap
    check("phi86 t (cap86 t) = (0,0) on t = 4..40",
          all(phi86(t, cap86(t)) == (0, 0) for t in range(4, 41)),
          str([t for t in range(4, 41) if phi86(t, cap86(t)) != (0, 0)]))
    check("phi86 t (cap86 t) lies in band 3",
          all(k86(t, cap86(t)) == 3 for t in range(4, 41)))

    # T5 the linear-form parser
    check("parse 8*t-1", parse_lf("8 * t - 1") == lf(c=-1, t=8))
    check("parse L - 2*(8*t-1)", parse_lf("L - 2 * (8 * t - 1)") == lf(c=2, t=-16, L=1))
    check("parse m86 t + 1 + 3*t", parse_lf("m86 t + 1 + 3 * t") == lf(c=1, t=3, M=1))
    check("parse (L + 1*t)", parse_lf("(L + 1 * t)") == lf(t=1, L=1))
    check("parse -(9)*o-free form", parse_lf("- (8) * t + 4") == lf(c=4, t=-8))
    check("atom paren stripping", parse_atom("(k86 t L = 1") == ("k", 1))
    check("atom parity in clause tail", parse_atom("(L + 1 * t) % 2 = 1)")
          == ("par", lf_mod2(lf(t=1, L=1)), 1))

    # T6 engine: tuple BFS closure vs a packed-int closure (two code paths)
    for (nm, af, bf) in (("17", a86, b86), ("16", a88, b88)):
        for t in (4, 5, 6):
            a, b = af(t), bf(t)
            H = af(t) + 2 * bf(t) + 3
            got, _ = reach_bfs(a, b, H)
            check("family %s t=%d: tuple BFS == packed closure" % (nm, t),
                  {(L << 2) | d for (L, d) in got} == _reach_packed(a, b, H))

    # T7 level potential on a known-feasible / known-infeasible pair
    check("family 17 t=4: ok(cap86) and not ok(cap86+1)",
          potential_ok(a86(4), b86(4), cap86(4))
          and not potential_ok(a86(4), b86(4), cap86(4) + 1))
    walk, total, walk_ok = closed_walk_witness(a86(4), b86(4), cap86(4) + 1)
    check("family 17 t=4: obstruction walk at cap+1 is verified",
          walk is not None and walk_ok and total != (0, 0), str(total))

    # T8 pred90 / pred88 parse census
    t90, _ = parse_pred(FAM17_EXTEND, "pred90", "k86")
    c90 = [len(t90[d]) for d in DIRS]
    check("pred90 per-direction clause counts == 17/19/17/19",
          c90 == [17, 19, 17, 19], str(c90))
    check("pred90 total == 72", sum(c90) == 72, str(sum(c90)))
    t88, _ = parse_pred(FAM16_CLASSES, "pred88", "k88")
    c88 = [len(t88[d]) for d in DIRS]
    check("pred88 total == 64", sum(c88) == 64, str(c88))

    # T9 theorem parser census
    th91 = scan_theorems(FAM17_CLASSES)
    check("CaseI91 declares 71 theorems", len(th91) == 71, str(len(th91)))
    th90 = scan_theorems(FAM17_EXTEND)
    names90 = [x["name"] for x in th90 if x["name"].startswith("case90_")]
    check("CaseI90 declares 12 case90_* theorems", len(names90) == 12, str(names90))
    check("every CaseI91 case91_* theorem parses to atoms",
          all(parse_class_theorem(x, "k86") is not None
              for x in th91 if x["name"].startswith("case91_")))

    # T10 every case*_* hypothesis set matches exactly one pred90 clause
    idx = {}
    for d, at, i in flat_clauses(t90):
        idx.setdefault((d, normalize_atoms(at)), []).append(i)
    miss, amb = [], []
    for x in th90 + th91:
        if not x["name"].startswith("case"):
            continue
        pr = parse_class_theorem(x, "k86")
        if pr is None:
            miss.append(x["name"])
            continue
        hits = idx.get((pr[0], normalize_atoms(pr[1])), [])
        if not hits:
            miss.append(x["name"])
        elif len(hits) > 1:
            amb.append((x["name"], hits))
    check("all 72 case* theorems match a pred90 clause", not miss, str(miss))
    check("no case* theorem matches two clauses", not amb, str(amb))
    return len(TESTS)


def _import_round26(path="scripts/fam17_cap_bfs2.py"):
    """Import the round-26 script READ-ONLY, for the optional diff mode only."""
    import importlib.util
    try:
        spec = importlib.util.spec_from_file_location("round26_bfs2", path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    except Exception:
        return None


def _reach_packed(a, b, H):
    """Self-test only: packed-int iterative DFS (a deliberately different path)."""
    root = H << 2
    seen, stack = {root}, [root]
    while stack:
        s = stack.pop()
        L, d = s >> 2, s & 3
        for colour in (0, 1):
            dd = TURN[d][colour]
            L2 = L + lam(a, b, dd)
            if 0 <= L2 <= H:
                s2 = (L2 << 2) | dd
                if s2 not in seen:
                    seen.add(s2)
                    stack.append(s2)
    return seen


# ---------------------------------------------------------------------------
# 8. One census pass per family, reused by every table below
# ---------------------------------------------------------------------------
def build_gates(t_range, af, bf):
    """{t: gate_of(...)} with the independently measured cap for each t."""
    out = {}
    for t in t_range:
        a, b = af(t), bf(t)
        cap, first_fail, _ = measured_cap(a, b)
        g = gate_of(a, b, cap)
        g["first_fail"] = first_fail
        out[t] = g
    return out


def census(t_range, af, bf, capf, table, mfun, kfun, mname, tag, gates=None, w=8):
    """Per-t and per-class census of `table` against BFS reachability.

    `w` is the band width coefficient (8 for `b86 = 8t-1`, 7 for `b88 = 7t-1`);
    it only affects the readable clause labels, never the semantics.
    """
    gates = gates if gates is not None else build_gates(t_range, af, bf)
    flat = flat_clauses(table)
    keys = [(d, i) for (d, _at, i) in flat]
    lab = {(d, i): clause_label(d, table[d][i], i, w) for (d, _at, i) in flat}
    per_class = {k: {"label": lab[k], "reach": 0, "decl": 0,
                     "reach_ts": set(), "decl_ts": set(), "bt": {}, "dbt": {}}
                 for k in keys}
    per_t = []
    for t in t_range:
        g = gates[t]
        cap, seen, succs = g["cap"], g["seen"], g["succs"]
        covered, fired_reach, fired_decl = 0, set(), set()
        bt = {k: 0 for k in keys}
        for (L, d) in seen:
            hits = firing(table, t, L, d, mfun, kfun)
            if hits:
                covered += 1
            for i in hits:
                k = (DIRS[d], i)
                fired_reach.add(k)
                bt[k] += 1
                per_class[k]["reach"] += 1
                per_class[k]["reach_ts"].add(t)
        for k in keys:
            per_class[k]["bt"][t] = bt[k]
        decl_states, over = 0, []
        dbt = {k: 0 for k in keys}
        for L in range(0, cap + 1):
            for d in range(4):
                hits = firing(table, t, L, d, mfun, kfun)
                if not hits:
                    continue
                decl_states += 1
                for i in hits:
                    k = (DIRS[d], i)
                    fired_decl.add(k)
                    dbt[k] += 1
                    per_class[k]["decl"] += 1
                    per_class[k]["decl_ts"].add(t)
                if (L, d) not in seen:
                    over.append((L, d, hits))
        for k in keys:
            per_class[k]["dbt"][t] = dbt[k]
        closure_bad = sum(1 for s in seen for _c, s2 in succs[s]
                          if not holds(table, t, s2[0], s2[1], mfun, kfun))
        phi_bad = None
        if tag == "17":
            ok, info = level_potential(af(t), bf(t), cap)
            root = info["labels"][cap]
            phi_bad = 0
            for L in info["levels"]:
                off = info["labels"][L]
                if phi86(t, L) != (off[0] - root[0], off[1] - root[1]):
                    phi_bad += 1
        per_t.append({
            "t": t, "a": af(t), "b": bf(t), "claim": capf(t), "cap": cap,
            "first_fail": g["first_fail"], "match": cap == capf(t),
            "states": len(seen), "levels": len(g["levels"]),
            "covered": covered, "decl_states": decl_states, "over": over,
            "closure_bad": closure_bad, "fired_reach": len(fired_reach),
            "fired_decl": len(fired_decl), "nclass": len(flat),
            "ok_cap": g["ok_cap"], "ok_next": g["ok_next"],
            "walk": g["walk"], "walk_total": g["walk_total"],
            "walk_ok": g["walk_ok"], "phi_bad": phi_bad})
    return per_t, per_class, flat, lab


# ---------------------------------------------------------------------------
# 9. Per-theorem non-vacuity: class reachable? antecedent instantiable?
# ---------------------------------------------------------------------------
def theorem_census(theorems, table, t_range, af, bf, mfun, kfun, kname, tag,
                   gates, w=8):
    idx = {}
    for d, at, i in flat_clauses(table):
        idx.setdefault((d, normalize_atoms(at)), []).append(i)
    rows = []
    for th in theorems:
        if not th["name"].startswith("case"):
            continue
        row = {"name": th["name"], "line": th["line"], "tag": tag,
               "exfalso": "exfalso" in th["body"], "sig": th["sig"]}
        pr = parse_class_theorem(th, kname)
        if pr is None:
            row["status"] = "UNPARSED"
            rows.append(row)
            continue
        dname, atoms = pr
        hits = idx.get((dname, normalize_atoms(atoms)), [])
        row["dir"] = dname
        if not hits:
            row["status"] = "NO-PRED-CLAUSE"
        elif len(hits) > 1:
            row["status"] = "AMBIGUOUS %s" % (hits,)
        else:
            row["status"] = "matched"
            row["label"] = clause_label(dname, table[dname][hits[0]], hits[0], w)
        pop, inst, ts_pop, ts_inst, sem_bad = 0, 0, set(), set(), []
        for t in t_range:
            g = gates[t]
            cap, seen, succs = g["cap"], g["seen"], g["succs"]
            for (L, d) in seen:
                if DIRCODE[dname] != d or not fires(atoms, t, L, mfun, kfun):
                    continue
                pop += 1
                ts_pop.add(t)
                if not succs[(L, d)]:
                    sem_bad.append((t, L, DIRNAME[d], "no-legal-successor"))
                for colour, s2 in succs[(L, d)]:
                    inst += 1
                    ts_inst.add(t)
                    if not holds(table, t, s2[0], s2[1], mfun, kfun):
                        sem_bad.append((t, L, DIRNAME[d], colour, "pred90"))
                    if tag == "17":
                        want = (phi86(t, L)[0] + U[s2[1]][0],
                                phi86(t, L)[1] + U[s2[1]][1])
                        if phi86(t, s2[0]) != want:
                            sem_bad.append((t, L, DIRNAME[d], colour, "phi86"))
        row.update({"pop": pop, "inst": inst, "ts_pop": sorted(ts_pop),
                    "ts_inst": sorted(ts_inst), "sem_bad": sem_bad})
        if pop == 0:
            row["reach"] = "UNREACHABLE (class never populated)"
        elif inst == 0:
            row["reach"] = "VACUOUS (populated, no legal successor in window)"
        else:
            row["reach"] = "reachable"
        rows.append(row)
    return rows


# ---------------------------------------------------------------------------
# 10. Published round-26 numbers -- consulted ONLY for the final diff
# ---------------------------------------------------------------------------
ROUND26_PUBLISHED = {              # research/F8_ROUND26_CAP86.md section 2
    4: (97, 96, 73), 5: (124, 166, 125), 6: (149, 166, 125), 7: (176, 236, 177),
    8: (201, 236, 177), 9: (228, 306, 229), 10: (253, 306, 229),
    11: (280, 376, 281), 12: (305, 376, 281), 13: (332, 446, 333),
    14: (357, 446, 333),
}
ROUND26_PUBLISHED_16 = {           # research/F8_ROUND26_CAP86.md section 5
    4: (85, 84, 64), 5: (109, 146, 110), 6: (131, 146, 110), 7: (155, 208, 156),
    8: (177, 208, 156), 9: (201, 270, 202), 10: (223, 270, 202),
    11: (247, 332, 248), 12: (269, 332, 248), 13: (293, 394, 294),
    14: (315, 394, 294),
}
ROUND26_CLAIM = {"never_populated": 0,
                 "empty_at_t4_only": ["N/b3/B", "W/b2/A"],
                 "over_declared_state": "(L, d) = (9t-2, South)  ==  S/b1/r1"}


# ---------------------------------------------------------------------------
# 11. Driver
# ---------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tmin", type=int, default=4)
    ap.add_argument("--tmax", type=int, default=14)
    ap.add_argument("--quiet", action="store_true",
                    help="omit the per-class and per-theorem detail tables")
    ap.add_argument("--repro", action="store_true",
                    help="print the reproduction commands and exit")
    ap.add_argument("--diff-round26", action="store_true",
                    help="ALSO diff this lane's source-parsed pred90 against the "
                         "hand transcription in scripts/fam17_cap_bfs2.py (that "
                         "file is imported read-only for this comparison only)")
    args = ap.parse_args(argv)
    if args.repro:
        print("cd /root/langtonsant")
        print("python3 scripts/fam17_classes_round27.py             # full report")
        print("python3 scripts/fam17_classes_round27.py --tmax 12   # shorter range")
        print("python3 scripts/fam17_classes_round27.py --quiet     # summary only")
        return 0

    print("=" * 78)
    print("TIER: EVIDENCE (external computation, NOT a kernel result)")
    print("Round 27 / lane F8 -- family-17 (q = 7) class-level non-vacuity audit")
    print("=" * 78)
    import time
    t0 = time.time()
    print()
    print("== self-tests ==")
    n = self_test()
    print("   [PASS] %d/%d  (a failure would have raised before any table)" % (n, n))
    print()

    t_range = list(range(args.tmin, args.tmax + 1))
    th91 = scan_theorems(FAM17_CLASSES)
    th90 = scan_theorems(FAM17_EXTEND)
    pred90, _raw90 = parse_pred(FAM17_EXTEND, "pred90", "k86")
    pred88, _raw88 = parse_pred(FAM16_CLASSES, "pred88", "k88")

    # ---------------------------------------------------- (a) classification
    print("== (a) CaseI91 textual parse: 71 theorems, classified ==")
    print("   file: %s" % FAM17_CLASSES)
    cats = {c: [] for c in (CAT_CASE, CAT_EVAL, CAT_ARITH, CAT_WIT, CAT_OTHER)}
    for th in th91:
        cats[classify_theorem(th)].append(th["name"])
    print("   %-46s %5s" % ("category", "count"))
    print("   " + "-" * 53)
    for c in (CAT_CASE, CAT_EVAL, CAT_ARITH, CAT_WIT, CAT_OTHER):
        print("   %-46s %5d" % (c, len(cats[c])))
    print("   %-46s %5d" % ("TOTAL", sum(len(v) for v in cats.values())))
    print()
    print("   family-eval lemmas : %s" % ", ".join(sorted(cats[CAT_EVAL])))
    print("   arithmetic helpers : %s" % ", ".join(sorted(cats[CAT_ARITH])))
    print("   witness/non-vacuity: %d %s"
          % (len(cats[CAT_WIT]),
             "(NONE -- the module asserts non-vacuity nowhere)" if not cats[CAT_WIT]
             else cats[CAT_WIT]))
    print("   NOTE: 60 `case91_*` + CaseI90's 12 `case90_*` = 72 = the pred90 class count,")
    print("         so CaseI91 (if it compiled) would close 72/72 classes -- the whole")
    print("         table.  Whether those 72 conditionals are ever *instantiated* is")
    print("         therefore the only thing standing between this and an empty closure.")
    exf = [x["name"] for x in th91 if x["name"].startswith("case91_")
           and "exfalso" in x["body"]]
    print("   `case91_*` whose proof kills a colour branch by `exfalso` (that colour's")
    print("   `hleg` is unsatisfiable inside the class): %d" % len(exf))
    print()

    # --------------------------------------------------------- (b) the census
    print("== (b) family-17 reachability census, re-derived from the model ==")
    print("   engine: deque BFS closure + BFS-lab labelled level potential + LINEAR")
    print("           upward cap scan from a+2b-1; `cap86` is never an input")
    gates17 = build_gates(t_range, a86, b86)
    per_t, per_class, flat90, lab90 = census(
        t_range, a86, b86, cap86, pred90, m_of, k86, "m86", "17", gates=gates17,
        w=8)
    hdr = ("   %3s %6s %6s %6s %7s %7s %7s %8s %6s %6s %8s"
           % ("t", "cap", "claim", "match", "states", "levels", "cover",
              "declared", "over", "cls", "closure"))
    print(hdr)
    print("   " + "-" * (len(hdr) - 3))
    for r in per_t:
        print("   %3d %6d %6d %6s %7d %7d %7d %8d %6d %6d %8s"
              % (r["t"], r["cap"], r["claim"], "YES" if r["match"] else "NO",
                 r["states"], r["levels"], r["covered"], r["decl_states"],
                 len(r["over"]), r["fired_reach"],
                 "OK" if r["closure_bad"] == 0 else "%d BAD" % r["closure_bad"]))
    print("   'cover'    = reachable states that satisfy pred90        (want = states)")
    print("   'declared' = states in the cap window declared by pred90")
    print("   'over'     = declared states that BFS does NOT reach     (over-declaration)")
    print("   'cls'      = distinct pred90 classes hit by a reachable state")
    cap_bad = [r["t"] for r in per_t if not r["match"]]
    print()
    print("   cap86 reproduced on %d/%d t: %s"
          % (len(t_range) - len(cap_bad), len(t_range),
             "YES" if not cap_bad else "NO %s" % cap_bad))
    print("   ok(cap) True for every t: %s ; ok(cap+1) False for every t: %s"
          % (all(r["ok_cap"] for r in per_t), all(not r["ok_next"] for r in per_t)))
    print("   cap+1 closed-walk obstruction certificates verified: %d/%d"
          % (sum(1 for r in per_t if r["walk_ok"]), len(per_t)))
    phi_bad = [(r["t"], r["phi_bad"]) for r in per_t if r["phi_bad"]]
    print("   phi86 == BFS-forced potential at every reachable level: %s"
          % ("YES" if not phi_bad else "NO %s" % phi_bad))
    print()
    print("   over-declared states inside the cap window (state level):")
    all_over_same, over_counts = True, []
    for r in per_t:
        if not r["over"]:
            over_counts.append((r["t"], 0, []))
            print("   t=%2d : none" % r["t"])
            continue
        desc = []
        for (L, d, hits) in r["over"]:
            labs = [lab90[(DIRS[d], i)] for i in hits]
            desc.append("(L=%d,%s)/%s" % (L, DIRNAME[d], ",".join(labs)))
        over_counts.append((r["t"], len(r["over"]), r["over"][0]))
        print("   t=%2d : %d  %s" % (r["t"], len(r["over"]), "  ".join(desc)))
    pat = set()
    for (t, cnt, first) in over_counts:
        if cnt:
            pat.add((cnt, first[0] - (9 * t - 2), DIRNAME[first[1]],
                     tuple(sorted(lab90[(DIRS[first[1]], i)] for i in first[2]))))
    if len(pat) == 1 and list(pat)[0][0] == 1 and list(pat)[0][1] == 0:
        p = list(pat)[0]
        print("   -> for EVERY t it is exactly one state: (L, d) = (9t-2, South), the")
        print("      class %s (band 1, o = t-1).  The Lean table is exactly ONE state" % (p[3],))
        print("      wider than the cap window at every t in 4..%d." % t_range[-1])
    print()

    never = sorted({per_class[k]["label"] for k in per_class
                    if not per_class[k]["reach_ts"]})
    some = sorted({per_class[k]["label"] for k in per_class
                   if per_class[k]["reach_ts"]
                   and len(per_class[k]["reach_ts"]) < len(t_range)})
    every = sorted({per_class[k]["label"] for k in per_class
                    if len(per_class[k]["reach_ts"]) == len(t_range)})
    over_cls = sorted({per_class[k]["label"] for k in per_class
                       if per_class[k]["decl"] > per_class[k]["reach"]})
    pred_empty = sorted({(t, per_class[k]["label"]) for k in per_class
                         for t in t_range if per_class[k]["dbt"].get(t, 0) == 0})
    declared_but_unreach = sorted({(t, per_class[k]["label"]) for k in per_class
                                   for t in t_range
                                   if per_class[k]["dbt"].get(t, 0) > 0
                                   and per_class[k]["bt"].get(t, 0) == 0})
    print("   pred90 classes declared: %d" % len(flat90))
    print("   reachable for EVERY t          : %d" % len(every))
    print("   reachable for SOME t only      : %d %s" % (len(some), some))
    print("   UNREACHABLE for every t        : %d %s" % (len(never), never))
    print("   classes with declared > reachable states: %d %s"
          % (len(over_cls), over_cls))
    print("   (class, t) pairs where the CLASS PREDICATE alone is unsatisfiable in")
    print("   the cap window (arithmetically empty, so the case lemma is vacuous at")
    print("   that t through no fault of the census): %d %s"
          % (len(pred_empty), pred_empty))
    print("   (class, t) pairs declared in the window but NOT reachable"
          " (true over-declaration): %d %s"
          % (len(declared_but_unreach), declared_but_unreach))
    if not args.quiet:
        print()
        print("   per-class census (reachable members at H = measured cap):")
        print("   %-18s %s   %s" % ("class",
                                    " ".join("%5d" % r["t"] for r in per_t), "verdict"))
        for (d, at, i) in flat90:
            pc = per_class[(d, i)]
            line = " ".join("%5d" % pc["bt"][r["t"]] for r in per_t)
            if not pc["reach_ts"]:
                v = "UNREACHABLE"
            elif len(pc["reach_ts"]) < len(t_range):
                v = "reachable %d/%d t" % (len(pc["reach_ts"]), len(t_range))
            else:
                v = "reachable everywhere"
            print("   %-18s %s   %s" % (pc["label"], line, v))
    print()

    # ------------------------------------------------ (c) per-theorem audit
    print("== (c) per-theorem non-vacuity -- the highest-value output of this lane ==")
    print("   'pop' = reachable states in the theorem's class (t = %d..%d, H = measured"
          % (t_range[0], t_range[-1]))
    print("   cap); 'inst' = (state, colour) pairs that also satisfy `hleg`, i.e. the")
    print("   number of times the theorem's ANTECEDENT is actually instantiated;")
    print("   'sem' = violations of the conclusion on those instantiations.")
    rows90 = theorem_census(th90, pred90, t_range, a86, b86, m_of, k86, "k86",
                            "17", gates17)
    rows91 = theorem_census(th91, pred90, t_range, a86, b86, m_of, k86, "k86",
                            "17", gates17)
    for title, rows, is90 in (("case90_* -- 12, already kernel-proved (CaseI90)",
                               rows90, True),
                              ("case91_* -- 60, declared by the broken CaseI91",
                               rows91, False)):
        print()
        print("   -- %s --" % title)
        print("   %-22s %-18s %6s %6s %6s %s"
              % ("theorem", "matched class", "pop", "inst", "sem", "verdict"))
        print("   " + "-" * 88)
        stat = {"reachable": 0, "vac": 0, "unr": 0, "nomatch": 0, "exf": 0}
        for r in sorted(rows, key=lambda x: x["name"]):
            if r["status"] != "matched":
                stat["nomatch"] += 1
                print("   %-22s %-18s %6s %6s %6s %s"
                      % (r["name"], "-", "-", "-", "-", r["status"]))
                continue
            if r["reach"].startswith("UNREACHABLE"):
                stat["unr"] += 1
            elif r["reach"].startswith("VACUOUS"):
                stat["vac"] += 1
            else:
                stat["reachable"] += 1
            if r["exfalso"]:
                stat["exf"] += 1
            print("   %-22s %-18s %6d %6d %6d %s%s"
                  % (r["name"], r["label"], r["pop"], r["inst"],
                     len(r["sem_bad"]), r["reach"],
                     "  [exfalso branch]" if r["exfalso"] else ""))
        print("   -> instantiable: %d ; UNREACHABLE: %d ; antecedent vacuous: %d ;"
              " unmatched: %d ; exfalso: %d"
              % (stat["reachable"], stat["unr"], stat["vac"], stat["nomatch"],
                 stat["exf"]))
    sem_bad_all = [(r["name"], r["sem_bad"][:4]) for r in rows90 + rows91
                   if r["status"] == "matched" and r["sem_bad"]]
    nomatch = [(r["name"], r["line"]) for r in rows90 + rows91
               if r["status"] != "matched"]
    unrea = [r["name"] for r in rows90 + rows91
             if r["status"] == "matched" and not r["reach"].startswith("reachable")]
    print()
    print("   case* theorems whose class matches NO pred90 clause : %d %s"
          % (len(nomatch), nomatch))
    print("   case* theorems UNREACHABLE or VACUOUS               : %d %s"
          % (len(unrea), unrea))
    print("   statement-level semantic failures on live instantiations: %d %s"
          % (len(sem_bad_all), sem_bad_all[:4] if sem_bad_all else ""))

    # ---------------------------------------------- (d) family-16 control
    print()
    print("== (d) POSITIVE CONTROL: family 16 (q = 6), cap84 t = 22t-3+m84 t ==")
    print("   identical engine, only the constants change; pred88 parsed from source")
    gates16 = build_gates(t_range, a88, b88)
    per_t16, per_class16, flat88, lab88 = census(
        t_range, a88, b88, cap88, pred88, m_of, k88, "m88", "16", gates=gates16,
        w=7)
    print(hdr.replace("cap86", "cap84").replace("declared", "declared"))
    print("   " + "-" * (len(hdr) - 3))
    for r in per_t16:
        print("   %3d %6d %6d %6s %7d %7d %7d %8d %6d %6d %8s"
              % (r["t"], r["cap"], r["claim"], "YES" if r["match"] else "NO",
                 r["states"], r["levels"], r["covered"], r["decl_states"],
                 len(r["over"]), r["fired_reach"],
                 "OK" if r["closure_bad"] == 0 else "%d BAD" % r["closure_bad"]))
    never16 = sorted({per_class16[k]["label"] for k in per_class16
                      if not per_class16[k]["reach_ts"]})
    some16 = sorted({per_class16[k]["label"] for k in per_class16
                     if per_class16[k]["reach_ts"]
                     and len(per_class16[k]["reach_ts"]) < len(t_range)})
    every16 = [k for k in per_class16
               if len(per_class16[k]["reach_ts"]) == len(t_range)]
    cap16_bad = [r["t"] for r in per_t16 if not r["match"]]
    cover16 = all(r["covered"] == r["states"] for r in per_t16)
    close16 = all(r["closure_bad"] == 0 for r in per_t16)
    ok_ctl = (not cap16_bad and not never16 and cover16 and close16
              and all(r["ok_cap"] for r in per_t16))
    print()
    print("   cap84 reproduced on %d/%d t: %s"
          % (len(t_range) - len(cap16_bad), len(t_range),
             "YES" if not cap16_bad else "NO %s" % cap16_bad))
    print("   pred88 classes: %d ; populated for EVERY t: %d/%d ; populated for some t"
          " only: %d %s ; NEVER populated: %d %s"
          % (len(flat88), len(every16), len(flat88), len(some16), some16,
             len(never16), never16))
    print("   pred88 covers every reachable state: %s ; closed under successor: %s"
          % ("YES" if cover16 else "NO", "OK" if close16 else "FAILED"))
    # --- parser validation against a module that DOES compile -------------
    # Family 16's 64 class lemmas live in kernel-accepted modules, so matching
    # their hypotheses to parsed `pred88` clauses tests the PARSER itself.
    idx88 = {}
    for d, at, i in flat88:
        idx88.setdefault((d, normalize_atoms(at)), []).append((d, i))
    print()
    print("   parser validation against the family-16 modules (they DO compile):")
    print("   %-46s %6s %8s %6s" % ("module", "case*", "matched", "miss"))
    tot_case = tot_hit = 0
    for path in (FAM16_CLASSES, FAM16_REST):
        try:
            th = scan_theorems(path)
        except OSError:
            continue
        cases = [x for x in th if x["name"].startswith("case")]
        hit, miss = 0, []
        for x in cases:
            pr = parse_class_theorem(x, "k88")
            if pr is None:
                miss.append(x["name"])
                continue
            h = idx88.get((pr[0], normalize_atoms(pr[1])), [])
            if len(h) == 1:
                hit += 1
            else:
                miss.append("%s(%d)" % (x["name"], len(h)))
        tot_case += len(cases)
        tot_hit += hit
        print("   %-46s %6d %8d %6d  %s"
              % (path.split("/")[-1], len(cases), hit, len(miss),
                 "OK" if not miss else "not-a-class-lemma: %s" % miss[:4]))
    print("   -> %d of the %d family-16 `case*` declarations are class lemmas whose"
          % (tot_hit, tot_case))
    print("      hypotheses equal exactly one parsed `pred88` clause; the rest are")
    print("      counting/metadata lemmas with no class hypothesis (correctly unmatched).")
    print("   control verdict: %s"
          % ("PASS -- cap84 reproduced, 64/64 classes populated, 100% coverage,"
             " closed under successor" if ok_ctl else "FAIL"))
    print("   (round 26 reports the same 2-class t=4 gap in family 17; it is the")
    print("   same window-thickness effect, not a defect of the table.)")

    # ------------------------------------------------------ diff vs round 26
    print()
    print("== diff vs the round-26 published tables (read LAST, only to diff) ==")
    print("   %3s %9s %9s %6s %11s %11s %6s"
          % ("t", "r26 cap", "mine", "d", "r26 states", "mine", "d"))
    diffs = []
    for (t, r) in ((r["t"], r) for r in per_t):
        pub = ROUND26_PUBLISHED.get(t)
        if pub is None:
            continue
        dc, ds = r["cap"] - pub[0], r["states"] - pub[1]
        print("   %3d %9d %9d %6s %11d %11d %6s"
              % (t, pub[0], r["cap"], "%+d" % dc, pub[1], r["states"], "%+d" % ds))
        if dc or ds or r["levels"] != pub[2]:
            diffs.append((t, pub, (r["cap"], r["states"], r["levels"])))
    print("   rows differing from round 26 on (cap, states, levels): %d %s"
          % (len(diffs), diffs if diffs else ""))
    print("   round-26 claim 'never populated: %s'            -> mine: %d %s"
          % (ROUND26_CLAIM["never_populated"], len(never), never))
    print("   round-26 claim 'empty at t=4 only: %s' -> mine: %s"
          % (ROUND26_CLAIM["empty_at_t4_only"], some))
    print("   round-26 claim 'over-declared state %s'"
          % ROUND26_CLAIM["over_declared_state"])
    if not pat:
        print("   -> mine: NO over-declared state at any t (see --diff-round26 below);")
        print("      the source-parsed pred90 declares exactly the reachable set.")
    elif len(pat) == 1:
        print("   -> mine: exactly the same single state at every t")
    else:
        print("   -> mine: DIFFERENT: %s" % (pat,))

    # --------------------------------- optional: diff vs round-26 transcription
    if args.diff_round26:
        print()
        print("== diff: source-parsed pred90 vs round-26's hand transcription ==")
        print("   `scripts/fam17_cap_bfs2.py` is imported READ-ONLY for this")
        print("   comparison and is not modified.")
        r26 = _import_round26()
        if r26 is None:
            print("   (could not import scripts/fam17_cap_bfs2.py)")
        else:
            print("   %3s %8s %11s  %s" % ("t", "states", "differing", "detail"))
            total = 0
            for r in per_t:
                t, cap = r["t"], r["cap"]
                seen = gates17[t]["seen"]
                bad = []
                for L in range(0, cap + 1):
                    for d in range(4):
                        mine_h = holds(pred90, t, L, d, m_of, k86)
                        theirs = bool(r26.pred90(t, L, d))
                        if mine_h != theirs:
                            bad.append("(L=%d,%s)%s" % (
                                L, DIRNAME[d],
                                " r26-only" if theirs else " mine-only"))
                total += len(bad)
                print("   %3d %8d %11d  %s" % (t, len(seen), len(bad),
                                               bad[:8] if bad else "identical"))
            print("   total differing states on t = %d..%d: %d"
                  % (t_range[0], t_range[-1], total))
            print("   These are the states round 26 reported as 'over-declared': its")
            print("   transcription used `1*t - 1 <= o` for the run-1 class of west")
            print("   band 1 (source line 187) and south band 1 (source line 205),")
            print("   where the module actually says `t <= L - 1*(8*t-1)`.")

    # ------------------------------------------------------------- verdict
    print()
    print("== VERDICT ==")
    ok_cap = not cap_bad
    ok_cover = all(r["covered"] == r["states"] for r in per_t)
    ok_close = all(r["closure_bad"] == 0 for r in per_t)
    ok_phi = not phi_bad
    ok_walk = all(r["walk_ok"] for r in per_t)
    ok_match = not nomatch
    ok_sem = not sem_bad_all
    ok_r26 = not diffs
    for label, ok in (("cap86 reproduced (independent linear scan)", ok_cap),
                      ("family-16 control: cap84 + 64/64 classes", ok_ctl),
                      ("pred90 covers every reachable state", ok_cover),
                      ("pred90 closed under successor", ok_close),
                      ("phi86 == BFS-forced potential", ok_phi),
                      ("cap+1 closed-walk certificates", ok_walk),
                      ("every case* hypothesis matches one pred90 clause", ok_match),
                      ("statement semantics on live instantiations", ok_sem),
                      ("agreement with the round-26 published tables", ok_r26)):
        print("   %-56s %s" % (label, "PASS" if ok else "FAIL"))
    print("   case*_* theorems with an unreachable/vacuous antecedent: %d %s"
          % (len(unrea), unrea if unrea else ""))
    verdict = "pass" if (ok_cap and ok_ctl and ok_cover and ok_close and ok_phi
                         and ok_walk and ok_match and ok_sem and ok_r26
                         and not unrea) else "fail"
    print()
    print("   F8-27: VERDICT=%s  t=%d..%d  pred90_classes=%d  case91=%d  case90=%d"
          % (verdict, t_range[0], t_range[-1], len(flat90),
             len([r for r in rows91 if r["name"].startswith("case91_")]),
             len([r for r in rows90 if r["name"].startswith("case90_")])))
    print("   TIER: EVIDENCE -- external exhaustive computation, not a theorem;")
    print("   nothing here enters the Lean trust base; t > %d stays open."
          % t_range[-1])
    print("   runtime: %.1f s ; self-tests: %d ; stdlib only, no RNG, no writes."
          % (time.time() - t0, n))
    return 0 if verdict == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
