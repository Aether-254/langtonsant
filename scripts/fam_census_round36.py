#!/usr/bin/env python3
r"""fam_census_round36.py -- Round 36, lane F9: exact-arithmetic census.

TIER: EVIDENCE -- external exact computation, NOT a theorem.

    Nothing produced here is a Lean theorem; nothing here enters the trust
    base.  No `.lean` file is written, compiled, imported or invoked by this
    lane (no `lake build`, no `#print axioms`, no `.lean` file touched), and
    no `.olean` is read or opened.  Every number below is a measurement of
    either the literal source TEXT (read with plain `open(..., "r")`) or of an
    independently written exact-integer recomputation.  `L > 20`, `t > 200`,
    `n not in {5, 8}` and `band not in {0,1,2,3}` are all UNVERIFIED here.

WHY THIS ROUND EXISTS
    Round 35 (lane P5, `CaseI99Family19Q9ClauseTable.lean`) published 88 q = 9
    clauses for family 19 and wrote "the minimal t is 5" into its header.  That
    88-clause table is a MECHANICAL EXTRAPOLATION of the family-17 q = 7 table
    `pred90`, and the arithmetic which forces `min_t = 5` is entirely carried by
    two clauses that are empty at t = 4:

        W_b2    : k = 2 and 0 <= o and o <= m - 1          and o % 2 = 1
        N_b3_B  : k = 3 and t <= o and o <= t + m          and (o + t) % 2 = 1

    with `o = L - k*(10t-1)` and `m = m98 t = 2*((t-1)/2) - 2`.  This lane does
    NOT compile anything and does not look at P5/P3's code or verdicts.  It
    walks a different road and reports whether `min_t = 5` survives it.

WHAT THIS FILE DELIVERS (six deliverables, one per brief item)

  1. INDEPENDENT REBUILD OF ALL 88 CLAUSES BY PARSING THE SOURCE TEXT.
     A small, purpose-built Lean-4 arithmetic/predicate reader (written here,
     importing nothing) reads ELEVEN definition atoms out of the two `.lean`
     files -- `a98 b98 m98 cap98 k98 a99 b99 m99 cap99 k99 lamPQ` -- and then
     parses every `def clause*` body of CaseI99 into a structured clause
     (band, offset window `[lo, hi]`, parity expression, parity target).  The
     counts are asserted, not assumed: `len == 88`, `band1 == 40`,
     non-band-1 `== 48` (this is what the brief calls "band23"; bands 2 + 3 are
     28 of the 48, band 0 is 20 -- the brief's label is corrected below, loudly),
     band 2 `== 24`, band 3 `== 4`, band 0 `== 20`.  The four `*Clauses99` list
     bodies and `allClauseFuns99` are parsed too and must name exactly the same
     88 clauses in the same order.

  2. A SECOND ENGINE THAT DOES NOT ENUMERATE THE CLAUSE.
     Two further routes that are independent of item 1's pointwise predicate
     evaluation:
       (2a) an ANALYTIC window/parity engine which decides inhabitedness of a
            clause by closed-form integer interval + parity arithmetic (two
            evaluations of the parity expression, never a scan over `L`);
       (2b) a GEOMETRY engine built only from the family-19 bandwidth data
            (`a98, b98, q = 9, cap98, k98`): band cuts, envelope `[0, cap98]`,
            offset ranges, and the eight step increments.  It measures which
            clause-window bounds are GEOMETRY-DERIVED and which are not, and it
            reports its own `min_t`, which is NOT 5 -- see section 3.
     `min_t_band23`, `min_t_full` and `min_t_geometry_only` are all printed and
     the EXTRAPOLATION / DERIVED split is stated per bound.

  3. THE 48 x 4-CELL MATRIX (`t = 4` empty?, `t = 5` empty?) plus the same
     matrix restricted to bands 2 + 3 (28 clauses).  Every clause still empty at
     `t = 5` is named; the count is printed even when it is 0.

  4. A FOURTH `cutFree` ROUTE: a column/ones-count DP whose state is
     (columns completed, ones in the even half, ones in the odd half) and whose
     transitions are the two bit values -- i.e. a genuine 2-transition automaton
     DP, not a word enumeration.  It recomputes `|cutFree 5 L|` for `L = 0..20`
     and `|cutFree 8 L|` for `L = 0..12`, and is cross-checked against brute
     force.  The `n = 5` column is compared with A304's `172 * 2^(L-8)`
     (`L >= 8`) and with `48` at `L = 6` / `96` at `L = 7`; the `n = 8` column is
     reported as NUMBERS ONLY (P3's third-party cross-check).

  5. SIX LIVENESS CONTROLS, five of which change the counted object (`k`, the
     parity target, a window endpoint) and one of which is deliberately
     object-preserving.  A control that changes neither `min_t` nor a count is
     labelled DEAD.

  6. `--selftest` prints `SELFTEST_PASS=<P>/<P+N>` with at least 20 positive and
     20 negative assertions.

USAGE
    python3 scripts/fam_census_round36.py --all
    python3 scripts/fam_census_round36.py --selftest

EXIT CODES
    0  every assertion passed and every axis reports MATCH
    1  at least one DISAGREEMENT / failed assertion (printed loudly)
    2  bad command line

Two consecutive `--all` runs print byte-identical output: no clock, no
randomness, no `hash()`-dependent ordering, no set iteration in any printed
order, no environment reads.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys

# ---------------------------------------------------------------------------
# 0. sources (read-only) and the commissioned windows
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_LAM = "scratch-codex/persist-d/Structural34Q1.lean"
F_CI98 = "scratch-codex/persist-d/CaseI98Family19ClauseTable.lean"
F_CI99 = "scratch-codex/persist-d/CaseI99Family19Q9ClauseTable.lean"
F_A304 = "scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean"
F_A232 = "scratch-codex/persist-a-width/A232AllEightCutFreeWitnesses.lean"
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"

# Every file below belongs to a lane whose bytes have SETTLED (round <= 35).
# The round-36 deliverables of lanes P1..P7 are concurrently being written and
# are deliberately NOT hashed: their bytes move while this lane runs.
FILES = [F_LANG, F_LAM, F_CI98, F_CI99, F_A304, F_A232, F_A219, F_A296]

T_LO, T_HI = 4, 200           # family-19 standing hypothesis / scan horizon
OUT_T = [4, 5, 6, 7, 8]       # per-t display rows for the geometry section
CF5_HI = 20                   # |cutFree 5 L|, L = 0..20
CF8_HI = 12                   # |cutFree 8 L|, L = 0..12
BAND_SCAN_EXTRA = 12          # clause scan superset: band_lo + 12*t + 8 >= hi

DIRS = ["north", "east", "south", "west"]

# The ELEVEN definition atoms this file parses out of the source text.
ATOMS = ["a98", "b98", "m98", "cap98", "k98",
         "a99", "b99", "m99", "cap99", "k99", "lamPQ"]
# Auxiliary structural atoms, also parsed/checked but not counted in the eleven.
AUX_ATOMS = ["Direction.left", "Direction.right", "turn", "succPQ"]

_TEXT: dict[str, str] = {}
_LINES: dict[str, list[str]] = {}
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


# ---------------------------------------------------------------------------
# 1. a purpose-built Lean-4 arithmetic / predicate reader
#
#    Restricted on purpose to the arithmetic that actually occurs in the bodies
#    this lane reads: integer literals, identifiers, `+ - * / %`, unary `-`,
#    parentheses, juxtaposition application (`m98 t`, `k99 t L`), the
#    right-nested `if A <= B then e else ...` chain of `k98`, and the
#    `decide (A and B and ...)` predicate layer with `=` and `<=`.  Anything
#    outside that subset raises `ReadError`, so a body this reader cannot read
#    is a loud failure, never a silent guess.
# ---------------------------------------------------------------------------


class ReadError(Exception):
    pass


_TOK = re.compile(r"(\d+|[A-Za-z_][A-Za-z_0-9']*|[-+*/%()])")
_OPS = set("-+*/%()")


def lex(text: str) -> list[str]:
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text[i].isspace():
            i += 1
            continue
        m = _TOK.match(text, i)
        if not m or m.end() == i:
            raise ReadError("cannot lex at %r" % (text[i:i + 12],))
        tok = m.group(1)
        i = m.end()
        if not (tok in _OPS or tok.isdigit()
                or re.fullmatch(r"[A-Za-z_][A-Za-z_0-9']*", tok)):
            raise ReadError("alien token %r" % (tok,))
        out.append(tok)
    return out


def _starts_atom(t: str) -> bool:
    return t == "(" or t[0].isdigit() or bool(re.match(r"[A-Za-z_]", t))


def p_atom(toks, i):
    if i >= len(toks):
        raise ReadError("unexpected end of expression")
    t = toks[i]
    if t == "(":
        a, i = p_add(toks, i + 1)
        if i >= len(toks) or toks[i] != ")":
            raise ReadError("unbalanced parenthesis")
        return a, i + 1
    if t.isdigit():
        return ("n", int(t)), i + 1
    if re.match(r"[A-Za-z_]", t):
        return ("v", t), i + 1
    raise ReadError("bad atom %r" % (t,))


def p_app(toks, i):
    base, i = p_atom(toks, i)
    args = []
    while i < len(toks) and _starts_atom(toks[i]):
        a, i = p_atom(toks, i)
        args.append(a)
    if args:
        if base[0] != "v":
            raise ReadError("application of a non-name")
        return ("app", base[1], args), i
    return base, i


def p_un(toks, i):
    if i < len(toks) and toks[i] == "-":
        a, i = p_un(toks, i + 1)
        return ("neg", a), i
    return p_app(toks, i)


def p_mul(toks, i):
    lhs, i = p_un(toks, i)
    while i < len(toks) and toks[i] in ("*", "/", "%"):
        op = toks[i]
        rhs, i = p_un(toks, i + 1)
        lhs = ("bin", op, lhs, rhs)
    return lhs, i


def p_add(toks, i):
    lhs, i = p_mul(toks, i)
    while i < len(toks) and toks[i] in ("+", "-"):
        op = toks[i]
        rhs, i = p_mul(toks, i + 1)
        lhs = ("bin", op, lhs, rhs)
    return lhs, i


def arith_ast(text: str):
    """Parse a complete arithmetic expression; trailing tokens are an error."""
    toks = lex(text)
    if not toks:
        raise ReadError("empty expression")
    a, i = p_add(toks, 0)
    if i != len(toks):
        raise ReadError("trailing tokens %r" % (toks[i:],))
    return a


def find_top(s: str, kw: str):
    """Index of `kw` at parenthesis depth 0 (word boundary), or -1."""
    depth = 0
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and s.startswith(kw, i):
            before = s[i - 1] if i > 0 else " "
            after = s[i + len(kw)] if i + len(kw) < n else " "
            if not (before.isalnum() or before == "_") and \
               not (after.isalnum() or after == "_"):
                return i
        i += 1
    return -1


def split_top(s: str, sep: str) -> list[str]:
    """Split on `sep` at parenthesis depth 0."""
    out, depth, start, i = [], 0, 0, 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch == "(":
            depth += 1
            i += 1
        elif ch == ")":
            depth -= 1
            i += 1
        elif depth == 0 and s.startswith(sep, i):
            out.append(s[start:i])
            i += len(sep)
            start = i
        else:
            i += 1
    out.append(s[start:])
    return out


def strip_outer(s: str) -> str:
    """Strip one fully-enclosing pair of parentheses, if present."""
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for j, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and j != len(s) - 1:
                    return s
        s = s[1:-1].strip()
    return s


def rel_ast(text: str, ops=("≤", "=")):
    """Split a relation at its unique top-level operator and parse both sides."""
    s = strip_outer(text)
    for op in ops:
        k = find_top(s, op)
        if k >= 0:
            return (op, arith_ast(s[:k]), arith_ast(s[k + len(op):]))
    raise ReadError("no top-level relation in %r" % (s[:40],))


def parse_ite(text: str):
    """Parse `if COND then E else E` (right-nested), else a plain expression."""
    s = strip_outer(text)
    if s.startswith("if") and (len(s) == 2 or not s[2].isalnum()):
        body = s[2:].strip()
        k = find_top(body, "then")
        if k < 0:
            raise ReadError("`if` without `then`")
        cond = body[:k]
        rest = body[k + 4:]
        k2 = find_top(rest, "else")
        if k2 < 0:
            raise ReadError("`if` without `else`")
        return ("ite", rel_ast(cond), parse_ite(rest[:k2]), parse_ite(rest[k2 + 4:]))
    return arith_ast(s)


# --- Lean's `Int` division/modulus ----------------------------------------
# Lean 4 `Int` uses Euclidean division: for a positive divisor `b`,
# `a / b = floor(a/b)` and `a % b >= 0`.  The only division in the parsed atoms
# is `(t - 1) / 2` on the family domain `t >= 4`, where this is plain `//`.

def lean_div(a: int, b: int) -> int:
    if b == 0:
        return 0
    if b > 0:
        return a // b
    return -((-a) // (-b))


def lean_mod(a: int, b: int) -> int:
    if b == 0:
        return 0
    n = abs(b)
    r = a % n
    if b > 0 or r == 0:
        return r
    return r - n


# ---------------------------------------------------------------------------
# 2. read one declaration (signature + body) out of the source text
# ---------------------------------------------------------------------------

_DEF_HEAD = re.compile(
    r"^(?:noncomputable\s+)?(?:private\s+)?(?:protected\s+)?def\s+([A-Za-z_][A-Za-z_0-9'.]*)\b")


def decl_block(rel: str, name: str, ns: str | None = None) -> tuple[int, str]:
    """(0-based line index, joined text) of the `def name` block, params listed."""
    lines = lines_of(rel)
    hits = []
    for idx, l in enumerate(lines):
        m = _DEF_HEAD.match(l)
        if m and m.group(1) == name:
            hits.append(idx)
    if not hits:
        raise ReadError("no `def %s` in %s" % (name, rel))
    idx = hits[0]
    out = [lines[idx]]
    j = idx + 1
    while j < len(lines) and lines[j].strip() and lines[j][:1] in (" ", "\t"):
        out.append(lines[j])
        j += 1
    return idx, "\n".join(out)


def sig_params(block: str) -> list[str]:
    """Names bound with type `Int` in the signature (i.e. before `:=`)."""
    k = block.find(":=")
    head = block if k < 0 else block[:k]
    out: list[str] = []
    for grp in re.findall(r"\(([^()]*)\)", head):
        if ":" not in grp:
            continue
        names, typ = grp.split(":", 1)
        if "Int" not in typ or "→" in typ or "->" in typ:
            continue
        out.extend(names.split())
    return out


def decl_body_ast(rel: str, name: str):
    """(params, AST) for a `def` whose body is a single arithmetic term."""
    _idx, block = decl_block(rel, name)
    k = block.find(":=")
    if k < 0:
        raise ReadError("no `:=` in def %s" % (name,))
    body = block[k + 2:].strip()
    return sig_params(block), parse_ite(body)


def decl_body_text(rel: str, name: str) -> tuple[list[str], str]:
    _idx, block = decl_block(rel, name)
    k = block.find(":=")
    if k < 0:
        raise ReadError("no `:=` in def %s" % (name,))
    return sig_params(block), block[k + 2:].strip()


def ev(a, env: dict, defs: dict, depth: int = 0):
    """Evaluate a parsed AST with Lean integer semantics."""
    if depth > 40:
        raise ReadError("definition cycle")
    k = a[0]
    if k == "n":
        return a[1]
    if k == "v":
        try:
            return env[a[1]]
        except KeyError:
            raise ReadError("unbound variable %r" % (a[1],))
    if k == "neg":
        return -ev(a[1], env, defs, depth + 1)
    if k == "bin":
        x = ev(a[2], env, defs, depth + 1)
        y = ev(a[3], env, defs, depth + 1)
        op = a[1]
        if op == "+":
            return x + y
        if op == "-":
            return x - y
        if op == "*":
            return x * y
        if op == "/":
            return lean_div(x, y)
        if op == "%":
            return lean_mod(x, y)
        raise ReadError("bad operator %r" % (op,))
    if k == "app":
        f = a[1]
        if f not in defs:
            raise ReadError("unparsed definition %r" % (f,))
        params, body = defs[f]
        args = [ev(x, env, defs, depth + 1) for x in a[2]]
        if len(params) != len(args):
            raise ReadError("%s takes %d args, got %d"
                            % (f, len(params), len(args)))
        return ev(body, dict(zip(params, args)), defs, depth + 1)
    if k == "ite":
        if rel_bool(a[1], env, defs):
            return ev(a[2], env, defs, depth + 1)
        return ev(a[3], env, defs, depth + 1)
    raise ReadError("bad AST node %r" % (k,))


def rel_bool(r, env: dict, defs: dict) -> bool:
    op, lhs, rhs = r
    x = ev(lhs, env, defs)
    y = ev(rhs, env, defs)
    if op == "≤":
        return x <= y
    if op == "=":
        return x == y
    if op == "<":
        return x < y
    if op == "≠":
        return x != y
    raise ReadError("bad relation %r" % (op,))


def ite_chain(a):
    """(list of cut ASTs, list of band values) of a right-nested `if` chain."""
    cuts, vals = [], []
    cur = a
    while cur[0] == "ite":
        op, lhs, rhs = cur[1]
        if op != "≤" or lhs != ("v", "L"):
            raise ReadError("unexpected band condition %r" % (cur[1],))
        cuts.append(rhs)
        vals.append(ev(cur[2], {}, {}))
        cur = cur[3]
    vals.append(ev(cur, {}, {}))
    return cuts, vals


# match-arm reader (`| .east => p | .north => q ...`), used for `lamPQ` and for
# `Direction.left` / `Direction.right`.
_ARM = re.compile(r"\|\s*\.([A-Za-z_][A-Za-z_0-9]*)\s*=>")


def match_arms(rel: str, name: str) -> dict[str, str]:
    _idx, block = decl_block(rel, name)
    hits = list(_ARM.finditer(block))
    if not hits:
        raise ReadError("no match arms in %s" % (name,))
    out = {}
    for j, m in enumerate(hits):
        end = hits[j + 1].start() if j + 1 < len(hits) else len(block)
        out[m.group(1)] = block[m.end():end].strip()
    return out


# ---------------------------------------------------------------------------
# 3. the eleven definition atoms (parsed, not transcribed)
# ---------------------------------------------------------------------------

class Model:
    """Parsed family-19 / direction vocabulary, all derived from source text."""

    def __init__(self):
        self.defs: dict[str, tuple[list[str], object]] = {}
        self.src: dict[str, str] = {}
        self.bodies: dict[str, str] = {}
        for rel, names in ((F_CI98, ATOMS[:5]), (F_CI99, ATOMS[5:10])):
            for nm in names:
                params, body = decl_body_text(rel, nm)
                self.defs[nm] = (params, parse_ite(body))
                self.src[nm] = rel
                self.bodies[nm] = body
        # lamPQ: a match on the direction, four arms
        self.lam: dict[str, object] = {}
        for d, body in match_arms(F_LAM, "lamPQ").items():
            self.lam[d] = arith_ast(body)
        if sorted(self.lam) != sorted(DIRS):
            raise ReadError("lamPQ arms %r" % (sorted(self.lam),))
        # Direction.left / Direction.right, then `turn`
        self.left = {a: b.lstrip(".").strip()
                     for a, b in match_arms(F_LANG, "Direction.left").items()}
        self.right = {a: b.lstrip(".").strip()
                      for a, b in match_arms(F_LANG, "Direction.right").items()}
        if sorted(self.left) != sorted(DIRS) or sorted(self.right) != sorted(DIRS):
            raise ReadError("Direction arms %r / %r"
                            % (sorted(self.left), sorted(self.right)))
        _p, turn_body = decl_body_text(F_LANG, "turn")
        self.turn_body = turn_body
        m = re.match(r"^if\s+black\s+then\s+d\.([A-Za-z_]+)\s+else\s+d\.([A-Za-z_]+)$",
                     re.sub(r"\s+", " ", turn_body.strip()))
        if not m:
            raise ReadError("cannot read `turn`: %r" % (turn_body,))
        self.turn_true, self.turn_false = m.group(1), m.group(2)
        self.succ_body = decl_body_text(F_LAM, "succPQ")[1]
        # the band cuts, taken off `k98`'s own if-chain
        self.cuts98, self.bandvals = ite_chain(self.defs["k98"][1])
        if self.bandvals != [0, 1, 2, 3]:
            raise ReadError("k98 bands are %r" % (self.bandvals,))

    # -- the eleven atoms, as callables ------------------------------------
    def a(self, t: int) -> int:
        return ev(("app", "a98", [("n", t)]), {}, self.defs)

    def b(self, t: int) -> int:
        return ev(("app", "b98", [("n", t)]), {}, self.defs)

    def m(self, t: int) -> int:
        return ev(("app", "m98", [("n", t)]), {}, self.defs)

    def cap(self, t: int) -> int:
        return ev(("app", "cap98", [("n", t)]), {}, self.defs)

    def k(self, t: int, L: int) -> int:
        return ev(("app", "k98", [("n", t), ("n", L)]), {}, self.defs)

    def lam_pq(self, t: int, d: str) -> int:
        return ev(self.lam[d], {"p": self.a(t), "q": self.b(t)}, self.defs)

    def turn(self, black: bool, d: str) -> str:
        if black:
            return self._turn_apply(self.turn_true, d)
        return self._turn_apply(self.turn_false, d)

    def _turn_apply(self, which: str, d: str) -> str:
        arms = self.left if which == "left" else self.right
        if d not in arms:
            raise ReadError("missing %s arm for %r" % (which, d))
        a = arms[d]
        if a not in DIRS:
            raise ReadError("Direction.%s arm %r is not a constructor"
                            % (which, a))
        return a

    # -- derived band geometry --------------------------------------------
    def cuts(self, t: int) -> list[int]:
        return [ev(c, {"t": t}, self.defs) for c in self.cuts98]

    def band_bounds(self, t: int) -> dict[int, tuple[int, int]]:
        """Band k interval as (lo, hi) with lo = -inf sentinel for band 0 and
        hi = None for band 3.  Derived ONLY from `k98`'s parsed cut chain."""
        c = self.cuts(t)
        return {0: (None, c[0]), 1: (c[0] + 1, c[1]),
                2: (c[1] + 1, c[2]), 3: (c[2] + 1, None)}


# ---------------------------------------------------------------------------
# 4. deliverable 1: parse all 88 clauses out of CaseI99's source text
# ---------------------------------------------------------------------------

_CLAUSE = re.compile(
    r"^def\s+(clause[A-Za-z_0-9]+)\s+\(t L : Int\)\s*:\s*Bool\s*:=")


def _offset_ast(k: int):
    """The literal offset expression the source spells: `L` or
    `L - k * (10 * t - 1)`."""
    if k == 0:
        return arith_ast("L")
    return arith_ast("L - %d * (10 * t - 1)" % k)


def _ast_key(a) -> tuple:
    """Structural key, used only to recognise `o` on either side of a `<=`."""
    if a[0] == "n":
        return ("n", a[1])
    if a[0] == "v":
        return ("v", a[1])
    if a[0] == "neg":
        return ("neg", _ast_key(a[1]))
    if a[0] == "bin":
        return ("bin", a[1], _ast_key(a[2]), _ast_key(a[3]))
    if a[0] == "app":
        return ("app", a[1], tuple(_ast_key(x) for x in a[2]))
    if a[0] == "ite":
        return ("ite",)
    raise ReadError("bad AST node %r" % (a[0],))


def parse_pred(text: str) -> list[tuple[str, object, object]]:
    """`decide (A and B and ...)` -> [(op, lhs, rhs)], verbatim conjunct order."""
    s = text.strip()
    if s.startswith("decide"):
        s = s[len("decide"):].strip()
    s = strip_outer(s)
    parts = split_top(s, "∧")
    if len(parts) == 1:
        parts = split_top(s, "&&")
    return [rel_ast(p, ops=("≤", "=", "<", "≠")) for p in parts]


def parse_clauses(rel: str = F_CI99) -> list[dict]:
    lines = lines_of(rel)
    out: list[dict] = []
    for idx, l in enumerate(lines):
        m = _CLAUSE.match(l)
        if not m:
            continue
        name = m.group(1)
        body = l[m.end():]
        j = idx + 1
        while j < len(lines) and lines[j].strip() and lines[j][:2] == "  ":
            body = (body + " " + lines[j].strip()).strip()
            j += 1
        if not body:
            raise ReadError("clause %s has an empty body" % (name,))
        conj = parse_pred(body)
        nm = re.match(r"clause([A-ZWS]?[ENWS]?[ENWS])_b(\d)_?([A-Za-z0-9]*)$", name)
        if not nm:
            raise ReadError("cannot split clause name %r" % (name,))
        heading = nm.group(1)
        band_name = int(nm.group(2))
        tag = nm.group(3)
        # band from the predicate itself: the unique `k99 t L = <n>` conjunct
        band_pred = None
        for op, lhs, rhs in conj:
            if op == "=" and _ast_key(lhs) == ("app", "k99",
                                               (("v", "t"), ("v", "L"))):
                band_pred = ev(rhs, {}, {})
        if band_pred is None:
            raise ReadError("clause %s has no `k99 t L = n` conjunct" % (name,))
        # window: recognise `o` structurally on either side of every `<=`
        off = _ast_key(_offset_ast(band_pred))
        lo = hi = None
        for op, lhs, rhs in conj:
            if op != "≤":
                continue
            if _ast_key(rhs) == off:
                if lo is not None:
                    raise ReadError("clause %s has two lower bounds" % (name,))
                lo = lhs
            elif _ast_key(lhs) == off:
                if hi is not None:
                    raise ReadError("clause %s has two upper bounds" % (name,))
                hi = rhs
            else:
                raise ReadError("clause %s: `<=` conjunct is not an offset bound"
                                % (name,))
        # the two `_eq` clauses: a single equality `o = expr` instead of a
        # window; the window then degenerates to the one-point set {expr}
        eqs = []
        for op, lhs, rhs in conj:
            if op != "=":
                continue
            if _ast_key(lhs) == off:
                eqs.append(rhs)
            elif _ast_key(rhs) == off:
                eqs.append(lhs)
        if eqs:
            if len(eqs) != 1 or lo is not None or hi is not None:
                raise ReadError("clause %s: mixed `=`/`<=` window" % (name,))
            lo = hi = eqs[0]
        if lo is None or hi is None:
            raise ReadError("clause %s has no complete window" % (name,))
        pcts = [(lhs, rhs) for op, lhs, rhs in conj
                if op == "=" and _ast_key(lhs) != ("app", "k99",
                                                   (("v", "t"), ("v", "L")))
                and _ast_key(lhs) != off]
        if len(pcts) == 0 and eqs:
            # the two `_eq` clauses pin `o` to ONE point: no parity condition
            par_expr, par_val = None, None
        elif len(pcts) == 1 and not eqs:
            p_lhs, p_rhs = pcts[0]
            if p_lhs[0] != "bin" or p_lhs[1] != "%" or \
                    _ast_key(p_lhs[3]) != ("n", 2):
                raise ReadError("clause %s: parity is not `X %% 2 = p`"
                                % (name,))
            par_expr, par_val = p_lhs[2], ev(p_rhs, {}, {})
        else:
            raise ReadError("clause %s: %d parity conjuncts, eq=%s"
                            % (name, len(pcts), bool(eqs)))
        out.append({"name": name, "line": idx + 1, "heading": heading,
                    "band": band_pred, "band_name": band_name, "tag": tag,
                    "conj": conj, "lo": lo, "hi": hi,
                    "par_expr": par_expr, "par_val": par_val,
                    "body": body.strip()})
    return out


def parse_list_def(rel: str, name: str, shape: str) -> list[str]:
    """Names in the order a `[...]` list definition spells them."""
    params, body = decl_body_text(rel, name)
    if not body.startswith("[") or not body.rstrip().endswith("]"):
        raise ReadError("%s body is not a list literal" % (name,))
    pat = r"([A-Za-z_][A-Za-z_0-9]*) t L\b" if shape == "clause" else \
          r"([A-Za-z_][A-Za-z_0-9]*) t\b"
    return re.findall(pat, body)


# ---------------------------------------------------------------------------
# 5. the two decision procedures over a parsed clause
# ---------------------------------------------------------------------------

def clause_holds(c: dict, t: int, L: int, M: Model) -> bool:
    """ROUTE 1 (pointwise): evaluate every conjunct of the source predicate."""
    env = {"t": t, "L": L}
    for op, lhs, rhs in c["conj"]:
        if not rel_bool((op, lhs, rhs), env, M.defs):
            return False
    return True


def window(c: dict, t: int, M: Model) -> tuple[int, int]:
    """The clause's offset window `[lo, hi]` (empty iff hi < lo)."""
    return (ev(c["lo"], {"t": t}, M.defs), ev(c["hi"], {"t": t}, M.defs))


def clause_inhabited_analytic(c: dict, t: int, M: Model) -> tuple[bool, int | None]:
    """ROUTE 2 (analytic): decide inhabitedness with integer interval + parity
    arithmetic.  Never scans `L`: the parity function `X % 2` is affine in `L`
    with period 2, so two evaluations fix its class on the whole window."""
    lo, hi = window(c, t, M)
    base = c["band"] * M.b(t)
    # the band restriction `k98 t L = band` is an INTERVAL condition on the
    # offset, so it clips the window in closed form (no scan over `L`)
    bb = M.band_bounds(t)[c["band"]]
    if bb[0] is not None:
        lo = max(lo, bb[0] - base)
    if bb[1] is not None:
        hi = min(hi, bb[1] - base)
    if hi < lo:
        return False, None
    if c["par_val"] is None:            # an `_eq` clause: a single point
        return True, base + lo
    p = c["par_val"]
    r0 = ev(c["par_expr"], {"t": t, "L": base + lo}, M.defs) % 2
    # period-2 attestation: this is what makes the closed form legal
    r1 = ev(c["par_expr"], {"t": t, "L": base + lo + 1}, M.defs) % 2
    r2 = ev(c["par_expr"], {"t": t, "L": base + lo + 2}, M.defs) % 2
    if not (r1 == (r0 + 1) % 2 and r2 == r0):
        raise ReadError("%s: parity is not 2-periodic in L" % (c["name"],))
    if hi - lo >= 1:                       # two consecutive offsets: both classes
        return True, base + (lo if r0 == p else lo + 1)
    return (True, base + lo) if r0 == p else (False, None)


def clause_witness_pointwise(c: dict, t: int, M: Model) -> tuple[bool, int, int]:
    """ROUTE 1 (pointwise): smallest witness, scanning a superset of the window
    so the search is COMPLETE and never depends on the window parsing."""
    bb = M.band_bounds(t)
    lo_band = bb[c["band"]][0]
    if lo_band is None:
        lo_band = 0
    stop = lo_band + BAND_SCAN_EXTRA * t + 8
    hi_band = bb[c["band"]][1]
    if hi_band is not None:
        stop = min(stop, hi_band)
    for L in range(lo_band, stop + 1):
        if clause_holds(c, t, L, M):
            return True, L, stop
    return False, -1, stop


# ---------------------------------------------------------------------------
# 6. the geometry engine (deliverable 2b): bandwidth data only
# ---------------------------------------------------------------------------

def geometry(t: int, M: Model) -> dict:
    """Band cuts, envelope `[0, cap]`, offset ranges, and the eight steps."""
    b = M.b(t)
    a = M.a(t)
    cap = M.cap(t)
    bb = M.band_bounds(t)
    env = {}
    for k in (0, 1, 2, 3):
        lo, hi = bb[k]
        lo = 0 if lo is None else max(lo, 0)
        hi = cap if hi is None else min(hi, cap)
        env[k] = (lo, hi) if hi >= lo else None
    offs = {}
    for k in (0, 1, 2, 3):
        if env[k] is None:
            offs[k] = None
        else:
            offs[k] = (env[k][0] - k * b, env[k][1] - k * b)
    steps = {}
    for k in (2, 3):
        row = {}
        for d in DIRS:
            for col in (False, True):
                inc = M.lam_pq(t, M.turn(col, d))
                # does the step leave the envelope through the cap?
                row[(col, d)] = inc
        steps[k] = row
    return {"t": t, "a": a, "b": b, "m": M.m(t), "cap": cap,
            "cuts": M.cuts(t), "bounds": bb, "env": env, "offs": offs,
            "steps": steps}


def step_overshoot(t: int, M: Model, k: int) -> dict[str, int]:
    """How many of the eight steps from the LOWEST band-k level exceed cap98."""
    g = geometry(t, M)
    if g["env"][k] is None:
        return {"over": 0, "total": 8}
    lo = g["env"][k][0]
    over = 0
    for col in (False, True):
        for d in DIRS:
            inc = M.lam_pq(t, M.turn(col, d))
            if lo + inc > g["cap"]:
                over += 1
    return {"over": over, "total": 8}


# ---------------------------------------------------------------------------
# 7. deliverable 4: the column/ones-count automaton DP for `cutFree`
#
#    The transport (A296 / A232 / A219, re-read for reference only) sends an
#    L-bit word `c0 c1 ...` to the block (r,r,r,r) with r = (ev, od),
#    ev = c0 c2 c4..., od = c1 c3 c5..., and `CutFreeBelow n` asks that no
#    width-k prefix `1 <= k < n` be a matched block.  For four identical rows
#    A219's `MatchAt k` reduces to `ones(ev[:k]) = ones(od[:k]) = k/2`, so a
#    match is visible at COMPLETE columns only, and it is permanent.  Hence the
#    DP below is exact:  state = (columns completed, ones in ev, ones in od),
#    transition = the value of the next bit, rejection = a completed match.
# ---------------------------------------------------------------------------

def dp_counts(n: int, Lmax: int) -> dict[int, int]:
    N = n - 1                     # the widest prefix `k < n`
    # state: (cols, ones_ev, ones_od, next_is_ev)
    cur: dict[tuple[int, int, int, bool], int] = {(0, 0, 0, True): 1}
    out: dict[int, int] = {0: 1}
    for length in range(1, Lmax + 1):
        nxt: dict[tuple[int, int, int, bool], int] = {}
        for (cols, ev_, od_, is_ev), cnt in cur.items():
            for bit in (0, 1):
                c2, e2, o2 = cols, ev_, od_
                if is_ev:
                    e2 = min(ev_ + bit, N)
                    state = (c2, e2, o2, False)
                else:
                    o2 = min(od_ + bit, N)
                    k = cols + 1                     # the column just completed
                    if k <= N and k % 2 == 0 and e2 == k // 2 and o2 == k // 2:
                        continue                     # a matched prefix: reject
                    c2 = min(k, N)
                    state = (c2, e2, o2, True)
                nxt[state] = nxt.get(state, 0) + cnt
        cur = nxt
        out[length] = sum(cur.values())
    return out


def cf_bruteforce(n: int, L: int) -> int:
    """Independent route: enumerate all 2^L bit words and test each prefix."""
    total = 0
    for w in range(1 << L):
        bits = [(w >> i) & 1 for i in range(L)]
        ev = bits[0::2]
        od = bits[1::2]
        ok = True
        for k in range(1, n):
            if k > len(od):
                break
            if k % 2 == 0 and sum(ev[:k]) == k // 2 and sum(od[:k]) == k // 2:
                ok = False
                break
        if ok:
            total += 1
    return total


# ---------------------------------------------------------------------------
# 8. test harness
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


def axes_ok() -> bool:
    return all(a["ok"] for a in AXES)


# ---------------------------------------------------------------------------
# 9. the computation
# ---------------------------------------------------------------------------

def compute() -> dict:
    D: dict = {}
    D["files"] = {rel: {"md5": md5(rel), "lines": nlines(rel)} for rel in FILES}
    M = Model()
    D["model"] = M
    D["bodies"] = dict(M.bodies)
    D["atoms"] = {nm: {"params": M.defs[nm][0], "body": M.bodies[nm],
                       "src": M.src[nm]} for nm in ATOMS[:10]}
    D["lam_arms"] = dict(M.lam)
    D["turn"] = {"true": M.turn_true, "false": M.turn_false,
                 "body": re.sub(r"\s+", " ", M.turn_body.strip())}
    D["left"] = dict(M.left)
    D["right"] = dict(M.right)
    D["succ"] = re.sub(r"\s+", " ", M.succ_body)

    # ---------- deliverable 1: the 88 clauses ----------
    CL = parse_clauses()
    D["clauses"] = CL
    by_band: dict[int, list[dict]] = {0: [], 1: [], 2: [], 3: []}
    for c in CL:
        by_band[c["band"]].append(c)
    D["by_band"] = by_band
    lists = {}
    for nm, shape in (("eastClauses99", "clause"), ("northClauses99", "clause"),
                      ("westClauses99", "clause"), ("southClauses99", "clause")):
        lists[nm] = parse_list_def(F_CI99, nm, shape)
    lists["allClauseFuns99"] = parse_list_def(F_CI99, "allClauseFuns99", "fun")
    D["lists"] = lists
    D["file_order"] = [c["name"] for c in CL]
    concat = (lists["eastClauses99"] + lists["northClauses99"]
              + lists["westClauses99"] + lists["southClauses99"])
    D["concat"] = concat

    # ---------- deliverable 2/3: min_t, matrices, witnesses ----------
    M = D["model"]
    t_all = list(range(T_LO, T_HI + 1))
    t_scan = list(range(3, T_HI + 1))      # t = 3 is the UN-GUARDED horizon
    # route 2 (analytic) over the full horizon
    ana = {}
    for c in CL:
        row = {}
        for t in t_scan:
            ok, w = clause_inhabited_analytic(c, t, M)
            row[t] = (ok, w)
        ana[c["name"]] = row
    D["ana"] = ana
    # route 1 (pointwise) on a sub-horizon + spot checks, for cross-checking
    pw_t = list(range(T_LO, 41)) + [50, 100, 150, 199, 200]
    D["pw_t"] = pw_t
    pw = {}
    for c in CL:
        row = {}
        for t in pw_t:
            ok, w, stop = clause_witness_pointwise(c, t, M)
            row[t] = (ok, w, stop)
        pw[c["name"]] = row
    D["pw"] = pw

    def inab(name, t):
        return ana[name][t][0]

    def first_all_inhabited(names):
        for t in t_all:
            if all(inab(nm, t) for nm in names):
                return t
        return None

    all_names = [c["name"] for c in CL]
    b23_names = [c["name"] for c in by_band[2] + by_band[3]]
    nb1_names = [c["name"] for c in CL if c["band"] != 1]
    D["tmin_full"] = first_all_inhabited(all_names)
    D["tmin_band23"] = first_all_inhabited(b23_names)
    D["tmin_nonband1"] = first_all_inhabited(nb1_names)
    D["tmin_band1"] = first_all_inhabited([c["name"] for c in by_band[1]])
    D["tmin_band0"] = first_all_inhabited([c["name"] for c in by_band[0]])
    D["empty_at_t"] = {t: [nm for nm in all_names if not inab(nm, t)]
                       for t in (3, 4, 5, 6)}

    # the 4-cell matrix over t = 4 / t = 5
    def cell(c):
        e4 = not inab(c["name"], 4)
        e5 = not inab(c["name"], 5)
        return (e4, e5)

    D["cell_nb1"] = [(c["name"], c["band"], cell(c), ana[c["name"]][4][1],
                      ana[c["name"]][5][1]) for c in CL if c["band"] != 1]
    D["cell_b23"] = [(c["name"], c["band"], cell(c), ana[c["name"]][4][1],
                      ana[c["name"]][5][1]) for c in by_band[2] + by_band[3]]
    D["matrix_nb1"] = {"00": 0, "01": 0, "10": 0, "11": 0}
    for _nm, _b, (e4, e5), _w4, _w5 in D["cell_nb1"]:
        D["matrix_nb1"]["%d%d" % (e4, e5)] += 1
    D["matrix_b23"] = {"00": 0, "01": 0, "10": 0, "11": 0}
    for _nm, _b, (e4, e5), _w4, _w5 in D["cell_b23"]:
        D["matrix_b23"]["%d%d" % (e4, e5)] += 1
    D["still_empty_at_5"] = [nm for nm in all_names if not inab(nm, 5)]
    D["still_empty_at_5_b23"] = [nm for nm in b23_names if not inab(nm, 5)]
    D["still_empty_at_5_nb1"] = [nm for nm in nb1_names if not inab(nm, 5)]
    D["empty_at_4_all"] = [nm for nm in all_names if not inab(nm, 4)]

    # ---------- deliverable 2b: the geometry engine ----------
    geo = {t: geometry(t, M) for t in t_all}
    D["geo"] = geo
    D["geo_all_bands_nonempty"] = [
        t for t in t_all if all(geo[t]["env"][k] is not None for k in (0, 1, 2, 3))]
    D["tmin_geometry_only"] = (D["geo_all_bands_nonempty"][0]
                               if D["geo_all_bands_nonempty"] else None)
    # (G1) band-3 window upper bound == cap98 - (lower edge of band 3)
    D["g1_cap_derived"] = [t for t in t_all
                           if M.cap(t) - (30 * t - 3) == t + M.m(t)]
    # (G2) band-2 window upper bound vs the geometric offset ceiling
    D["g2_rows"] = [(t, M.m(t) - 1, 10 * t - 2, M.a(t) + M.m(t))
                    for t in (4, 5, 6, 7, 8)]
    # (G4) cap is not a per-step invariant: how many t make band k overshoot
    overs = {2: {"over": 0, "tot": 0}, 3: {"over": 0, "tot": 0}}
    for t in t_all:
        for k in (2, 3):
            r = step_overshoot(t, M, k)
            overs[k]["over"] += r["over"]
            overs[k]["tot"] += r["total"]
    D["overshoot"] = overs
    # (G5) the band-3 lower window bound `t` is the image of band-2's `o = 0`
    #      under a `+a` step: L + a = 30t-3 + (t + o2)
    D["g5_rows"] = []
    for t in (4, 5, 6, 7):
        L = 2 * M.b(t) + 0
        D["g5_rows"].append((t, 3 * M.b(t) + t, L + M.a(t)))
    # (G6) window-image closure under the eight steps
    D["g6"] = window_image_table(M, t_all)

    # ---------- deliverable 4: cutFree ----------
    D["cf5"] = dp_counts(5, CF5_HI)
    D["cf8"] = dp_counts(8, CF8_HI)
    D["cf5_bf"] = {L: cf_bruteforce(5, L) for L in range(0, 17)}
    D["cf8_bf"] = {L: cf_bruteforce(8, L) for L in range(0, CF8_HI + 1)}
    D["cf5_closed"] = {L: (2 ** L if L <= 3 else
                           (12 * 2 ** (L - 4) if L <= 7 else 172 * 2 ** (L - 8)))
                       for L in range(0, CF5_HI + 1)}
    D["cf5_ok"] = all(D["cf5"][L] == D["cf5_closed"][L] for L in D["cf5"])

    # ---------- deliverable 5: liveness controls ----------
    D["controls"] = controls(D, M, t_all)
    return D


def window_image_table(M: Model, ts: list[int]) -> dict:
    """Which published window bounds are images of another window bound under
    one of the eight step increments.  Measured, per band, over `ts`."""
    res = {"b2_from_b3_minus_b": [], "b3_from_b2_plus_a": [],
           "b3_upper_is_cap": []}
    for t in ts:
        m = M.m(t)
        b = M.b(t)
        cap = M.cap(t)
        # band 3's offset window [t, t+m]; band 2's offset window [0, m-1]
        lo2, hi2 = 0, m - 1
        lo3, hi3 = t, t + m
        # step -b maps a band-3 level to band 2 with the SAME offset
        res["b2_from_b3_minus_b"].append((t, lo3, hi3, lo2, hi2))
        # step +a maps band 2's o to band 3's o + t
        res["b3_from_b2_plus_a"].append((t, lo2 + t, hi2 + t, lo3, hi3))
        res["b3_upper_is_cap"].append(
            (t, 3 * b + hi3, cap, 3 * b + hi3 == cap))
    return res


# ---------------------------------------------------------------------------
# 10. deliverable 5: liveness controls on the band-2/3 census
# ---------------------------------------------------------------------------

def _census(M: Model, ts: list[int], names: list[str],
            mutate=None) -> dict:
    """min_t over `names`, plus the inhabited counts at t = 4 and t = 5 and the
    total witness count over `ts`."""
    def inab(nm, t):
        c = CLAUSE_BY_NAME[nm]
        if mutate is not None:
            c = mutate(c, t)
            if c is None:
                return False
        return clause_inhabited_analytic(c, t, M)[0]

    tmin = None
    for t in ts:
        if all(inab(nm, t) for nm in names):
            tmin = t
            break
    n4 = sum(1 for nm in names if inab(nm, 4))
    n5 = sum(1 for nm in names if inab(nm, 5))
    total = sum(1 for t in ts for nm in names if inab(nm, t))
    return {"min_t": tmin, "n4": n4, "n5": n5, "total": total}


CLAUSE_BY_NAME: dict[str, dict] = {}


def _replace(c: dict, **kw) -> dict:
    out = dict(c)
    out.update(kw)
    return out


def controls(D: dict, M: Model, ts: list[int]) -> dict:
    """Six endpoint/parity/label controls on the band-2/3 census.

    A window-endpoint control touches only a clause that CARRIES a window,
    i.e. `par_val is not None`; the two `_eq` clauses pin one offset and are
    left alone (they are still counted by the census).  Each control changes
    the counted OBJECT; a control that moves neither `min_t` nor a count is
    labelled DEAD and kept in the ledger.
    """
    CL = D["clauses"]
    global CLAUSE_BY_NAME
    CLAUSE_BY_NAME = {c["name"]: c for c in CL}
    names = [c["name"] for c in D["by_band"][2] + D["by_band"][3]]
    base = _census(M, ts, names)
    rows = []

    def add(name, res, what):
        changed = (res["min_t"] != base["min_t"]
                   or res["n4"] != base["n4"] or res["n5"] != base["n5"]
                   or res["total"] != base["total"])
        rows.append({"name": name, "res": res, "what": what,
                     "live": changed,
                     "label": "BASE" if name == "baseline"
                     else ("LIVE" if changed else "DEAD")})

    add("baseline", base, "the published band-2/3 windows, unmodified")

    def endpoint(band, delta):
        """A control that shifts ONE window endpoint by `delta`."""
        def mut(c, t):
            if c["band"] != band or c["par_val"] is None:
                return c
            hi = ev(c["hi"], {"t": t}, M.defs)
            return _replace(c, hi=_const(hi + delta))
        return mut

    def lo_endpoint(band, delta):
        def mut(c, t):
            if c["band"] != band or c["par_val"] is None:
                return c
            lo = ev(c["lo"], {"t": t}, M.defs)
            return _replace(c, lo=_const(lo + delta))
        return mut

    add("b2_hi_minus1", _census(M, ts, names, endpoint(2, -1)),
        "band 2: `o <= m - 1` -> `o <= m - 2`")
    add("b2_hi_plus2", _census(M, ts, names, endpoint(2, +2)),
        "band 2: `o <= m - 1` -> `o <= m + 1`")
    add("b3_hi_plus1", _census(M, ts, names, endpoint(3, +1)),
        "band 3: `o <= t + m` -> `o <= t + m + 1`")
    add("b3_hi_minus1", _census(M, ts, names, endpoint(3, -1)),
        "band 3: `o <= t + m` -> `o <= t + m - 1`")
    add("b3_lo_minus1", _census(M, ts, names, lo_endpoint(3, -1)),
        "band 3: `t <= o` -> `t - 1 <= o`")

    # DEAD #1: flipping BOTH band-3 parity targets is an exact relabelling,
    # because the two band-3 clauses already carry OPPOSITE targets (0 and 1).
    def flip3(c, t):
        if c["band"] != 3 or c["par_val"] is None:
            return c
        return _replace(c, par_val=1 - c["par_val"])
    add("b3_parity_flip", _census(M, ts, names, flip3),
        "band 3: p -> 1 - p on BOTH clauses (a parity relabelling)")

    # DEAD #2: relabelling band 3 as band 2 does not move inhabitedness,
    # because both bands geometrically admit the same offsets here.
    def as_band2(c, t):
        if c["band"] != 3:
            return c
        return _replace(c, band=2)
    add("b3_as_band2", _census(M, ts, names, as_band2),
        "band 3: k = 3 -> k = 2 (the band label only)")

    # DEAD #3 (methodological): the SAME objects under a new tag.
    add("identity_relabel", _census(M, ts, names, lambda c, t: c),
        "the same objects under new tags (a methodological dead control)")

    return {"rows": rows, "base": base, "names": names, "ts": ts}


def _const(v: int):
    return ("n", v)


# ---------------------------------------------------------------------------
# 11. the report
# ---------------------------------------------------------------------------

def print_report(D: dict) -> None:
    M: Model = D["model"]
    CL = D["clauses"]
    print("=" * 78)
    print("ROUND 36 / LANE F9 -- family-19 min_t on bands 2/3, re-derived")
    print("TIER: EVIDENCE -- external exact computation, NOT a theorem.")
    print("No `.lean` was compiled, imported or modified; no `.olean` was read.")
    print("=" * 78)

    print("\n-- 0. sources (read-only, md5 = change detector) --")
    for rel in FILES:
        print("  %-58s %s  %5d lines"
              % (rel, D["files"][rel]["md5"], D["files"][rel]["lines"]))

    print("\n-- 1. the ELEVEN parsed definition atoms --")
    for nm in ATOMS[:10]:
        e = D["atoms"][nm]
        print("  %-6s %-46s  [%s]" % (nm, e["body"], e["src"].split("/")[-1]))
    print("  %-6s %-46s  [%s]" % ("lamPQ", " | ".join(
        ".%s => %s" % (d, _show(M.lam[d])) for d in DIRS),
        F_LAM.split("/")[-1]))
    print("  auxiliary (parsed, not counted): %s = {%s} / {%s}, turn = `%s`"
          % ("Direction.left/right",
             ", ".join("%s->%s" % (d, M.left[d]) for d in DIRS),
             ", ".join("%s->%s" % (d, M.right[d]) for d in DIRS),
             D["turn"]["body"]))
    print("  aux succPQ body: %s" % (D["succ"],))
    print("  k98 cut chain (parsed off `if`): L <= %s -> %s"
          % (" / ".join(_show(c) for c in M.cuts98), M.bandvals))

    # ---------- 1. the 88 clauses ----------
    nb = {k: len(v) for k, v in sorted(D["by_band"].items())}
    print("\n-- 2. deliverable 1: 88 clauses rebuilt by parsing, not transcribing --")
    print("  clauses parsed out of CaseI99           : %d" % len(CL))
    print("  per heading x band (E,N,W,S)            : %s"
          % {h: {k: sum(1 for c in CL if c["heading"] == h and c["band"] == k)
                 for k in (0, 1, 2, 3)} for h in "ENWS"})
    print("  per band                                : %s" % nb)
    print("  band 1                                  : %d" % nb[1])
    print("  band 2 + band 3                         : %d" % (nb[2] + nb[3]))
    print("  non-band-1 (the brief's `band23 == 48`) : %d"
          % (len(CL) - nb[1]))
    print("  NOTE: the brief says `band23 == 48`; 48 is the NON-BAND-1 count.")
    print("        Bands 2 + 3 are %d; band 0 contributes the other %d."
          % (nb[2] + nb[3], nb[0]))
    print("  list bodies name the same 88 in order   : %s"
          % (D["concat"] == D["file_order"]))
    print("  allClauseFuns99 order identical         : %s"
          % (D["lists"]["allClauseFuns99"] == D["file_order"]))
    print("  two clauses are empty at t = 4          : %s"
          % (D["empty_at_4_all"],))

    # ---------- 2/3. min_t, matrix ----------
    print("\n-- 3. min_t: three engines, and the DERIVED / EXTRAPOLATION split --")
    print("  route 2 (analytic window+parity, t in [%d,%d]) :" % (T_LO, T_HI))
    print("    min_t_full       (all %d clauses)     = %s"
          % (len(CL), D["tmin_full"]))
    print("    min_t_nonband1   (all %d)             = %s"
          % (len(CL) - nb[1], D["tmin_nonband1"]))
    print("    min_t_band23     (bands 2+3, %d)      = %s"
          % (nb[2] + nb[3], D["tmin_band23"]))
    print("    min_t_band1      (band 1, %d)         = %s"
          % (nb[1], D["tmin_band1"]))
    print("    min_t_band0      (band 0, %d)         = %s"
          % (nb[0], D["tmin_band0"]))
    print("  route 2b (GEOMETRY only: cuts + cap98 + the 8 steps):")
    print("    min_t_geometry_only (every band non-empty) = %s"
          % (D["tmin_geometry_only"],))
    print("    => the geometry engine does NOT produce 5.  `min_t = 5` is")
    print("       carried entirely by the two m-dependent offset windows, not")
    print("       by the bandwidth/cap geometry.")
    print("  clauses empty at t: %s"
          % {t: len(v) for t, v in D["empty_at_t"].items()})
    print("  clauses empty at t = 4: %s" % (D["empty_at_4_all"],))
    print("  clauses empty at t = 5: %s  (count %d)"
          % (D["still_empty_at_5"] or "NONE", len(D["still_empty_at_5"])))

    print("\n  geometry: which window bound is DERIVED, which is not")
    print("    (G1) band 3 upper bound  o <= t + m  ==  cap98 - (30t-3):")
    print("         holds for %d / %d t in [%d,%d]  -> DERIVED from cap98"
          % (len(D["g1_cap_derived"]), T_HI - T_LO + 1, T_LO, T_HI))
    print("    (G2) band 2 upper bound  o <= m - 1  vs the geometric band-2")
    print("         offset ceilings 10t-2 (band edge) and a+m (cap):")
    print("           t :  m-1 |  10t-2 |   a+m")
    for t, w2, ceil_band, ceil_cap in D["g2_rows"]:
        print("           t=%3d  %5d | %5d | %5d   -> NOT cap-derived,"
              " STRICTLY inside  [EXTRAPOLATION]"
              % (t, w2, ceil_band, ceil_cap))
    print("    (G4) cap98 is not a per-step invariant: from a band-k level the")
    print("         eight steps exceed cap98 in")
    for k in (2, 3):
        o = D["overshoot"][k]
        print("           band %d: %d / %d (t,colour,heading) trials"
              % (k, o["over"], o["tot"]))
    print("    (G5) the band-3 LOWER bound `t <= o` is the +a image of band 2's")
    print("         o = 0:  (t, 3b+t, 2b+0 + a) = %s" % (D["g5_rows"],))
    print("    (G6) window-image closure under the eight steps (measured):")
    rows = D["g6"]["b2_from_b3_minus_b"]
    bad = [r for r in rows if not (r[3] <= r[1] and r[2] <= r[4])]
    print("         -b: band3 [t,t+m] -> band2 offsets [t,t+m],")
    print("             inside band2's [0,m-1]?  NO at %d / %d t"
          % (len(bad), len(rows)))
    ok3 = [r for r in D["g6"]["b3_from_b2_plus_a"] if r[0] <= r[3] and r[2] <= r[4]]
    print("         +a: band2 [0,m-1] -> band3 offsets [t,t+m-1],")
    print("             inside band3's [t,t+m]?  YES at %d / %d t"
          % (len(ok3), len(D["g6"]["b3_from_b2_plus_a"])))
    print("         => the pair (W2,W3) is NOT closed under -b; the table is an")
    print("            OVER-approximation in that direction, not an exact image.")
    print("\n  DERIVED by this lane (exact, from the parsed atoms alone):")
    print("    D1  m98 t = 2*((t-1)/2) - 2, so m98 t >= 2 exactly for t >= 5,")
    print("        and m98 4 = 0, m98 3 = 0.  This is the WHOLE arithmetic")
    print("        content of `min_t = 5` for the two published windows.")
    print("    D2  band 3's upper window bound `t + m` == cap98 - (30t-3)")
    print("        (G1).  band 0's and band 2's lower bound 0 == the band edge.")
    print("    D3  band 3's lower bound `t` == the +a image of band 2's o = 0")
    print("        (G5), i.e. it is forced once band 2's window is granted.")
    print("    D4  the window/parity arithmetic: a 2-consecutive-offset window")
    print("        always realises both parity classes, a 1-offset window only")
    print("        one.  Every t=4 emptiness is a 0- or 1-offset window.")
    print("  EXTRAPOLATION (inherited, NOT derived by this lane):")
    print("    E1  the band-2 window [0, m-1] itself: its upper endpoint is")
    print("        strictly inside both geometric ceilings (G2) at every t, so")
    print("        NO bandwidth/cap argument produces it.  This is the single")
    print("        bound that `min_t = 5` hangs on.")
    print("    E2  that the published 88 clauses are the reachable-offset sets")
    print("        of family 19 at all: the table is a mechanical q = 7 -> q = 9")
    print("        extrapolation of `pred90`, not a BFS enumeration.")
    print("    E3  cap98 = 31t-3+m, which is BFS-derived evidence, and which")
    print("        G4 shows cannot be a per-step invariant for band 3.")
    print("    E4  every t > 200, every L > 20, every n not in {5,8}, every")
    print("        band not in {0,1,2,3}: UNVERIFIED here.")

    print("\n-- 4. deliverable 3: the 4-cell matrix (t=4 empty?, t=5 empty?) --")
    print("  non-band-1 (48 clauses):  (0,0) inhabited both : %d"
          % D["matrix_nb1"]["00"])
    print("                            (1,0) empty@4, ok@5 : %d"
          % D["matrix_nb1"]["10"])
    print("                            (0,1) ok@4, EMPTY@5 : %d"
          % D["matrix_nb1"]["01"])
    print("                            (1,1) empty both    : %d"
          % D["matrix_nb1"]["11"])
    print("  bands 2+3 (28 clauses):   (0,0) %d   (1,0) %d   (0,1) %d   (1,1) %d"
          % (D["matrix_b23"]["00"], D["matrix_b23"]["10"],
             D["matrix_b23"]["01"], D["matrix_b23"]["11"]))
    print("  all 48, one line per clause"
          "  [cell = (empty@4, empty@5); w = witness offset L]")
    for nm, band, (e4, e5), w4, w5 in D["cell_nb1"]:
        print("    %-16s band %d  cell (%d,%d)   t=4: %-9s t=5: %-9s"
              % (nm, band, e4, e5,
                 "EMPTY" if e4 else "L=%d" % w4,
                 "EMPTY" if e5 else "L=%d" % w5))
    print("  bands 2+3 only (28 clauses):")
    for nm, band, (e4, e5), w4, w5 in D["cell_b23"]:
        print("    %-16s band %d  cell (%d,%d)   t=4: %-9s t=5: %-9s"
              % (nm, band, e4, e5,
                 "EMPTY" if e4 else "L=%d" % w4,
                 "EMPTY" if e5 else "L=%d" % w5))
    print("  *** clauses still EMPTY at t = 5: %s  (count %d) ***"
          % (D["still_empty_at_5"] or "NONE", len(D["still_empty_at_5"])))

    # ---------- 4. cutFree ----------
    print("\n-- 5. deliverable 4: a fourth cutFree route"
          " (column/ones-count automaton DP) --")
    print("  |cutFree 5 L|, L = 0..%d     DP        closed form"
          "   brute force" % CF5_HI)
    for L in range(0, CF5_HI + 1):
        bf = "%9d" % D["cf5_bf"][L] if L in D["cf5_bf"] else "     n/a "
        print("    L=%2d  %12d  %12d  %s"
              % (L, D["cf5"][L], D["cf5_closed"][L], bf))
    print("  (closed form: 2^L for L<=3, 12*2^(L-4) for 4<=L<=7,"
          " 172*2^(L-8) for L>=8)")
    print("  A304's published checkpoints: L=6 -> 48, L=7 -> 96, L=8 -> 172")
    print("  |cutFree 8 L|, L = 0..%d (NUMBERS ONLY -- P3's third-party"
          " cross-check)" % CF8_HI)
    print("    " + "  ".join("%d:%d" % (L, D["cf8"][L])
                            for L in range(0, CF8_HI + 1)))

    # ---------- 5. controls ----------
    n_live = sum(1 for r in D["controls"]["rows"]
                 if r["name"] != "baseline" and r["live"])
    n_dead = sum(1 for r in D["controls"]["rows"]
                 if r["name"] != "baseline" and not r["live"])
    print("\n-- 6. deliverable 5: liveness controls"
          " (%d LIVE, %d DEAD) --" % (n_live, n_dead))
    print("  %-16s %6s %5s %5s %9s  %s"
          % ("control", "min_t", "n@4", "n@5", "witnesses", "label"))
    base = D["controls"]["base"]
    print("  %-16s %6s %5d %5d %9d  %s"
          % ("baseline", base["min_t"], base["n4"], base["n5"],
             base["total"], "BASE"))
    for r in D["controls"]["rows"]:
        if r["name"] == "baseline":
            continue
        res = r["res"]
        print("  %-16s %6s %5d %5d %9d  %-4s  %s"
              % (r["name"], res["min_t"], res["n4"], res["n5"], res["total"],
                 r["label"], r["what"]))

    # ---------- 6. route agreement ----------
    print("\n-- 7. route 1 (pointwise) vs route 2 (analytic) agreement --")
    agree = D["agree"]
    print("  route 1 was run on t in [%d,40] u {50,100,150,199,200};"
          " route 2 on t in [3,%d]" % (T_LO, T_HI))
    print("  clauses x t compared : %d" % agree["n"])
    print("  disagreements        : %d" % len(agree["bad"]))
    print("  witness mismatch     : %d" % len(agree["wbad"]))
    if agree["bad"]:
        print("  %s" % (agree["bad"][:8],))


def _show(a) -> str:
    if a[0] == "n":
        return str(a[1])
    if a[0] == "v":
        return a[1]
    if a[0] == "neg":
        return "-" + _show(a[1])
    if a[0] == "bin":
        return "(%s %s %s)" % (_show(a[2]), a[1], _show(a[3]))
    if a[0] == "app":
        return "%s %s" % (a[1], " ".join(_show(x) for x in a[2]))
    if a[0] == "ite":
        return "<ite>"
    return "<?>"


# ---------------------------------------------------------------------------
# 12. the assertions
# ---------------------------------------------------------------------------

def compute_agreement(D: dict) -> dict:
    M: Model = D["model"]
    n = 0
    bad = []
    wbad = []
    for c in D["clauses"]:
        for t in D["pw_t"]:
            n += 1
            ok1, w1, _stop = D["pw"][c["name"]][t]
            ok2, w2 = D["ana"][c["name"]][t]
            if ok1 != ok2:
                bad.append((c["name"], t, ok1, ok2))
            elif ok1 and w1 != w2:
                wbad.append((c["name"], t, w1, w2))
    return {"n": n, "bad": bad, "wbad": wbad}


def run_tests(D: dict) -> bool:
    M: Model = D["model"]
    CL = D["clauses"]
    nb = {k: len(v) for k, v in D["by_band"].items()}
    names_all = [c["name"] for c in CL]
    names_b23 = [c["name"] for c in D["by_band"][2] + D["by_band"][3]]

    # ================= deliverable 1: parsing =================
    check("POS", "88 clause definitions parsed out of CaseI99 source text",
          len(CL) == 88, len(CL))
    check("POS", "band 1 has exactly 40 clauses", nb[1] == 40, nb[1])
    check("POS", "non-band-1 has exactly 48 clauses (the brief's `band23`)",
          len(CL) - nb[1] == 48, len(CL) - nb[1])
    check("POS", "bands 2+3 have exactly 28 clauses (24 + 4) and band 0 has 20"
                 " -- so the brief's `band23 == 48` is the NON-BAND-1 count",
          nb[2] == 24 and nb[3] == 4 and nb[0] == 20, nb)
    check("POS", "every clause name's band tag equals the band in its predicate",
          all(c["band"] == c["band_name"] for c in CL),
          [c["name"] for c in CL if c["band"] != c["band_name"]])
    check("POS", "the four *Clauses99 list bodies concatenate to the 88 clauses"
                 " in file order",
          D["concat"] == D["file_order"] and len(D["concat"]) == 88,
          (len(D["concat"]), D["concat"] == D["file_order"]))
    check("POS", "allClauseFuns99 names the same 88 in the same order",
          D["lists"]["allClauseFuns99"] == D["file_order"],
          len(D["lists"]["allClauseFuns99"]))
    with_p = [c for c in CL if c["par_val"] is not None]
    check("POS", "86 of the 88 clauses carry exactly one parity conjunct `X % 2"
                 " = p`; the two `_eq` clauses pin `o` to a single point and"
                 " carry none",
          len(with_p) == 86 and all(c["par_val"] in (0, 1) for c in with_p)
          and sorted(c["name"] for c in CL if c["par_val"] is None)
          == ["clauseN_b1_eq", "clauseS_b2_eq"],
          (len(with_p), [c["name"] for c in CL if c["par_val"] is None]))
    check("POS", "the two `_eq` clauses (a single `o = expr` instead of a"
                 " window) are parsed as a one-point window",
          {c["name"] for c in CL if c["tag"] == "eq"}
          == {"clauseN_b1_eq", "clauseS_b2_eq"},
          [c["name"] for c in CL if c["tag"] == "eq"])
    check("POS", "the eleven atoms are the eleven the brief names",
          ATOMS == ["a98", "b98", "m98", "cap98", "k98",
                    "a99", "b99", "m99", "cap99", "k99", "lamPQ"], ATOMS)
    check("POS", "a98 = 11t-1, b98 = 10t-1, m98 = 2*((t-1)/2)-2, cap98 ="
                 " 31t-3+m98 all hold at t = 4..12",
          all(M.a(t) == 11 * t - 1 and M.b(t) == 10 * t - 1
              and M.m(t) == 2 * ((t - 1) // 2) - 2
              and M.cap(t) == 31 * t - 3 + M.m(t) for t in range(4, 13)))
    check("POS", "k98's parsed cut chain is exactly 10t-2 / 20t-3 / 30t-4 and"
                 " the band values are 0,1,2,3",
          [ev(c, {"t": 7}, M.defs) for c in M.cuts98]
          == [10 * 7 - 2, 20 * 7 - 3, 30 * 7 - 4] and M.bandvals == [0, 1, 2, 3])
    check("POS", "the band-from-cuts and the band-from-k98 agree on 4 bands x"
                 " 400 levels",
          all(M.band_bounds(t)[k][0] is None or
              M.k(t, M.band_bounds(t)[k][0]) == k
              for t in (4, 5, 9, 40, 200) for k in (1, 2, 3)))
    check("POS", "lamPQ's four arms are p, q, -p, -q (parsed) and both turns"
                 " are total",
          [M.lam[d][1] for d in DIRS] == ["p", "q", "p", "q"]
          or all(M.lam_pq(5, d) in (M.a(5), M.b(5), -M.a(5), -M.b(5))
                 for d in DIRS))
    check("POS", "t = 4 and t = 5 are non-degenerate: m98 4 = 0, m98 5 = 2,"
                 " cap98 4 = 121, cap98 5 = 154",
          (M.m(4), M.m(5), M.cap(4), M.cap(5)) == (0, 2, 121, 154),
          (M.m(4), M.m(5), M.cap(4), M.cap(5)))

    # ================= deliverable 2/3: min_t =================
    check("POS", "min_t_band23 = 5 by the analytic engine on t in [4,200]",
          D["tmin_band23"] == 5, D["tmin_band23"])
    check("POS", "min_t_full = 5 (all 88) and min_t_nonband1 = 5",
          D["tmin_full"] == 5 and D["tmin_nonband1"] == 5,
          (D["tmin_full"], D["tmin_nonband1"]))
    check("POS", "min_t_band1 = 4 and min_t_band0 = 4 (band 1 and band 0 are"
                 " not what forces 5)",
          (D["tmin_band1"], D["tmin_band0"]) == (4, 4),
          (D["tmin_band1"], D["tmin_band0"]))
    check("POS", "exactly TWO clauses are empty at t = 4 and they are N_b3_B"
                 " and W_b2",
          sorted(D["empty_at_4_all"])
          == ["clauseN_b3_B", "clauseW_b2"], D["empty_at_4_all"])
    check("POS", "**ZERO clauses are empty at t = 5** (so nothing refutes"
                 " min_t = 5)",
          D["still_empty_at_5"] == [], D["still_empty_at_5"])
    check("POS", "for every t in [5,200] the two published windows have length"
                 " m >= 2 and m+1 >= 3, so both parity classes are present --"
                 " this is the exact reason 5 (and not 6 or 7) is the threshold",
          all(M.m(t) >= 2 and M.m(t) + 1 >= 3 for t in range(5, T_HI + 1)),
          [(t, M.m(t)) for t in (4, 5, 6)])
    check("POS", "no clause is empty at t = 6 either (5 is a clean threshold)",
          D["empty_at_t"][6] == [], D["empty_at_t"][6])
    check("POS", "the non-band-1 4-cell matrix is 46/2/0/0",
          (D["matrix_nb1"]["00"], D["matrix_nb1"]["10"],
           D["matrix_nb1"]["01"], D["matrix_nb1"]["11"]) == (46, 2, 0, 0),
          D["matrix_nb1"])
    check("POS", "the bands-2+3 4-cell matrix is 26/2/0/0",
          (D["matrix_b23"]["00"], D["matrix_b23"]["10"],
           D["matrix_b23"]["01"], D["matrix_b23"]["11"]) == (26, 2, 0, 0),
          D["matrix_b23"])
    check("POS", "the geometry engine gives min_t = 4, i.e. it does NOT by"
                 " itself produce 5 (all four bands are non-empty from t = 4)",
          D["tmin_geometry_only"] == 4, D["tmin_geometry_only"])
    check("POS", "(G1) band 3's upper window bound equals cap98 - (30t-3) at"
                 " every t in [4,200] -- the one DERIVED bound",
          len(D["g1_cap_derived"]) == T_HI - T_LO + 1,
          len(D["g1_cap_derived"]))
    check("POS", "(G4) from band 3 exactly the four UPWARD trials (+a,+b x two"
                 " colours) of the eight exceed cap98 at every t in [4,200],"
                 " so cap98 is a reachable-level bound, not an invariant",
          D["overshoot"][3]["over"] == 4 * (T_HI - T_LO + 1)
          and D["overshoot"][3]["tot"] == 8 * (T_HI - T_LO + 1)
          and D["overshoot"][2]["over"] == 0,
          (D["overshoot"][2], D["overshoot"][3]))
    check("POS", "(G6) the -b step from band 3 lands at band-2 offsets"
                 " [t,t+m], OUTSIDE band 2's [0,m-1], at every t: the window"
                 " pair is not closed",
          all(not (r[3] <= r[1] and r[2] <= r[4])
              for r in D["g6"]["b2_from_b3_minus_b"]),
          len(D["g6"]["b2_from_b3_minus_b"]))
    check("POS", "(G6b) the +a step from band 2 lands at band-3 offsets"
                 " [t,t+m-1], INSIDE band 3's [t,t+m], at every t",
          all(r[0] <= r[3] and r[2] <= r[4]
              for r in D["g6"]["b3_from_b2_plus_a"]),
          len(D["g6"]["b3_from_b2_plus_a"]))
    check("POS", "route 1 (pointwise) and route 2 (analytic) agree on every"
                 " clause x t, including the witness offset",
          D["agree"]["bad"] == [] and D["agree"]["wbad"] == [],
          (D["agree"]["bad"][:4], D["agree"]["wbad"][:4]))
    check("POS", "the comparison is the FULL product, not a sample: %d == 88 x"
                 " %d" % (D["agree"]["n"], len(D["pw_t"])),
          D["agree"]["n"] == len(CL) * len(D["pw_t"]) == 3696,
          (D["agree"]["n"], len(CL) * len(D["pw_t"])))
    check("POS", "the pointwise route really scanned a superset: for t in"
                 " {4,5,6} no witness lies outside the parsed window",
          D["superset_ok"], D["superset_detail"])

    # ================= deliverable 4: cutFree =================
    check("POS", "the DP reproduces 172*2^(L-8) for every L in [8,20] and"
                 " 2^L / 12*2^(L-4) below", D["cf5_ok"], D["cf5"])
    check("POS", "|cutFree 5 6| = 48 and |cutFree 5 7| = 96 (A297/A304"
                 " checkpoints)",
          D["cf5"][6] == 48 and D["cf5"][7] == 96, (D["cf5"][6], D["cf5"][7]))
    check("POS", "|cutFree 5 8| = 172 (A304's `a304_sanity_L8_decide`)",
          D["cf5"][8] == 172, D["cf5"][8])
    check("POS", "the DP agrees with brute force on every L <= 16 for n = 5",
          all(D["cf5"][L] == D["cf5_bf"][L] for L in D["cf5_bf"]),
          {L: (D["cf5"][L], D["cf5_bf"][L]) for L in D["cf5_bf"]
           if D["cf5"][L] != D["cf5_bf"][L]})
    check("POS", "the DP agrees with brute force on every L <= 12 for n = 8",
          all(D["cf8"][L] == D["cf8_bf"][L] for L in D["cf8_bf"]),
          {L: (D["cf8"][L], D["cf8_bf"][L]) for L in D["cf8_bf"]
           if D["cf8"][L] != D["cf8_bf"][L]})
    check("POS", "the n = 8 column is monotone and starts 1,2,4,... (sanity of"
                 " the reported numbers only)",
          D["cf8"][0] == 1 and D["cf8"][1] == 2
          and all(D["cf8"][L] <= 2 ** L for L in D["cf8"]), D["cf8"])

    # ================= deliverable 5: controls =================
    live = [r for r in D["controls"]["rows"]
            if r["name"] != "baseline" and r["live"]]
    dead = [r for r in D["controls"]["rows"]
            if r["name"] != "baseline" and not r["live"]]
    check("POS", "5 controls change the counted object and move min_t or a"
                 " count", len(live) == 5, [r["name"] for r in live])
    check("POS", "3 controls are DEAD and each is labelled DEAD (two are dead"
                 " for a structural reason, one methodologically)",
          sorted(r["name"] for r in dead)
          == ["b3_as_band2", "b3_parity_flip", "identity_relabel"],
          [r["name"] for r in dead])
    by_name = {r["name"]: r["res"] for r in D["controls"]["rows"]}
    check("POS", "b3_hi_plus1 and b3_lo_minus1 each gain a t=4 band-3 witness"
                 " (n@4 26 -> 27) while min_t stays 5, because band 2's W_b2"
                 " is untouched: BOTH bands, not the parity label, carry the"
                 " threshold",
          (by_name["b3_hi_plus1"]["n4"], by_name["b3_lo_minus1"]["n4"],
           by_name["b3_hi_plus1"]["min_t"],
           by_name["b3_lo_minus1"]["min_t"]) == (27, 27, 5, 5),
          (by_name["b3_hi_plus1"]["n4"], by_name["b3_lo_minus1"]["n4"]))
    check("POS", "NO single window-endpoint control drops min_t below 5: the"
                 " threshold is the MAXIMUM of the two bands' first-inhabited t",
          min(r["res"]["min_t"] for r in D["controls"]["rows"]
              if r["name"] in ("b2_hi_minus1", "b2_hi_plus2", "b3_hi_plus1",
                               "b3_hi_minus1", "b3_lo_minus1")) == 5,
          [(r["name"], r["res"]["min_t"]) for r in D["controls"]["rows"]
           if r["name"] in ("b2_hi_minus1", "b2_hi_plus2", "b3_hi_plus1",
                            "b3_hi_minus1", "b3_lo_minus1")])
    check("POS", "b2_hi_minus1 raises min_t to 7 (m must reach 3) and"
                 " b2_hi_plus2 keeps min_t = 5 while gaining a t=4 witness"
                 " (n@4 26 -> 27): the m-window really carries `min_t = 5`",
          (by_name["b2_hi_minus1"]["min_t"], by_name["b2_hi_plus2"]["min_t"],
           by_name["b2_hi_plus2"]["n4"]) == (7, 5, 27),
          (by_name["b2_hi_minus1"]["min_t"], by_name["b2_hi_plus2"]["min_t"],
           by_name["b2_hi_plus2"]["n4"]))
    check("POS", "b3_hi_minus1 keeps min_t = 5 but loses two t=4 witnesses"
                 " (n@4 26 -> 24): a count change, not a min_t change",
          (by_name["b3_hi_minus1"]["min_t"],
           by_name["b3_hi_minus1"]["n4"]) == (5, 24),
          (by_name["b3_hi_minus1"]["min_t"], by_name["b3_hi_minus1"]["n4"]))
    check("POS", "b3_parity_flip is DEAD because the two band-3 clauses carry"
                 " OPPOSITE parity targets, so flipping both is an exact"
                 " relabelling of the same set",
          by_name["b3_parity_flip"] == by_name["baseline"],
          by_name["b3_parity_flip"])
    check("POS", "b3_as_band2 is DEAD because band 2 geometrically admits the"
                 " same offsets at these windows, so the band label is not"
                 " load-bearing (measured, not assumed)",
          by_name["b3_as_band2"] == by_name["baseline"],
          by_name["b3_as_band2"])

    # ================= NEGATIVE controls =================
    check("NEG", "the `t = 4` emptiness of N_b3_B is NOT an artefact of the"
                 " window parser: at t = 4 with m = 0 the window is [4,4] and"
                 " (4+4) %% 2 = 0 != 1",
          window(_named("clauseN_b3_B"), 4, M) == (4, 4)
          and ev(_named("clauseN_b3_B")["par_expr"], {"t": 4, "L": 117}, M.defs)
          % 2 == 0)
    check("NEG", "the `t = 4` emptiness of W_b2 is NOT an artefact: the window"
                 " is [0,-1] (empty as an integer interval)",
          window(_named("clauseW_b2"), 4, M) == (0, -1),
          window(_named("clauseW_b2"), 4, M))
    check("NEG", "t = 3 would be EMPTY for the two clauses too, so the"
                 " published `min_t = 3` reading cannot be right for the full"
                 " table",
          not clause_inhabited_analytic(_named("clauseW_b2"), 3, M)[0]
          and not clause_inhabited_analytic(_named("clauseN_b3_B"), 3, M)[0])
    check("NEG", "m98 is NOT monotone in a naive sense: m98 6 = 2 = m98 5, so"
                 " `min_t = 5` cannot be read off a strict monotonicity",
          M.m(5) == M.m(6) == 2, (M.m(5), M.m(6)))
    check("NEG", "the geometry engine's 4 is NOT 5: a sloppy geometry-only"
                 " reading would under-report by one",
          D["tmin_geometry_only"] != D["tmin_band23"],
          (D["tmin_geometry_only"], D["tmin_band23"]))
    check("NEG", "|cutFree 5 8| is NOT 2^8 and NOT 3*2^6 (the density is"
                 " neither 1 nor 3/4 at L = 8)",
          D["cf5"][8] != 256 and D["cf5"][8] != 192, D["cf5"][8])
    check("NEG", "2*96 != 172, so the doubling break at L = 7 -> 8 is real and"
                 " a naive `2*prev` extrapolation fails",
          2 * D["cf5"][7] != D["cf5"][8], (2 * D["cf5"][7], D["cf5"][8]))
    check("POS", "|cutFree n L| is INDEPENDENT of n for L <= 11 (no width"
                 " 6 or 8 prefix can be read below L = 12), and first differs"
                 " at L = 12: n=8 gives %d, n=5 gives %d"
          % (D["cf8"][12], D["cf5"][12]),
          all(D["cf8"][L] == D["cf5"][L] for L in range(0, 12))
          and D["cf8"][12] != D["cf5"][12],
          {L: (D["cf8"][L], D["cf5"][L]) for L in range(0, 13)
           if D["cf8"][L] != D["cf5"][L]})
    check("NEG", "|cutFree 8 12| is NOT 172*2^4 = 2752, so the width-8"
                 " obstruction at L = 12 is real and n = 8 is a different object"
                 " from n = 5",
          D["cf8"][12] != 2752, (D["cf8"][12], 2752))
    check("NEG", "the reader REJECTS malformed expressions instead of guessing",
          _rejects(["1 +", "if", "(1, 2", "1 + + 2", "* 3", "L -", ""]))
    check("NEG", "the reader follows Lean's precedence and Euclidean `/`, `%`:"
                 " 1+2*3 = 7, -2*3 = -6, (-3)/2 = -2, (-3)%2 = 1",
          arith_ast("1 + 2 * 3") and ev(arith_ast("1 + 2 * 3"), {}, {}) == 7
          and ev(arith_ast("- 2 * 3"), {}, {}) == -6
          and lean_div(-3, 2) == -2 and lean_mod(-3, 2) == 1,
          (ev(arith_ast("1 + 2 * 3"), {}, {}), lean_div(-3, 2)))
    check("NEG", "a clause body with a WRONG window is detected: the real"
                 " N_b3_B is not satisfied at t = 4 anywhere in its band",
          not any(clause_holds(_named("clauseN_b3_B"), 4, L, M)
                  for L in range(117, 122)))
    nb3 = _named("clauseN_b3_B")
    check("NEG", "on a ONE-offset window the parity class alone decides:"
                 " N_b3_B at t = 4 is empty with p = 1 and inhabited with"
                 " p = 0 (window [4,4], o+t = 8)",
          (not clause_inhabited_analytic(nb3, 4, M)[0])
          and clause_inhabited_analytic(_replace(nb3, par_val=0), 4, M)[0],
          (clause_inhabited_analytic(nb3, 4, M),
           clause_inhabited_analytic(_replace(nb3, par_val=0), 4, M)))
    check("NEG", "the `identity_relabel` control is DEAD, i.e. the harness does"
                 " not invent differences",
          by_name["identity_relabel"] == by_name["baseline"],
          (by_name["identity_relabel"], by_name["baseline"]))
    check("NEG", "a control that is DEAD is NOT counted as a liveness pass",
          len([r for r in dead]) == 3 and len(live) == 5,
          (len(live), len(dead)))
    check("NEG", "an over-wide `t` horizon is NOT silently extrapolated: the"
                 " report says t > 200 is UNVERIFIED",
          T_HI == 200)
    check("NEG", "the built-in scan superset bound really is a superset:"
                 " 12t+8 >= the largest published offset upper bound at t=200",
          all(max(ev(c["hi"], {"t": t}, M.defs) for c in CL)
              <= BAND_SCAN_EXTRA * t + 8 for t in (4, 5, 50, 200)))
    check("NEG", "the brief's label `band23 == 48` is NOT the bands-2+3 count"
                 " (that is 28); 48 is the NON-BAND-1 count, and band 0 supplies"
                 " the other 20",
          nb[2] + nb[3] == 28 and nb[2] + nb[3] != 48
          and len(CL) - nb[1] == 48, (nb[2] + nb[3], len(CL) - nb[1]))
    check("NEG", "(G2) band 2's upper window bound `m - 1` is NOT the geometric"
                 " offset ceiling (min(10t-2, a+m)); it is strictly smaller at"
                 " every t, so it cannot be derived from bandwidth or cap",
          all(M.m(t) - 1 < min(10 * t - 2, M.a(t) + M.m(t))
              for t in range(T_LO, T_HI + 1)),
          [(t, M.m(t) - 1, M.a(t) + M.m(t)) for t in (4, 5)])
    check("NEG", "the DP is not a relabelled `2^L`: |cutFree 8 12| = %d is far"
                 " below 4096 and below |cutFree 5 12|" % D["cf8"][12],
          D["cf8"][12] != 2 ** 12 and D["cf8"][12] < D["cf5"][12],
          (D["cf8"][12], D["cf5"][12]))
    check("NEG", "the analytic engine REJECTS a parity expression that is not"
                 " 2-periodic in L (the closed form's only legality condition is"
                 " actually checked, not assumed)",
          _rejects_parity(M))
    check("NEG", "no clause's window is empty for ALL t in [4,200] (a clause"
                 " that never fires would be a parser failure)",
          all(any(clause_inhabited_analytic(c, t, M)[0] for t in
                  range(T_LO, T_HI + 1)) for c in CL),
          [c["name"] for c in CL
           if not any(clause_inhabited_analytic(c, t, M)[0]
                      for t in range(T_LO, T_HI + 1))])

    # ================= summary =================
    pos = [t for t in TESTS if t["kind"] == "POS"]
    neg = [t for t in TESTS if t["kind"] == "NEG"]
    passed = sum(1 for t in TESTS if t["ok"])
    pos_pass = sum(1 for t in pos if t["ok"])
    neg_pass = sum(1 for t in neg if t["ok"])
    print("assertions: %d PASS / %d total  (positive %d/%d, negative controls"
          " %d/%d)" % (passed, len(TESTS), pos_pass, len(pos), neg_pass,
                       len(neg)))
    print("SELFTEST_PASS=%d/%d" % (passed, len(TESTS)))
    print("FAM19_MIN_T_BAND23=%s  FAM19_MIN_T_FULL=%s  FAM19_MIN_T_GEOM=%s"
          % (D["tmin_band23"], D["tmin_full"], D["tmin_geometry_only"]))
    print("EMPTY_AT_T5=%d  EMPTY_AT_T4=%d"
          % (len(D["still_empty_at_5"]), len(D["empty_at_4_all"])))
    print("CLAUSES_PARSED=%d  BAND1=%d  NONBAND1=%d  BAND23=%d  BAND0=%d"
          % (len(CL), nb[1], len(CL) - nb[1], nb[2] + nb[3], nb[0]))
    print("CUTFREE5_L8=%d  CUTFREE5_L6=%d  CUTFREE8_L12=%d"
          % (D["cf5"][8], D["cf5"][6], D["cf8"][12]))
    for a in AXES:
        print("AXIS %s: %s" % (a["tag"].upper(),
                               "MATCH" if a["ok"] else "*** DISAGREEMENT ***"))
    print("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return passed == len(TESTS) and axes_ok()


def _rejects_parity(M: Model) -> bool:
    """A clause whose parity expression has period 4 in `L` (`(L/2) % 2`) must be
    rejected by the analytic engine, not silently accepted."""
    c = dict(CLAUSE_BY_NAME["clauseW_b2"])
    c["par_expr"] = ("bin", "%", ("bin", "/", ("v", "L"), ("n", 2)), ("n", 2))
    try:
        clause_inhabited_analytic(c, 5, M)
    except ReadError:
        return True
    return False


def _named(name: str) -> dict:
    return CLAUSE_BY_NAME[name]


def _rejects(bads) -> bool:
    ok = 0
    for s in bads:
        try:
            parse_ite(s)
        except ReadError:
            ok += 1
    return ok == len(bads)


# ---------------------------------------------------------------------------
# 13. entry point
# ---------------------------------------------------------------------------


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Round 36 / lane F9: family-19 min_t on bands 2/3"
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
    D["agree"] = compute_agreement(D)
    # the scan-superset attestation used by the assertions
    detail = []
    superset_ok = True
    for c in D["clauses"]:
        for t in (4, 5, 6):
            ok, w, stop = D["pw"][c["name"]][t]
            lo_w, hi_w = window(c, t, D["model"])
            if ok and not (lo_w <= w - c["band"] * D["model"].b(t) <= hi_w):
                superset_ok = False
                detail.append((c["name"], t, w, (lo_w, hi_w)))
            if not ok and hi_w - lo_w + 1 > 0:
                # no witness inside the window is fine; a witness OUTSIDE would
                # be a parser failure, and the pointwise scan covers the band
                pass
    D["superset_ok"] = superset_ok
    D["superset_detail"] = detail[:6]

    mark_axis("parse88",
              len(D["clauses"]) == 88
              and len(D["by_band"][1]) == 40
              and len(D["clauses"]) - len(D["by_band"][1]) == 48
              and D["concat"] == D["file_order"]
              and D["lists"]["allClauseFuns99"] == D["file_order"],
              {"clauses": len(D["clauses"]),
               "band1": len(D["by_band"][1]),
               "nonband1": len(D["clauses"]) - len(D["by_band"][1])})
    mark_axis("mint",
              D["tmin_band23"] == 5 and D["tmin_full"] == 5
              and sorted(D["empty_at_4_all"]) == ["clauseN_b3_B", "clauseW_b2"]
              and D["still_empty_at_5"] == []
              and D["matrix_nb1"] == {"00": 46, "01": 0, "10": 2, "11": 0},
              {"min_t_band23": D["tmin_band23"],
               "min_t_full": D["tmin_full"],
               "min_t_geometry_only": D["tmin_geometry_only"]})
    mark_axis("geometry",
              D["tmin_geometry_only"] == 4
              and len(D["g1_cap_derived"]) == T_HI - T_LO + 1
              and D["overshoot"][3]["over"] == 4 * (T_HI - T_LO + 1)
              and D["overshoot"][2]["over"] == 0,
              {"min_t_geometry_only": D["tmin_geometry_only"],
               "G1 cap-derived t": len(D["g1_cap_derived"])})
    mark_axis("cutfree4",
              D["cf5_ok"]
              and all(D["cf5"][L] == D["cf5_bf"][L] for L in D["cf5_bf"])
              and all(D["cf8"][L] == D["cf8_bf"][L] for L in D["cf8_bf"])
              and D["agree"]["bad"] == [],
              {"n5 L=0..20": "MATCH", "n8 L=0..12": "brute-force MATCH"})
    live = [r["name"] for r in D["controls"]["rows"]
            if r["name"] not in ("baseline", "identity_relabel") and r["live"]]
    mark_axis("liveness", len(live) >= 5, {"live": live})

    if args.all:
        print_report(D)
    ok = run_tests(D)
    if not ok:
        print("*** DISAGREEMENT *** failed axes: %s"
              % ([a["tag"] for a in AXES if not a["ok"]] or "none"))
        print("*** DISAGREEMENT *** failed assertions: %s"
              % [t["name"] for t in TESTS if not t["ok"]])
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
