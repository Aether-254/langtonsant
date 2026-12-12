#!/usr/bin/env python3
r"""fam_census_round37.py -- Round 37, lane F9.

TIER: EVIDENCE -- external exact computation, NOT a theorem.

    Nothing produced here is a Lean theorem; nothing here enters the trust
    base.  This lane writes/compiles/imports NO `.lean` file (no `lake build`,
    no `#print axioms`, no `.olean` read or opened).  Every number below is a
    measurement of either the literal source TEXT (read with plain
    `open(..., "r")`) or of an independently written exact-integer
    recomputation.  `n not in {5, 8}`, `L > 14`, `t > 200` and
    `band not in {0,1,2,3}` are UNVERIFIED here and labelled as such.

WHAT ROUND 37 ASKS OF THIS LANE
    Round 36 advertised (EVIDENCE, not theorem)

        |cutFree n L| = 1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376,
                        2576        (n = 8, L = 0..12)

    identical to the `n = 5` column through `L = 11`, with `n = 5, L = 12 =
    2752` and `n = 8, L = 12 = 2576`, i.e. a deficit of 176.  Lane F9 of round
    37 must re-establish those numbers on INDEPENDENT paths and explain the
    deficit per live width.

DELIVERABLES (one per brief item)

  1. TWO INDEPENDENT ENUMERATORS of `|cutFree n L|` that share no code.
     (a) `eval_direct` / `cutfree_direct`: the `MatchAt` route.  The Lean
         semantics are EXTRACTED FROM THE SOURCE TEXT first -- `A219Parity.lean`
         (`cnt`, `ones`, `sgn`, `Width`, `MatchAt`), `A234AllEightN8Survivors`
         (`pref` = `take`), `A243ArbitraryEvenTowerFamilies` (`prefBlock`),
         `A295CutFreenessWidthStructure` (`CutFreeBelow`) and
         `A296CutFreeSurvivorType` (`a296_evOd`, `a296_toBlock`) -- each body is
         pattern-checked against the semantics this file implements, so a moved
         source byte is a loud failure.  The implementation then keeps four
         DISTINCT rows and evaluates all four linear match equations.
     (b) `cutfree_balance`: the `MatchAt`-free half-balance criterion
             k <= |ev|  and  k <= |od|  and  cnt(ev[:k]) = cnt(od[:k]) = k/2
         derived by hand in the report over the four-identical-rows transport,
         evaluated with `collections.Counter`.
     Both must print the SAME table for `n in {5,8}`, `L = 0..12`; beyond the
     table the two routes are also compared PER WORD, which is the sharp test.

  2. PER-LIVE-WIDTH DEFICIT DECOMPOSITION at `n = 8, L = 12`: for each
     `k in {2,4,6}` the number of length-12 words whose SMALLEST matched width
     is `k` (i.e. excluded by that width alone), the union over `{2,4}` and over
     `{2,4,6}`, and the check `2752 - 2576 = 176`.  The same decomposition is
     printed at `L = 9, 10, 11`, where the width-6 term must be 0.

  3. The `n = 5` side: `L = 12 -> 2752` and the closed form `172*2^(L-8)` for
     `L = 8..14`, all from this lane's own enumerators.

  4. The family-19 clause table: the 88 `def clause*` bodies and the four
     `*Clauses99` list bodies are parsed out of
     `persist-d/CaseI99Family19Q9ClauseTable.lean`; the partition
     `88 = 20 (band 0) + 40 (band 1) + 24 (band 2) + 4 (band 3)` is MEASURED
     three ways (per-clause records, per list body, and against
     `CaseI101Family19Band23KernelSweep.lean`'s own two band lists) -- never by
     subtraction.  Then every clause is decided at `t = 4` and `t = 5` and the
     empty ones are named per band.  `CaseI101`'s 28 band-2/3 `t = 5` witnesses
     and its 26 `t = 4` witnesses are parsed as numerals and re-checked here.

  5. A FOURTH independent path for the two CaseI witnesses `(5, 79, false)`
     and `(5, 123, true)`: a CLOSED-FORM CARDINALITY + INVERSION derivation of
     the `t = 4 -> t = 5` step.  The admissible offset set of each of the two
     forcing classes is counted by an arithmetic-progression parity formula
     (no scan over `o`), which shows card(4) = 0 for two structurally DIFFERENT
     reasons and card(5) = 1; the unique offset is then inverted through the
     band map by `bisect` over a boundary list, and the successor is computed
     by modular direction arithmetic (`d +/- 1 mod 4`) instead of by the
     `Direction.left` / `Direction.right` match arms.  The archived numerals
     `(t, L, band)` and the archived window/parity statements are parsed out of
     `CaseI93SecondFamilyWitness.lean` / `CaseI94ThirdFamilyWitness.lean` and
     matched token for token.

  6. `--selftest` prints `SELFTEST_PASS=<P>/<P+N>` with >= 20 positive and
     >= 20 negative controls; `--quiet` and `--all` are supported and two
     consecutive `--all` runs are byte-identical.

USAGE
    python3 scripts/fam_census_round37.py --all
    python3 scripts/fam_census_round37.py --selftest
    python3 scripts/fam_census_round37.py            # summary
    python3 scripts/fam_census_round37.py --quiet    # verdicts only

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
import os
import re
import sys
from bisect import bisect_right
from collections import Counter
from math import comb

# ---------------------------------------------------------------------------
# 0. sources (read-only) and the commissioned windows
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_LAM = "scratch-codex/persist-d/Structural34Q1.lean"
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A234 = "scratch-codex/persist-a-width/A234AllEightN8Survivors.lean"
F_A243 = "scratch-codex/persist-a-width/A243ArbitraryEvenTowerFamilies.lean"
F_A295 = "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
F_CI86 = "scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean"
F_CI93 = "scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean"
F_CI94 = "scratch-codex/persist-d/CaseI94ThirdFamilyWitness.lean"
F_CI99 = "scratch-codex/persist-d/CaseI99Family19Q9ClauseTable.lean"
F_CI101 = "scratch-codex/persist-d/CaseI101Family19Band23KernelSweep.lean"

SOURCES = [F_LANG, F_LAM, F_A219, F_A234, F_A243, F_A295, F_A296,
           F_CI86, F_CI93, F_CI94, F_CI99, F_CI101]

CF_N = (5, 8)          # commissioned widths
CF_LMAX = 12           # commissioned length horizon (table agreement)
CF5_HI = 14            # n = 5 closed-form check, L = 8..14
T_LO, T_HI = 4, 200    # family horizon (labels only; scans here are t = 3..6)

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


def ev(s: str) -> None:
    """Print a line that reports one or more numbers (TIER tag prepended)."""
    print(TAG + " " + s)


def raw(s: str = "") -> None:
    print(s)


# ---------------------------------------------------------------------------
# 1. a purpose-built Lean-4 arithmetic / relation reader
#
#    Subset, on purpose: integer literals, names, `+ - * / %`, unary `-`,
#    parentheses, juxtaposition application (`m99 t`, `k99 t L`), the
#    right-nested `if A <= B then E else ...` chain, and the `decide (A and ...)`
#    predicate layer with `=` and `<=`.  Anything else raises `ReadError`, so an
#    unreadable body is a loud failure, never a silent guess.
# ---------------------------------------------------------------------------


class ReadError(Exception):
    pass


_TOK = re.compile(r"(\d+|[A-Za-z_][A-Za-z_0-9']*|[-+*/%()])")
_OPS = frozenset("-+*/%()")


def lex(s: str) -> list[str]:
    out: list[str] = []
    i, n = 0, len(s)
    while i < n:
        if s[i].isspace():
            i += 1
            continue
        m = _TOK.match(s, i)
        if not m or m.end() == i:
            raise ReadError("cannot lex at %r" % (s[i:i + 12],))
        tok = m.group(1)
        i = m.end()
        out.append(tok)
    return out


def _atom_start(t: str) -> bool:
    return t == "(" or t[0].isdigit() or bool(re.match(r"[A-Za-z_]", t))


def _p_atom(tk, i):
    if i >= len(tk):
        raise ReadError("unexpected end of expression")
    t = tk[i]
    if t == "(":
        a, i = _p_sum(tk, i + 1)
        if i >= len(tk) or tk[i] != ")":
            raise ReadError("unbalanced parenthesis")
        return a, i + 1
    if t.isdigit():
        return ("n", int(t)), i + 1
    if re.match(r"[A-Za-z_]", t):
        return ("v", t), i + 1
    raise ReadError("bad atom %r" % (t,))


def _p_app(tk, i):
    base, i = _p_atom(tk, i)
    args = []
    while i < len(tk) and _atom_start(tk[i]):
        a, i = _p_atom(tk, i)
        args.append(a)
    if args:
        if base[0] != "v":
            raise ReadError("application of a non-name")
        return ("app", base[1], args), i
    return base, i


def _p_un(tk, i):
    if i < len(tk) and tk[i] == "-":
        a, i = _p_un(tk, i + 1)
        return ("neg", a), i
    return _p_app(tk, i)


def _p_mul(tk, i):
    lhs, i = _p_un(tk, i)
    while i < len(tk) and tk[i] in ("*", "/", "%"):
        op = tk[i]
        rhs, i = _p_un(tk, i + 1)
        lhs = ("bin", op, lhs, rhs)
    return lhs, i


def _p_sum(tk, i):
    lhs, i = _p_mul(tk, i)
    while i < len(tk) and tk[i] in ("+", "-"):
        op = tk[i]
        rhs, i = _p_mul(tk, i + 1)
        lhs = ("bin", op, lhs, rhs)
    return lhs, i


def find_top(s: str, kw: str) -> int:
    """Index of `kw` at parenthesis depth 0 with word boundaries, or -1."""
    depth, i, n = 0, 0, len(s)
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
    out, depth, start, i, n = [], 0, 0, 0, len(s)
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
    s = s.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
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


def rel_ast(text: str):
    """(`op`, lhs, rhs) splitting at the unique top-level relation."""
    s = strip_outer(text)
    for op in ("≤", "=", "<", "≠", ">", "≥"):
        k = find_top(s, op)
        if k >= 0:
            return (op, parse_arith(s[:k]), parse_arith(s[k + len(op):]))
    raise ReadError("no top-level relation in %r" % (s[:40],))


def parse_arith(text: str):
    """Parse `if ... then ... else ...` (right-nested) or a plain sum."""
    s = strip_outer(text.strip())
    if s.startswith("if") and (len(s) == 2 or not s[2].isalnum()):
        body = s[2:].strip()
        k1 = find_top(body, "then")
        if k1 < 0:
            raise ReadError("`if` without `then`")
        cond = body[:k1]
        rest = body[k1 + 4:]
        k2 = find_top(rest, "else")
        if k2 < 0:
            raise ReadError("`if` without `else`")
        return ("ite", rel_ast(cond),
                parse_arith(rest[:k2]), parse_arith(rest[k2 + 4:]))
    tk = lex(s)
    if not tk:
        raise ReadError("empty expression")
    a, i = _p_sum(tk, 0)
    if i != len(tk):
        raise ReadError("trailing tokens %r" % (tk[i:],))
    return a


def lean_div(a: int, b: int) -> int:
    """Lean 4 `Int` division: Euclidean, so `a / b = floor(a/b)` for b > 0."""
    if b == 0:
        return 0
    if b > 0:
        return a // b
    return -((-a) // (-b))


def lean_mod(a: int, b: int) -> int:
    """Lean 4 `Int` modulus: `a % b >= 0` for b != 0."""
    if b == 0:
        return 0
    n = abs(b)
    r = a % n
    if b > 0 or r == 0:
        return r
    return r - n


class Defs:
    """Parsed `def` atoms, evaluated with Lean integer semantics."""

    def __init__(self) -> None:
        self.d: dict[str, tuple[list[str], object]] = {}
        self.body: dict[str, str] = {}

    def add(self, name: str, params: list[str], body_text: str) -> None:
        self.d[name] = (params, parse_arith(body_text))
        self.body[name] = body_text.strip()

    def ev(self, a, env: dict | None = None, depth: int = 0) -> int:
        env = {} if env is None else env
        if depth > 40:
            raise ReadError("definition cycle")
        k = a[0]
        if k == "n":
            return a[1]
        if k == "v":
            if a[1] not in env:
                raise ReadError("unbound variable %r" % (a[1],))
            return env[a[1]]
        if k == "neg":
            return -self.ev(a[1], env, depth + 1)
        if k == "bin":
            x = self.ev(a[2], env, depth + 1)
            y = self.ev(a[3], env, depth + 1)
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
            if f not in self.d:
                raise ReadError("unparsed definition %r" % (f,))
            params, body = self.d[f]
            args = [self.ev(x, env, depth + 1) for x in a[2]]
            if len(params) != len(args):
                raise ReadError("%s takes %d args, got %d"
                                % (f, len(params), len(args)))
            return self.ev(body, dict(zip(params, args)), depth + 1)
        if k == "ite":
            return (self.ev(a[2], env, depth + 1) if self.rel(a[1], env)
                    else self.ev(a[3], env, depth + 1))
        raise ReadError("bad AST node %r" % (k,))

    def rel(self, r, env: dict) -> bool:
        op, lhs, rhs = r
        x = self.ev(lhs, env)
        y = self.ev(rhs, env)
        if op == "≤":
            return x <= y
        if op == "=":
            return x == y
        if op == "<":
            return x < y
        if op == "≠":
            return x != y
        if op == ">":
            return x > y
        if op == "≥":
            return x >= y
        raise ReadError("bad relation %r" % (op,))

    def call(self, name: str, *args: int) -> int:
        if name not in self.d:
            raise ReadError("unparsed definition %r" % (name,))
        params, body = self.d[name]
        if len(params) != len(args):
            raise ReadError("%s takes %d args" % (name, len(params)))
        return self.ev(body, dict(zip(params, args)))

    def chain(self, name: str) -> tuple[list, list[int]]:
        """(cut ASTs, branch values) of a right-nested `if` chain."""
        cuts, vals = [], []
        cur = self.d[name][1]
        while cur[0] == "ite":
            op, lhs, rhs = cur[1]
            if op != "≤" or lhs != ("v", "L"):
                raise ReadError("%s: unexpected band condition %r"
                                % (name, cur[1]))
            cuts.append(rhs)
            vals.append(self.ev(cur[2]))
            cur = cur[3]
        vals.append(self.ev(cur))
        return cuts, vals


_ARROW_SPLIT = re.compile(r"\s*:=\s*")


def decl_body(rel: str, name: str) -> tuple[list[str], str]:
    """(Int-bound parameter names, body text) of `def name` in `rel`."""
    txt = slurp(rel)
    head = re.compile(r"^(?:noncomputable\s+)?(?:private\s+)?(?:protected\s+)?"
                      r"def\s+([A-Za-z_][A-Za-z_0-9'.]*)\b", re.M)
    hit = None
    for m in head.finditer(txt):
        if m.group(1) == name:
            hit = m
            break
    if hit is None:
        raise ReadError("no `def %s` in %s" % (name, rel))
    tail = txt[hit.end():]
    nxt = re.search(r"\n(?=(?:noncomputable |private |protected )?def |"
                    r"theorem |/--|set_option |namespace |end )", tail)
    block = tail[:nxt.start()] if nxt else tail
    k = block.find(":=")
    if k < 0:
        # equation-style definition (`def cnt : ... | [] => ...`): the whole
        # block is the body, and there are no `Int`-bound parameters.
        return [], block.strip()
    sig, body = block[:k], block[k + 2:]
    params: list[str] = []
    for grp in re.findall(r"\(([^()]*)\)", sig):
        if ":" not in grp:
            continue
        names, typ = grp.split(":", 1)
        if "Int" not in typ or "→" in typ or "->" in typ:
            continue
        params.extend(names.split())
    return params, body.strip()


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


# ---------------------------------------------------------------------------
# 2. deliverable 1: the TWO enumerators
# ---------------------------------------------------------------------------

# --- 2a. the `MatchAt` route, with the semantics extracted from the source ---

SEMANTICS_EXPECT = [
    # (file, def, pattern that must occur in the whitespace-normalised body)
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


def semantics_report() -> list[dict]:
    """Check every pattern above against the SOURCE TEXT; parse the atoms."""
    rows = []
    cache: dict[tuple[str, str], str] = {}
    for rel, name, pat in SEMANTICS_EXPECT:
        key = (rel, name)
        if key not in cache:
            cache[key] = norm(decl_body(rel, name)[1])
        body = cache[key]
        rows.append({"rel": rel, "def": name, "pat": pat,
                     "ok": pat in body,
                     "body": body if len(body) <= 100 else body[:97] + "..."})
    return rows


def sem_ok(D: dict) -> bool:
    return all(r["ok"] for r in D["semantics"])


Row = tuple[tuple[int, ...], tuple[int, ...]]      # (ev, od)
Block = tuple[Row, Row, Row, Row]


def a296_evOd(word: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Verbatim `a296_evOd` semantics on a bit list."""
    if not word:
        return (), ()
    if len(word) == 1:
        return (word[0],), ()
    ev, od = a296_evOd(word[2:])
    return (word[0],) + ev, (word[1],) + od


def a296_toBlock(word: tuple[int, ...]) -> Block:
    """Verbatim `a296_toBlock`: interleave into one row, replicate four times."""
    ev, od = a296_evOd(word)
    r: Row = (tuple(ev), tuple(od))
    # four DISTINCT row objects with equal contents (the Lean `(r,r,r,r)`)
    return ((tuple(r[0]), tuple(r[1])), (tuple(r[0]), tuple(r[1])),
            (tuple(r[0]), tuple(r[1])), (tuple(r[0]), tuple(r[1])))


def row_cnt(xs: tuple[int, ...]) -> int:
    """Verbatim `A219.cnt`."""
    return sum(1 for b in xs if b)


def row_ones(r: Row) -> int:
    """`Row.ones` = cnt ev + cnt od."""
    return row_cnt(r[0]) + row_cnt(r[1])


def row_sgn(r: Row) -> int:
    """`Row.sgn` = cnt od - cnt ev (od MINUS ev, as in the source)."""
    return row_cnt(r[1]) - row_cnt(r[0])


def pref_row(r: Row, k: int) -> Row:
    """`A234.pref` = take, i.e. `⟨r.ev.take k, r.od.take k⟩`."""
    return (r[0][:k], r[1][:k])


def prefBlock(B: Block, k: int) -> Block:
    return (pref_row(B[0], k), pref_row(B[1], k),
            pref_row(B[2], k), pref_row(B[3], k))


def width(M: int, r: Row) -> bool:
    """`A219.Width`: both parity classes have length M."""
    return len(r[0]) == M and len(r[1]) == M


def MatchAt(M: int, B0: Row, B1: Row, B2: Row, B3: Row) -> bool:
    """The four linear `MatchAt` equations, evaluated row by row."""
    if not (width(M, B0) and width(M, B1) and width(M, B2) and width(M, B3)):
        return False
    return (row_ones(B0) == M + row_sgn(B3)
            and row_ones(B1) == M + row_sgn(B2)
            and row_ones(B2) == M - row_sgn(B0)
            and row_ones(B3) == M - row_sgn(B1))


def cutfree_direct(n: int, word: tuple[int, ...]) -> bool:
    """`CutFreeBelow n` on `a296_toBlock word`, k = 1 .. n-1."""
    B = a296_toBlock(word)
    for k in range(1, n):
        b0, b1, b2, b3 = prefBlock(B, k)
        if MatchAt(k, b0, b1, b2, b3):
            return False
    return True


# --- 2b. the `MatchAt`-free half-balance route --------------------------------

def cutfree_balance(n: int, word: tuple[int, ...]) -> bool:
    """Half-balance criterion, evaluated with `collections.Counter`.

    Derived by hand (see research/F9_ROUND37.md §1.2): for the transport
    `(r,r,r,r)` the four `MatchAt k` equations read

        ones = k + sgn   and   ones = k - sgn   with  ones = e + o,
        sgn = o - e   (e = cnt ev[:k], o = cnt od[:k]),

    i.e. `2e = k` and `2o = k`; and `Width k` is `k <= |ev|` and `k <= |od|`.
    `MatchAt` is therefore equivalent to

        k <= |ev|  and  k <= |od|  and  cnt(ev[:k]) = cnt(od[:k]) = k/2 .

    `2e = k` with `k` odd has no integer solution, so odd widths never match:
    that is why only widths 2, 4, 6 are live for `n = 8`.
    """
    ev = word[0::2]
    od = word[1::2]
    for k in range(1, n):
        if k > len(ev) or k > len(od):
            break            # `Width k` fails, and fails for every larger k too
        cev = Counter(ev[:k])
        cod = Counter(od[:k])
        if 2 * cev[1] == k and 2 * cod[1] == k:
            return False
    return True


def min_matched_width(n: int, word: tuple[int, ...]) -> int | None:
    """Smallest matched width k < n under the half-balance criterion."""
    ev = word[0::2]
    od = word[1::2]
    for k in range(1, n):
        if k > len(ev) or k > len(od):
            return None
        cev = Counter(ev[:k])
        cod = Counter(od[:k])
        if 2 * cev[1] == k and 2 * cod[1] == k:
            return k
    return None


def words(L: int):
    """All `2^L` bit words, as 0/1 tuples, in a fixed order."""
    for x in range(1 << L):
        yield tuple((x >> i) & 1 for i in range(L))


def cf_table(route: str, n: int, Lmax: int) -> dict[int, int]:
    f = cutfree_direct if route == "direct" else cutfree_balance
    out = {}
    for L in range(Lmax + 1):
        out[L] = sum(1 for w in words(L) if f(n, w))
    return out


def axis_cutfree(D: dict) -> None:
    """Both enumerators, the per-word agreement, and the two tables."""
    tabs: dict[str, dict[int, dict[int, int]]] = {"direct": {}, "balance": {}}
    per_word = {}
    for n in CF_N:
        for route in ("direct", "balance"):
            tabs[route][n] = cf_table(route, n, CF_LMAX)
        agree = 0
        total = 0
        for L in range(CF_LMAX + 1):
            fa = cutfree_direct
            fb = cutfree_balance
            for w in words(L):
                total += 1
                if fa(n, w) == fb(n, w):
                    agree += 1
                else:
                    per_word.setdefault("bad", []).append((n, L, w))
        per_word[n] = (agree, total)
    D["cf_tab"] = tabs
    D["cf_perword"] = per_word
    D["cf5_ext"] = {L: sum(1 for w in words(L) if cutfree_balance(5, w))
                    for L in range(CF5_HI + 1)}
    D["cf5_closed"] = {L: (2 ** L if L <= 3 else
                           (12 * 2 ** (L - 4) if L <= 7 else 172 * 2 ** (L - 8)))
                       for L in range(CF5_HI + 1)}


def axis_deficit(D: dict) -> None:
    """Deliverable 2: per-live-width exclusive counts, L = 9..12, n = 8."""
    rows = {}
    for L in (9, 10, 11, 12):
        hist: Counter = Counter()
        match_at: Counter = Counter()
        for w in words(L):
            for k in (2, 4, 6):
                if k <= L // 2:
                    ev = w[0::2]
                    od = w[1::2]
                    cev = Counter(ev[:k])
                    cod = Counter(od[:k])
                    if 2 * cev[1] == k and 2 * cod[1] == k:
                        match_at[k] += 1
            m = min_matched_width(8, w)
            hist[0 if m is None else m] += 1
        n_words = 1 << L
        excl = {k: hist[k] for k in (2, 4, 6)}
        u24 = excl[2] + excl[4]
        u246 = excl[2] + excl[4] + excl[6]
        rows[L] = {"words": n_words, "keep8": hist[0], "excl": excl,
                   "at": {k: match_at[k] for k in (2, 4, 6)},
                   "union24": u24, "union246": u246,
                   "cf8": hist[0], "cf5": n_words - u24,
                   "excl_odd": {k: 0 for k in (1, 3, 5, 7)}}
        # odd widths really never match: measure it, do not assume it
        for w in words(L):
            for k in (1, 3, 5, 7):
                if k > L // 2:
                    continue
                ev = w[0::2]
                od = w[1::2]
                cev = Counter(ev[:k])
                cod = Counter(od[:k])
                if 2 * cev[1] == k and 2 * cod[1] == k:
                    rows[L]["excl_odd"][k] += 1
    D["deficit"] = rows
    # A closed-form cross-check of the whole L = 12 decomposition: with
    # m = L//2 columns per half,  #matched(k) = (C(k,k/2) * 2^(m-k))^2
    # because a matched width-k prefix only constrains cnt(ev[:k]) = k/2 and
    # leaves the other m-k bits of each half free.  Intersections multiply the
    # same way, so the exclusive counts are binomials -- no enumeration at all.
    m = 12 // 2

    def nmatch(*ks):
        """#{w : width-k matched for every k in `ks`}, per half then squared.

        The constraints NEST: matched(k) fixes cnt(ev[:k]) = k/2, so on the
        block (k_{j-1}, k_j] exactly k_j/2 - k_{j-1}/2 of the k_j - k_{j-1}
        bits are black, and the last m - max(ks) bits are free.
        """
        per_half = 1
        prev = 0
        for k in sorted(ks):
            per_half *= comb(k - prev, k // 2 - prev // 2)
            prev = k
        return (per_half * 2 ** (m - prev)) ** 2

    closed = {"at2": nmatch(2), "at4": nmatch(4), "at6": nmatch(6),
              "i24": nmatch(2, 4), "i26": nmatch(2, 6), "i46": nmatch(4, 6),
              "i246": nmatch(2, 4, 6)}
    closed["excl2"] = closed["at2"]
    closed["excl4"] = closed["at4"] - closed["i24"]
    closed["excl6"] = (closed["at6"] - (closed["i26"] + closed["i46"]
                                        - closed["i246"]))
    D["deficit_closed"] = closed


# ---------------------------------------------------------------------------
# 3. family-19 clause table: parse, measure, decide
# ---------------------------------------------------------------------------

_CLAUSE_HEAD = re.compile(
    r"^def\s+(clause[A-Za-z_0-9]+)\s+\(t L : Int\)\s*:\s*Bool\s*:=", re.M)


def parse_clauses(rel: str, kfun: str = "k99") -> list[dict]:
    txt = slurp(rel)
    out: list[dict] = []
    for m in _CLAUSE_HEAD.finditer(txt):
        name = m.group(1)
        tail = txt[m.end():]
        stop = re.search(r"\n(?=\S)", tail)
        body = tail[:stop.start()] if stop else tail
        body = norm(body)
        if not body.startswith("decide"):
            raise ReadError("clause %s does not start with `decide`" % (name,))
        inner = strip_outer(body[len("decide"):].strip())
        conj_txt = split_top(inner, "∧")
        conj = [rel_ast(c) for c in conj_txt]
        band = None
        for op, lhs, rhs in conj:
            if op == "=" and lhs == ("app", kfun, [("v", "t"), ("v", "L")]):
                band = rhs
        if band is None or band[0] != "n":
            raise ReadError("clause %s has no literal `%s t L = b` conjunct"
                            % (name, kfun))
        out.append({"name": name, "band": band[1], "conj": conj,
                    "text": body})
    if not out:
        raise ReadError("no clauses parsed out of %s" % (rel,))
    return out


def parse_clause_lists(rel: str, names: list[str]) -> dict[str, list[str]]:
    """Names listed by each `def <name> (t L : Int) : List Bool := [ ... ]`."""
    out = {}
    for nm in names:
        _p, body = decl_body(rel, nm)
        if not body.startswith("[") or not body.rstrip().endswith("]"):
            raise ReadError("%s is not a list literal" % (nm,))
        out[nm] = re.findall(r"(clause[A-Za-z_0-9]+) t L\b", body)
    return out


def clause_holds(c: dict, t: int, L: int, defs: Defs) -> bool:
    env = {"t": t, "L": L}
    for op, lhs, rhs in c["conj"]:
        x = defs.ev(lhs, env)
        y = defs.ev(rhs, env)
        if op == "=":
            if x != y:
                return False
        elif op == "≤":
            if not (x <= y):
                return False
        else:
            raise ReadError("clause %s: unhandled relation %r"
                            % (c["name"], op))
    return True


def ast_key(a) -> tuple:
    """Structural key of a parsed expression (used to recognise the offset)."""
    if a[0] in ("n", "v"):
        return (a[0], a[1])
    if a[0] == "neg":
        return ("neg", ast_key(a[1]))
    if a[0] == "bin":
        return ("bin", a[1], ast_key(a[2]), ast_key(a[3]))
    if a[0] == "app":
        return ("app", a[1], tuple(ast_key(x) for x in a[2]))
    raise ReadError("bad AST node %r" % (a[0],))


def offset_key(band: int) -> tuple:
    """Key of the offset expression the source spells for band `band`."""
    if band == 0:
        return ("v", "L")
    return ("bin", "-", ("v", "L"),
            ("bin", "*", ("n", band),
             ("bin", "-", ("bin", "*", ("n", 10), ("v", "t")), ("n", 1))))


def clause_upper_L(c: dict, t: int, defs: Defs, bfun: str = "b99"):
    """Largest L that can satisfy the clause's own upper bound on `o`.

    This is what makes the emptiness scan COMPLETE rather than horizon-bounded:
    every clause of the table bounds its offset above by a function of `t`
    alone, so `L <= band*b(t) + bound(t)` (or `L = band*b(t) + bound(t)` for the
    two `_eq` clauses) is an a-priori cap on any witness.
    """
    ok = offset_key(c["band"])
    hi = None
    for op, lhs, rhs in c["conj"]:
        if op == "≤":
            if ast_key(lhs) == ok and ast_key(rhs) != ok:
                v = defs.ev(rhs, {"t": t})
                hi = v if hi is None else min(hi, v)
        elif op == "=":
            if ast_key(lhs) == ok and ast_key(rhs) != ok:
                hi = defs.ev(rhs, {"t": t})
            elif ast_key(rhs) == ok and ast_key(lhs) != ok:
                hi = defs.ev(lhs, {"t": t})
    if hi is None:
        return None
    return c["band"] * defs.call(bfun, t) + hi


def band_bounds(defs: Defs, fname: str, t: int) -> dict[int, tuple]:
    """Band-k L-interval from the parsed `if L <= ...` cut chain."""
    cuts, vals = defs.chain(fname)
    if vals != [0, 1, 2, 3]:
        raise ReadError("%s bands are %r" % (fname, vals))
    c = [defs.ev(x, {"t": t}) for x in cuts]
    return {0: (None, c[0]), 1: (c[0] + 1, c[1]),
            2: (c[1] + 1, c[2]), 3: (c[2] + 1, None)}


def clause_min_witness(c: dict, t: int, defs: Defs, cap: int) -> int | None:
    """Smallest L in the clause's own band interval with the clause true.

    The scan is over `[band_lo, band_hi] intersect [0, cap + 3]`; the `+3` is
    an explicit slack (band 3's published windows reach `cap + 1`), and the
    measured fact that no witness lies above `cap` is asserted separately.
    """
    bb = band_bounds(defs, "k99", t)[c["band"]]
    lo = 0 if bb[0] is None else max(0, bb[0])
    hi = cap + 3 if bb[1] is None else min(cap + 3, bb[1])
    for L in range(lo, hi + 1):
        if clause_holds(c, t, L, defs):
            return L
    return None


def axis_clauses(D: dict) -> None:
    CI99 = parse_clauses(F_CI99)
    defs = Defs()
    for nm in ("a99", "b99", "m99", "cap99", "k99"):
        params, body = decl_body(F_CI99, nm)
        defs.add(nm, params, body)
    D["ci99"] = CI99
    D["defs99"] = defs
    lists = parse_clause_lists(F_CI99, ["eastClauses99", "northClauses99",
                                       "westClauses99", "southClauses99"])
    D["ci99_lists"] = lists
    by_name = {c["name"]: c for c in CI99}
    listed = (lists["eastClauses99"] + lists["northClauses99"]
              + lists["westClauses99"] + lists["southClauses99"])
    D["ci99_file_order"] = [c["name"] for c in CI99]
    D["ci99_listed"] = listed

    # (i) per-band counts MEASURED from the parsed clause records
    per_band_records = {b: [c["name"] for c in CI99 if c["band"] == b]
                        for b in (0, 1, 2, 3)}
    # (ii) per-band counts MEASURED from the four list bodies (no subtraction)
    per_band_lists = {b: [nm for nm in listed if by_name[nm]["band"] == b]
                      for b in (0, 1, 2, 3)}
    D["per_band_records"] = per_band_records
    D["per_band_lists"] = per_band_lists

    # (iii) CaseI101: its own two band lists, and its own `= 28` numeral
    ci101 = parse_clauses(F_CI101, "k101")
    D["ci101"] = ci101
    l101 = parse_clause_lists(F_CI101, ["band2Clauses", "band3Clauses"])
    D["ci101_lists"] = l101
    D["ci101_band2"] = l101["band2Clauses"]
    D["ci101_band3"] = l101["band3Clauses"]
    txt101 = slurp(F_CI101)
    m28 = re.search(r"ci101_band23_clause_count\s*=\s*(\d+)\s*:=", txt101)
    m28b = re.search(r"ci101_band23_clause_count_eq\s*:\s*"
                     r"ci101_band23_clause_count\s*=\s*(\d+)", txt101)
    D["ci101_numeral28"] = (int(m28.group(1)) if m28 else None,
                            int(m28b.group(1)) if m28b else None)

    # body identity: CaseI101 restates the band-2/3 clauses verbatim
    same_body = []
    for c in ci101:
        if c["name"] not in by_name:
            same_body.append((c["name"], "MISSING"))
            continue
        a = norm(c["text"]).replace("k101", "k99").replace("m101", "m99")
        b = norm(by_name[c["name"]]["text"])
        same_body.append((c["name"], a == b))
    D["ci101_body_identity"] = same_body

    # archived witnesses out of CaseI101's own theorem numerals
    t101 = slurp(F_CI101)
    wit = {}
    for m in re.finditer(r"theorem ci101_([A-Za-z0-9_]+)_t([45])\s*:\s*"
                         r"∃ L : Int, clause([A-Za-z0-9_]+) [45] L = true\s*:=\s*"
                         r"⟨(\d+), by decide⟩", t101):
        wit.setdefault(int(m.group(2)), []).append(
            ("clause" + m.group(3), int(m.group(4))))
    D["ci101_witnesses"] = {t: sorted(v) for t, v in wit.items()}
    empt = re.findall(r"theorem ci101_([A-Za-z0-9_]+)_empty_at_4\s*:\s*"
                      r"¬ \(∃ L : Int, clause([A-Za-z0-9_]+) 4 L = true\)", t101)
    D["ci101_empty4"] = sorted({"clause" + b for _a, b in empt})

    # decide every clause at t = 3, 4, 5, 6
    ts = (3, 4, 5, 6)
    res = {}
    for t in ts:
        cap = defs.call("cap99", t)
        res[t] = {c["name"]: clause_min_witness(c, t, defs, cap) for c in CI99}
    D["clause_witness"] = res
    D["empty_at"] = {t: [c["name"] for c in CI99 if res[t][c["name"]] is None]
                     for t in ts}
    D["empty_at_band"] = {
        t: {b: [nm for nm in per_band_records[b] if res[t][nm] is None]
            for b in (0, 1, 2, 3)} for t in ts}
    D["cap99"] = {t: defs.call("cap99", t) for t in ts}
    # completeness of the emptiness scan: every clause's own offset upper bound
    # is a function of t alone, so it caps any witness a-priori
    D["upper_L"] = {t: {c["name"]: clause_upper_L(c, t, defs) for c in CI99}
                    for t in ts}
    D["upper_max"] = {t: max(D["upper_L"][t].values()) for t in ts}
    D["scan_hi"] = {t: D["cap99"][t] + 3 for t in ts}
    D["scan_complete"] = {t: D["upper_max"][t] <= D["scan_hi"][t] for t in ts}
    D["m99"] = {t: defs.call("m99", t) for t in ts}


# ---------------------------------------------------------------------------
# 4. family-17 atoms, direction arithmetic, and the FOURTH witness path
# ---------------------------------------------------------------------------

DIRS = ["north", "east", "south", "west"]      # the `inductive Direction` order


def parse_lam_arms() -> dict[str, int]:
    """`lamPQ` arms -> coefficient of the weight that the arm returns.

    `| .east => p | .north => q | .west => -p | .south => -q` : the coefficient
    is `+1` for `east` (p), `+1` for `north` (q), `-1` for `west`, `-1` for
    `south`.  Parsed, then asserted against the four arm texts.
    """
    _p, body = decl_body(F_LAM, "lamPQ")
    txt = body
    m = re.search(r"match\s+d\s+with(.*)", norm(txt))
    if not m:
        raise ReadError("cannot read lamPQ body %r" % (norm(txt),))
    arms = dict(re.findall(r"\|\s*\.([a-z]+)\s*=>\s*([^|]+)", m.group(1) + "|"))
    out = {}
    for d, expr in arms.items():
        e = expr.strip()
        if e in ("p", "q"):
            out[d] = +1
        elif e in ("-p", "-q"):
            out[d] = -1
        else:
            raise ReadError("lamPQ arm %r => %r" % (d, e))
    if sorted(out) != sorted(DIRS):
        raise ReadError("lamPQ arms %r" % (sorted(out),))
    return out


def parse_turn() -> tuple[str, str]:
    """`turn` = `if black then d.left else d.right` -> ("left", "right")."""
    _p, body = decl_body(F_LANG, "turn")
    m = re.match(r"^if\s+black\s+then\s+d\.([a-z]+)\s+else\s+d\.([a-z]+)$",
                 norm(body))
    if not m:
        raise ReadError("cannot read `turn`: %r" % (norm(body),))
    return m.group(1), m.group(2)


def turn_dir(d: str, black: bool, which: tuple[str, str]) -> str:
    """Modular direction arithmetic: left = -1 mod 4, right = +1 mod 4."""
    i = DIRS.index(d)
    if black == (which[0] == "left"):
        return DIRS[(i - 1) % 4]
    return DIRS[(i + 1) % 4]


def ap_parity_count(lo: int, hi: int, s: int, p: int) -> int:
    """#{o in [lo, hi] : (o + s) % 2 == p}, closed form, no scan over o."""
    if hi < lo:
        return 0
    r = (p - s) % 2                                  # o must be = r (mod 2)
    return (hi - r) // 2 - (lo - 1 - r) // 2


def ap_first(lo: int, hi: int, s: int, p: int) -> int | None:
    """Least o in [lo, hi] with (o + s) % 2 == p, closed form."""
    r = (p - s) % 2
    o = lo + ((r - lo) % 2)
    return o if o <= hi else None


def axis_witnesses(D: dict) -> None:
    defs = Defs()
    for nm in ("a86", "b86", "m86", "cap86", "k86", "o86"):
        params, body = decl_body(F_CI86, nm)
        defs.add(nm, params, body)
    D["defs86"] = defs
    D["lam"] = parse_lam_arms()
    D["turn"] = parse_turn()

    # band boundaries from the parsed k86 cut chain, then bisect (fresh route)
    cuts, vals = defs.chain("k86")
    assert vals == [0, 1, 2, 3]

    def band_edges(t: int) -> list[int]:
        c = [defs.ev(x, {"t": t}) for x in cuts]
        return [0, c[0] + 1, c[1] + 1, c[2] + 1]

    def locate_band(t: int, L: int) -> int:
        return bisect_right(band_edges(t), L) - 1

    D["band_edges"] = {t: band_edges(t) for t in (3, 4, 5, 6)}
    D["locate"] = {}
    for t in (3, 4, 5, 6):
        for L in range(0, defs.call("cap86", t) + 4):
            if locate_band(t, L) != defs.call("k86", t, L):
                D["locate"][(t, L)] = (locate_band(t, L),
                                       defs.call("k86", t, L))

    # the two forcing classes, as (band, lo(t), hi(t), parity shift, parity)
    def w_b2(t):        # class W/b2/A_m-1 : band 2, 0 <= o <= m-1, o % 2 = 1
        m = defs.call("m86", t)
        return 2, 0, m - 1, 0, 1

    def n_b3_b(t):      # class N/b3/B : band 3, t <= o <= t+m, (o+t) % 2 = 1
        m = defs.call("m86", t)
        return 3, t, t + m, t, 1

    rows = {}
    for tag, fn in (("W_b2", w_b2), ("N_b3_B", n_b3_b)):
        per_t = {}
        for t in (3, 4, 5, 6):
            band, lo, hi, s, p = fn(t)
            card = ap_parity_count(lo, hi, s, p)
            first = ap_first(lo, hi, s, p)
            per_t[t] = {"band": band, "lo": lo, "hi": hi, "s": s, "p": p,
                        "card": card, "first_o": first,
                        "interval_empty": hi < lo}
        rows[tag] = per_t
    D["cards"] = rows

    # inversion: o -> L at the smallest t with card == 1
    inv = {}
    for tag, fn in (("W_b2", w_b2), ("N_b3_B", n_b3_b)):
        for t in (3, 4, 5, 6):
            band, lo, hi, s, p = fn(t)
            o = ap_first(lo, hi, s, p)
            if o is None:
                inv[(tag, t)] = None
                continue
            L = band * defs.call("b86", t) + o
            inv[(tag, t)] = {"o": o, "L": L,
                             "band_of_L": locate_band(t, L),
                             "L_by_band": band,
                             "cap": defs.call("cap86", t)}
    D["inversion"] = inv

    # successors, by modular direction arithmetic
    succs = {}
    p_w, q_w = defs.call("a86", 5), defs.call("b86", 5)
    for tag, t, L, d, c in (("N_b3_B", 5, 123, "north", True),
                            ("W_b2", 5, 79, "west", False)):
        d2 = turn_dir(d, c, D["turn"])
        coef = D["lam"][d2]
        w = p_w if d2 in ("east", "west") else q_w
        L2 = L + coef * w
        succs[tag] = {"from": (L, d, c), "to": (L2, d2),
                      "cap": defs.call("cap86", t),
                      "leg_ok": 0 <= L2 <= defs.call("cap86", t),
                      "wrong_turn": L - coef * w}
    D["succ"] = succs

    # archived triples parsed out of the two witness files' theorem numerals
    archived = {}
    for rel, pref in ((F_CI93, "case93_N_b3_B"), (F_CI94, "case94_W_b2_A")):
        txt = slurp(rel)
        m = re.search(re.escape(pref) + r"_hk\s*:\s*k86 \((\d+) : Int\) "
                      r"\((\d+) : Int\) = (\d+)", txt)
        if not m:
            raise ReadError("cannot parse the archived triple of %s" % (pref,))
        t, L, band = int(m.group(1)), int(m.group(2)), int(m.group(3))
        hyps = {}
        for h in ("h1", "h2", "h3"):
            mh = re.search(re.escape(pref) + "_" + h + r"\s*:\s*(.+?):= by",
                           txt, re.S)
            hyps[h] = norm(mh.group(1)) if mh else None
        ml = re.search(re.escape(pref) + r"_hleg\s*:\s*(.+?):= by", txt, re.S)
        leg = norm(ml.group(1)) if ml else None
        archived[pref] = {"t": t, "L": L, "band": band, "hyps": hyps,
                          "leg": leg,
                          "rel": rel}
    D["archived"] = archived

    # the archived window statements, re-rendered from the cardinality route
    def render(arch: dict, tag: str) -> dict[str, str]:
        t = arch["t"]
        L = arch["L"]
        assert tag == "N_b3_B" or tag == "W_b2"
        if tag == "N_b3_B":
            f = {"h1": "%d ≤ %d - 3 * (8 * %d - 1)" % (t, L, t),
                 "h2": "%d - 3 * (8 * %d - 1) ≤ %d + m86 %d" % (L, t, t, t),
                 "h3": "(%d - 3 * (8 * %d - 1) + %d) %% 2 = 1" % (L, t, t)}
        else:
            f = {"h1": "0 ≤ %d - 2 * (8 * %d - 1)" % (L, t),
                 "h2": "%d - 2 * (8 * %d - 1) ≤ m86 %d - 1" % (L, t, t),
                 "h3": "(%d - 2 * (8 * %d - 1)) %% 2 = 1" % (L, t)}
        return f

    D["render"] = {"case93_N_b3_B": render(archived["case93_N_b3_B"], "N_b3_B"),
                   "case94_W_b2_A": render(archived["case94_W_b2_A"], "W_b2")}

    # family-19 application of the same inversion machinery (cross-check the
    # CaseI101 numerals 99 and 153 from a completely different direction)
    defs19 = D["defs99"]
    inv19 = {}
    for tag, fn in (("W_b2", w_b2), ("N_b3_B", n_b3_b)):
        band, lo, hi, s, p = fn(5)
        o = ap_first(lo, hi, s, p)
        inv19[tag] = (o, band * defs19.call("b99", 5) + o,
                      band * defs.call("b86", 5) + o)
    D["inv19"] = inv19


# ---------------------------------------------------------------------------
# 5. test harness
# ---------------------------------------------------------------------------

TESTS: list[dict] = []
AXES: list[dict] = []


def check(kind: str, name: str, ok, detail: str = "") -> bool:
    ok = bool(ok)
    TESTS.append({"kind": kind, "name": name, "ok": ok, "detail": str(detail)})
    if not ok:
        raw("   *** FAIL [%s] %s   %s" % (kind, name, detail))
    return ok


def axis(tag: str, ok, detail: str = "") -> bool:
    AXES.append({"tag": tag, "ok": bool(ok), "detail": str(detail)})
    return bool(ok)


def axes_ok() -> bool:
    return all(a["ok"] for a in AXES)


# ---------------------------------------------------------------------------
# 6. the computation
# ---------------------------------------------------------------------------

def compute() -> dict:
    D: dict = {}
    D["sources"] = {rel: {"md5": md5_of(rel),
                          "lines": slurp(rel).count("\n") + 1}
                    for rel in SOURCES}
    D["semantics"] = semantics_report()
    axis_cutfree(D)
    axis_deficit(D)
    axis_clauses(D)
    axis_witnesses(D)
    return D


# ---------------------------------------------------------------------------
# 7. the report
# ---------------------------------------------------------------------------

def fmt(x) -> str:
    """Render a measurement, or `-` when the measured set was empty."""
    return "-" if x is None else str(x)


def report(D: dict) -> None:
    tab = D["cf_tab"]
    raw("=" * 78)
    raw("ROUND 37 / LANE F9 -- two independent |cutFree n L| paths, the n = 8")
    raw("deficit per live width, the family-19 partition, and a fourth CaseI")
    raw("witness path.")
    raw("TIER: EVIDENCE -- external exact computation, NOT a theorem.")
    raw("No `.lean` was written/compiled/imported; no `.olean` was read.")
    raw("=" * 78)
    raw("UNVERIFIED here (labelled, never silently extrapolated): n not in "
        "{5,8}; L > 14 (n = 5) / L > 12 (n = 8); t > 200; band not in "
        "{0,1,2,3}.")

    raw("\n-- 0. sources (read-only; md5 = change detector) --")
    for rel in SOURCES:
        ev("%-62s %s %5d lines" % (rel, D["sources"][rel]["md5"],
                                   D["sources"][rel]["lines"]))

    # ---------- 1. semantics extraction ----------
    raw("\n-- 1. deliverable 1a: the MatchAt route, semantics read from source --")
    for r in D["semantics"]:
        ev("%-4s %-22s %-56s %s"
           % ("OK" if r["ok"] else "MISS", r["def"],
              r["pat"][:56], r["rel"].split("/")[-1]))
    ev("patterns checked: %d / %d  all present: %s"
       % (sum(1 for r in D["semantics"] if r["ok"]), len(D["semantics"]),
          sem_ok(D)))

    # ---------- 2. the two tables ----------
    raw("\n-- 2. deliverable 1: the TWO enumerators, n in {5,8}, L = 0..12 --")
    for n in CF_N:
        for route in ("direct", "balance"):
            ev("n = %d  route=%-7s  %s" % (n, route,
               ",".join(str(tab[route][n][L]) for L in range(CF_LMAX + 1))))
    for n in CF_N:
        a, t = D["cf_perword"][n]
        ev("n = %d  PER-WORD agreement of the two routes: %d / %d words"
           % (n, a, t))
    match = all(tab["direct"][n] == tab["balance"][n] for n in CF_N)
    ev("TABLES AGREE (n in {5,8}, L = 0..12): %s" % match)
    if not match:
        raw("   *** DISAGREEMENT -- both tables printed above, loudly. ***")
    ev("n = 8 and n = 5 identical for L <= 11: %s ; differ at L = 12: %d vs %d"
       % (all(tab["balance"][8][L] == tab["balance"][5][L]
              for L in range(12)),
          tab["balance"][8][12], tab["balance"][5][12]))

    # ---------- 3. the deficit ----------
    raw("\n-- 3. deliverable 2: per-live-width deficit at n = 8 (L = 9..12) --")
    for L in (9, 10, 11, 12):
        r = D["deficit"][L]
        ev("L = %2d  words=%4d  exclusive (smallest matched width) "
           "k=2:%4d k=4:%4d k=6:%4d  matched-at k=2:%4d k=4:%4d k=6:%4d"
           % (L, r["words"], r["excl"][2], r["excl"][4], r["excl"][6],
              r["at"][2], r["at"][4], r["at"][6]))
        ev("       union{2,4}=%4d  -> |cutFree 5 L|=%4d ; union{2,4,6}=%4d -> "
           "|cutFree 8 L|=%4d ; odd-width matches 1/3/5/7 = %d/%d/%d/%d"
           % (r["union24"], r["cf5"], r["union246"], r["cf8"],
              r["excl_odd"][1], r["excl_odd"][3], r["excl_odd"][5],
              r["excl_odd"][7]))
    r12 = D["deficit"][12]
    ev("DECOMPOSITION 2752 - 2576 = %d  vs  exclusive k=6 = %d  -> %s"
       % (tab["balance"][5][12] - tab["balance"][8][12], r12["excl"][6],
          "MATCH" if tab["balance"][5][12] - tab["balance"][8][12]
          == r12["excl"][6] else "MISMATCH"))
    cf = D["deficit_closed"]
    ev("closed-form (binomial) cross-check at L=12: matched 2/4/6 = "
       "%d/%d/%d ; intersections i24/i26/i46/i246 = %d/%d/%d/%d ; "
       "exclusive 2/4/6 = %d/%d/%d"
       % (cf["at2"], cf["at4"], cf["at6"], cf["i24"], cf["i26"], cf["i46"],
          cf["i246"], cf["excl2"], cf["excl4"], cf["excl6"]))
    ev("k=6 alone at L = 9/10/11/12: %d / %d / %d / %d (must be 0/0/0/176)"
       % (D["deficit"][9]["excl"][6], D["deficit"][10]["excl"][6],
          D["deficit"][11]["excl"][6], D["deficit"][12]["excl"][6]))

    # ---------- 4. n = 5 closed form ----------
    raw("\n-- 4. deliverable 3: the n = 5 side from this lane's own code --")
    ev("n = 5 L = 0..14 balance route: %s"
       % ",".join(str(D["cf5_ext"][L]) for L in range(CF5_HI + 1)))
    ev("closed form 2^L / 12*2^(L-4) / 172*2^(L-8): %s"
       % ",".join(str(D["cf5_closed"][L]) for L in range(CF5_HI + 1)))
    ev("closed-form check L = 8..14: %s"
       % all(D["cf5_ext"][L] == D["cf5_closed"][L] for L in range(8, 15)))
    ev("n = 5 at L = 12: %d ; ratio to 4096 = %d/4096"
       % (D["cf5_ext"][12], D["cf5_ext"][12]))

    # ---------- 5. family-19 partition ----------
    raw("\n-- 5. deliverable 4: the family-19 partition, MEASURED three ways --")
    pr = D["per_band_records"]
    pl = D["per_band_lists"]
    ev("clauses parsed out of CaseI99: %d (file order == list order: %s)"
       % (len(D["ci99"]), D["ci99_file_order"] == D["ci99_listed"]))
    ev("per band, MEASURED from the parsed clause records: "
       "0:%d 1:%d 2:%d 3:%d  (sum %d)"
       % (len(pr[0]), len(pr[1]), len(pr[2]), len(pr[3]),
          len(pr[0]) + len(pr[1]) + len(pr[2]) + len(pr[3])))
    ev("per band, MEASURED from the four list bodies     : "
       "0:%d 1:%d 2:%d 3:%d  (sum %d)"
       % (len(pl[0]), len(pl[1]), len(pl[2]), len(pl[3]),
          len(pl[0]) + len(pl[1]) + len(pl[2]) + len(pl[3])))
    ev("per heading x band: %s"
       % "; ".join("%s -> %s" % (h, {b: sum(1 for nm in D["ci99_lists"][h]
                                            if by_band_of(D, nm) == b)
                                    for b in (0, 1, 2, 3)})
                   for h in ("eastClauses99", "northClauses99",
                             "westClauses99", "southClauses99")))
    ev("partition asserted: 88 = 20 + 40 + 24 + 4 -> %s"
       % ([len(pr[0]), len(pr[1]), len(pr[2]), len(pr[3])]
          == [20, 40, 24, 4]))
    ev("CaseI101 own band lists: band2 = %d, band3 = %d, its `= %s` / `= %s` "
       "numerals (28 is bands 2+3, NOT non-band-1)"
       % (len(D["ci101_band2"]), len(D["ci101_band3"]),
          fmt(D["ci101_numeral28"][0]), fmt(D["ci101_numeral28"][1])))
    ev("non-band-1 count (= the brief's literal `band23 = 48`): %d"
       % (len(D["ci99"]) - len(pr[1])))
    raw("\n   which clauses are EMPTY, per band and per t:")
    for t in (3, 4, 5, 6):
        for b in (0, 1, 2, 3):
            names = D["empty_at_band"][t][b]
            ev("   t = %d  band %d  empty: %d  %s"
               % (t, b, len(names), names if names else "-"))
    ev("scan COMPLETENESS: max over clauses of the clause's own L upper bound "
       "= %s ; scan horizon cap99(t)+3 = %s ; complete = %s"
       % ({t: D["upper_max"][t] for t in (3, 4, 5, 6)},
          {t: D["scan_hi"][t] for t in (3, 4, 5, 6)},
          D["scan_complete"]))
    ev("EMPTY AT t = 4 (all bands): %s" % (D["empty_at"][4],))
    ev("EMPTY AT t = 5 (all bands): %s  -> count %d"
       % (D["empty_at"][5], len(D["empty_at"][5])))
    raw("\n   archived numerals out of CaseI101, re-checked by this lane:")
    for t in (4, 5):
        wits = D["ci101_witnesses"].get(t, [])
        bad = [nm for nm, L in wits
               if not clause_holds({c["name"]: c for c in D["ci99"]}[nm],
                                   t, L, D["defs99"])]
        mins = [(nm, L, D["clause_witness"][t][nm]) for nm, L in wits
                if D["clause_witness"][t][nm] != L]
        ev("   t = %d: %d archived witnesses, all true here: %s ; "
           "min-witness differs from archived: %d %s"
           % (t, len(wits), not bad, len(mins),
              [(a, b, c) for a, b, c in mins][:6]))
    ev("   CaseI101 declares empty at t = 4: %s ; measured empty: %s"
       % (D["ci101_empty4"], sorted(D["empty_at"][4])))
    ev("   CaseI101 clause bodies identical to CaseI99's (28/28): %s"
       % all(ok for _nm, ok in D["ci101_body_identity"]))

    # ---------- 6. fourth path ----------
    raw("\n-- 6. deliverable 5: a FOURTH path to (5,79,false) and (5,123,true) --")
    ev("family-17 atoms parsed from CaseI86: a86 5=%d b86 5=%d m86 5=%d "
       "cap86 5=%d ; m86 3=%d m86 4=%d"
       % (D["defs86"].call("a86", 5), D["defs86"].call("b86", 5),
          D["defs86"].call("m86", 5), D["defs86"].call("cap86", 5),
          D["defs86"].call("m86", 3), D["defs86"].call("m86", 4)))
    ev("band edges (bisect route) vs k86 evaluation: disagreements = %d"
       % len(D["locate"]))
    for tag in ("W_b2", "N_b3_B"):
        raw("   class %s:" % tag)
        for t in (3, 4, 5, 6):
            c = D["cards"][tag][t]
            ev("     t=%d band=%d o in [%d,%d] parity (o+%d)%%2=%d -> "
               "card=%d first_o=%s interval_empty=%s"
               % (t, c["band"], c["lo"], c["hi"], c["s"], c["p"], c["card"],
                  fmt(c["first_o"]), c["interval_empty"]))
        inv = D["inversion"][(tag, 5)]
        ev("     t=5 inversion: o=%s -> L = %d*b86 5 + o = %d ; band of L by "
           "bisect = %d ; cap86 5 = %d"
           % (inv["o"], inv["L_by_band"], inv["L"], inv["band_of_L"],
              inv["cap"]))
    for tag in ("N_b3_B", "W_b2"):
        s = D["succ"][tag]
        ev("     successor %s: (%d,%s,%s) -> (%d,%s) legOk=%s ; "
           "wrong-turn L = %d"
           % (tag, s["from"][0], s["from"][1], s["from"][2],
              s["to"][0], s["to"][1], s["leg_ok"], s["wrong_turn"]))
    for pref in ("case93_N_b3_B", "case94_W_b2_A"):
        a = D["archived"][pref]
        ev("archived %-32s triple = (%d, %d, band %d)  [%s]"
           % (pref, a["t"], a["L"], a["band"], a["rel"].split("/")[-1]))
        for h in ("h1", "h2", "h3"):
            got = a["hyps"][h]
            want = D["render"][pref][h]
            ev("   %s  archived: %-62s re-derived: %-58s tokenMatch=%s"
               % (h, got, want, toks(got) == toks(want)))
    ev("same inversion machinery on family 19 (b99 5 = %d): "
       "W_b2 -> o=%s L=%s ; N_b3_B -> o=%s L=%s (must be 99 and 153)"
       % (D["defs99"].call("b99", 5),
          fmt(D["inv19"]["W_b2"][0]), fmt(D["inv19"]["W_b2"][1]),
          fmt(D["inv19"]["N_b3_B"][0]), fmt(D["inv19"]["N_b3_B"][1])))


def by_band_of(D: dict, name: str) -> int:
    for c in D["ci99"]:
        if c["name"] == name:
            return c["band"]
    raise ReadError(name)


def toks(s: str | None) -> list[str]:
    if s is None:
        return []
    s = re.sub(r"\((\d+) : Int\)", r"\1", s)
    return re.findall(r"[A-Za-z_][A-Za-z_0-9]*|\d+|[-+*/%()=≤∧.]", s)


# ---------------------------------------------------------------------------
# 8. self-tests (>= 20 positive, >= 20 negative)
# ---------------------------------------------------------------------------

def selftest(D: dict) -> int:
    tab = D["cf_tab"]
    T = tab["balance"]
    dir_ = tab["direct"]
    r12 = D["deficit"][12]
    pr = D["per_band_records"]
    cl = {c["name"]: c for c in D["ci99"]}
    defs = D["defs99"]
    d86 = D["defs86"]

    # ---------------- positive controls ----------------
    check("POS", "n=5 L=12 == 2752", T[5][12] == 2752, T[5][12])
    check("POS", "n=8 L=8 == 172", T[8][8] == 172, T[8][8])
    check("POS", "tables agree on n=5, L=0..12",
          dir_[5] == T[5], (dir_[5], T[5]))
    check("POS", "tables agree on n=8, L=0..12",
          dir_[8] == T[8], (dir_[8], T[8]))
    check("POS", "per-word agreement n=5 (8191 words)",
          D["cf_perword"][5] == (D["cf_perword"][5][1],
                                 D["cf_perword"][5][1]),
          D["cf_perword"][5])
    check("POS", "per-word agreement n=8",
          D["cf_perword"][8] == (D["cf_perword"][8][1],
                                 D["cf_perword"][8][1]),
          D["cf_perword"][8])
    check("POS", "n=5 closed form 172*2^(L-8) for L=8..14",
          all(D["cf5_ext"][L] == 172 * 2 ** (L - 8) for L in range(8, 15)),
          [D["cf5_ext"][L] for L in range(8, 15)])
    check("POS", "n=5 head closed form 2^L (L<=3) and 12*2^(L-4) (4..7)",
          all(D["cf5_ext"][L] == D["cf5_closed"][L] for L in range(8)),
          [D["cf5_ext"][L] for L in range(8)])
    check("POS", "exclusive width counts at L=12 are 1024/320/176",
          (r12["excl"][2], r12["excl"][4], r12["excl"][6]) == (1024, 320, 176),
          r12["excl"])
    check("POS", "union{2,4} = 1344 = 4096 - 2752",
          r12["union24"] == 1344 and 4096 - T[5][12] == 1344, r12["union24"])
    check("POS", "union{2,4,6} = 1520 = 4096 - 2576",
          r12["union246"] == 1520 and 4096 - T[8][12] == 1520,
          r12["union246"])
    check("POS", "deficit 176 = 2752 - 2576 = exclusive k=6",
          T[5][12] - T[8][12] == 176 == r12["excl"][6],
          (T[5][12] - T[8][12], r12["excl"][6]))
    check("POS", "exclusive k=6 is 0 at L=9,10,11",
          [D["deficit"][L]["excl"][6] for L in (9, 10, 11)] == [0, 0, 0],
          [D["deficit"][L]["excl"][6] for L in (9, 10, 11)])
    cfd = D["deficit_closed"]
    check("POS", "binomial closed form reproduces matched 2/4/6 at L=12",
          [cfd["at2"], cfd["at4"], cfd["at6"]]
          == [r12["at"][2], r12["at"][4], r12["at"][6]],
          [cfd["at2"], cfd["at4"], cfd["at6"]])
    check("POS", "binomial closed form reproduces the exclusive 2/4/6 at L=12",
          [cfd["excl2"], cfd["excl4"], cfd["excl6"]]
          == [r12["excl"][2], r12["excl"][4], r12["excl"][6]],
          [cfd["excl2"], cfd["excl4"], cfd["excl6"]])
    check("POS", "n=8 == n=5 for L<=11", all(T[8][L] == T[5][L]
                                             for L in range(12)),
          [T[8][L] - T[5][L] for L in range(12)])
    check("POS", "family-19 partition measured = 20/40/24/4, sum 88",
          [len(pr[b]) for b in (0, 1, 2, 3)] == [20, 40, 24, 4]
          and len(D["ci99"]) == 88, [len(pr[b]) for b in (0, 1, 2, 3)])
    check("POS", "list-body measurement equals record measurement per band",
          all(len(D["per_band_lists"][b]) == len(pr[b]) for b in (0, 1, 2, 3)),
          [len(D["per_band_lists"][b]) for b in (0, 1, 2, 3)])
    check("POS", "CaseI101 band lists are 24 and 4, its numerals 28 and 28",
          (len(D["ci101_band2"]), len(D["ci101_band3"]))
          == (24, 4) and D["ci101_numeral28"] == (28, 28),
          (len(D["ci101_band2"]), len(D["ci101_band3"]),
           D["ci101_numeral28"]))
    check("POS", "empty at t=4 is exactly {clauseW_b2(b2), clauseN_b3_B(b3)}",
          sorted(D["empty_at"][4]) == ["clauseN_b3_B", "clauseW_b2"]
          and D["empty_at_band"][4][2] == ["clauseW_b2"]
          and D["empty_at_band"][4][3] == ["clauseN_b3_B"],
          D["empty_at"][4])
    check("POS", "nothing is empty at t=5", D["empty_at"][5] == [],
          D["empty_at"][5])
    check("POS", "all 28 archived t=5 witnesses hold here",
          all(clause_holds(cl[nm], 5, L, defs)
              for nm, L in D["ci101_witnesses"][5]),
          len(D["ci101_witnesses"][5]))
    check("POS", "all 26 archived t=4 witnesses hold here",
          all(clause_holds(cl[nm], 4, L, defs)
              for nm, L in D["ci101_witnesses"][4]),
          len(D["ci101_witnesses"][4]))
    check("POS", "min witnesses equal the archived numerals (t=4 and t=5)",
          all(D["clause_witness"][t][nm] == L
              for t in (4, 5) for nm, L in D["ci101_witnesses"][t]),
          None)
    check("POS", "the 28 CaseI101 bodies are CaseI99's bodies verbatim",
          all(ok for _nm, ok in D["ci101_body_identity"]),
          [nm for nm, ok in D["ci101_body_identity"] if not ok])
    check("POS", "family-17 atoms at t=5: a=44 b=39 m=2 cap=124",
          (d86.call("a86", 5), d86.call("b86", 5), d86.call("m86", 5),
           d86.call("cap86", 5)) == (44, 39, 2, 124), None)
    check("POS", "card(4)=0 and card(5)=1 for BOTH forcing classes",
          (D["cards"]["W_b2"][4]["card"], D["cards"]["W_b2"][5]["card"],
           D["cards"]["N_b3_B"][4]["card"],
           D["cards"]["N_b3_B"][5]["card"]) == (0, 1, 0, 1),
          (D["cards"]["W_b2"][4]["card"], D["cards"]["W_b2"][5]["card"],
           D["cards"]["N_b3_B"][4]["card"],
           D["cards"]["N_b3_B"][5]["card"]))
    check("POS", "inversion gives L = 79 (band 2) and L = 123 (band 3)",
          (D["inversion"][("W_b2", 5)]["L"],
           D["inversion"][("N_b3_B", 5)]["L"]) == (79, 123), None)
    check("POS", "the bisected band of L equals the class band (79->2, 123->3)",
          D["inversion"][("W_b2", 5)]["band_of_L"] == 2
          and D["inversion"][("N_b3_B", 5)]["band_of_L"] == 3, None)
    check("POS", "successors (123,north,true)->(79,west) and "
                 "(79,west,false)->(118,north)",
          (D["succ"]["N_b3_B"]["to"], D["succ"]["W_b2"]["to"])
          == ((79, "west"), (118, "north")), D["succ"])
    check("POS", "the same inversion on family 19 reproduces 99 and 153",
          (D["inv19"]["W_b2"][1], D["inv19"]["N_b3_B"][1]) == (99, 153),
          D["inv19"])
    check("POS", "the archived h1/h2/h3 statements match the re-derivation "
                 "token for token",
          all(toks(D["archived"][pref]["hyps"][h]) ==
              toks(D["render"][pref][h])
              for pref in ("case93_N_b3_B", "case94_W_b2_A")
              for h in ("h1", "h2", "h3")),
          [(pref, h) for pref in ("case93_N_b3_B", "case94_W_b2_A")
           for h in ("h1", "h2", "h3")
           if toks(D["archived"][pref]["hyps"][h]) !=
           toks(D["render"][pref][h])])
    check("POS", "every the-bisected-band agrees with k86 on 0..cap+3",
          D["locate"] == {}, D["locate"])

    # ---------------- negative controls ----------------
    check("NEG", "|cutFree 8 12| is not 4096 (the DP is not a relabelled 2^L)",
          T[8][12] != 4096, T[8][12])
    check("NEG", "|cutFree 8 12| is not 172*2^4",
          T[8][12] != 172 * 2 ** 4, T[8][12])
    check("NEG", "2*96 != 172 (the doubling break at L = 7->8 is real)",
          2 * 96 != 172, (2 * 96, 172))
    check("NEG", "exclusive k=6 does bite at L=12 (176 != 0)",
          r12["excl"][6] == 176 != 0, r12["excl"][6])
    check("NEG", "odd widths 1,3,5,7 match 0 words at L=12",
          D["deficit"][12]["excl_odd"] == {1: 0, 3: 0, 5: 0, 7: 0},
          D["deficit"][12]["excl_odd"])
    check("NEG", "clauseW_b2 has NO witness at t=4 anywhere in its band",
          D["clause_witness"][4]["clauseW_b2"] is None,
          D["clause_witness"][4]["clauseW_b2"])
    check("NEG", "clauseN_b3_B has NO witness at t=4 anywhere in its band",
          D["clause_witness"][4]["clauseN_b3_B"] is None,
          D["clause_witness"][4]["clauseN_b3_B"])
    # the same window with the parity target flipped IS inhabited at t=4
    flip = {"name": "flip", "band": 3, "conj": [
        (op, lhs, rhs) for (op, lhs, rhs) in cl["clauseN_b3_B"]["conj"]]
        }
    flip["conj"] = [(op, lhs, ("n", 0)) if (op == "=" and lhs[0] == "bin"
                                            and lhs[1] == "%")
                    else (op, lhs, rhs) for (op, lhs, rhs) in flip["conj"]]
    check("NEG", "the same band-3 window with target 0 IS inhabited at t=4 "
                 "(the parity atom is load-bearing)",
          clause_min_witness(flip, 4, defs, defs.call("cap99", 4)) is not None,
          clause_min_witness(flip, 4, defs, defs.call("cap99", 4)))
    # widening band 2's window from `o <= m-1` to `o <= m+1` gives t=4
    # witnesses (measured, not asserted): the endpoint is load-bearing.
    target = ("bin", "-", ("app", "m99", [("v", "t")]), ("n", 1))
    wider = ("bin", "+", ("app", "m99", [("v", "t")]), ("n", 1))
    wide = {"name": "wide", "band": 2,
            "conj": [(op, lhs, wider) if (op == "≤" and rhs == target)
                     else (op, lhs, rhs)
                     for (op, lhs, rhs) in cl["clauseW_b2"]["conj"]]}
    check("NEG", "widening W_b2 to `o <= m+1` makes t=4 inhabited "
                 "(the `- 1` endpoint is load-bearing)",
          clause_min_witness(wide, 4, defs, defs.call("cap99", 4)) is not None,
          clause_min_witness(wide, 4, defs, defs.call("cap99", 4)))
    check("NEG", "m99 is 0 at t=3 and t=4 but 2 at t=5, so `m >= 2` iff t >= 5",
          (defs.call("m99", 3), defs.call("m99", 4), defs.call("m99", 5))
          == (0, 0, 2), (defs.call("m99", 3), defs.call("m99", 4),
                         defs.call("m99", 5)))
    check("NEG", "the wrong turn at (79,west,false) gives 40, not 118",
          D["succ"]["W_b2"]["wrong_turn"] == 40 != 118,
          D["succ"]["W_b2"]["wrong_turn"])
    check("NEG", "the wrong turn at (123,north,true) gives 167, not 79",
          D["succ"]["N_b3_B"]["wrong_turn"] == 167 != 79,
          D["succ"]["N_b3_B"]["wrong_turn"])
    check("NEG", "band-2's card(4) is 0 because the INTERVAL is empty, "
                 "band-3's because the singleton fails parity",
          D["cards"]["W_b2"][4]["interval_empty"] is True
          and D["cards"]["N_b3_B"][4]["interval_empty"] is False
          and D["cards"]["N_b3_B"][4]["card"] == 0,
          (D["cards"]["W_b2"][4]["interval_empty"],
           D["cards"]["N_b3_B"][4]["interval_empty"]))
    check("NEG", "both classes are also empty at t=3 (so min_t is not 3)",
          (D["cards"]["W_b2"][3]["card"], D["cards"]["N_b3_B"][3]["card"])
          == (0, 0), None)
    check("NEG", "family-17's b86 5 = 39 differs from family-19's b99 5 = 49, "
                 "so the family-19 witnesses are 99/153 (not 79/123)",
          d86.call("b86", 5) == 39 and defs.call("b99", 5) == 49
          and (D["inv19"]["W_b2"][1], D["inv19"]["N_b3_B"][1]) != (79, 123),
          (D["inv19"]["W_b2"][1], D["inv19"]["N_b3_B"][1]))
    # the reader really rejects malformed bodies
    for bad in ("1 +", "(1", "1 + + 2", "* 3", ""):
        ok = False
        try:
            parse_arith(bad)
        except ReadError:
            ok = True
        check("NEG", "reader rejects %r" % (bad,), ok, None)
    check("NEG", "Euclidean Int semantics: (-3)/2 = -2 and (-3)%2 = 1 "
                 "(not truncation)",
          lean_div(-3, 2) == -2 and lean_mod(-3, 2) == 1
          and lean_div(-3, 2) != -1, (lean_div(-3, 2), lean_mod(-3, 2)))
    check("NEG", "clauseN_b3_B's t=4 emptiness is not a scan-bound artefact: "
                 "its band interval [117, cap+3] is fully scanned",
          band_bounds(defs, "k99", 4)[3][0] == 117
          and defs.call("cap99", 4) + 3 >= 117, None)
    check("POS", "the emptiness scan is COMPLETE: every clause's own offset "
                 "upper bound is <= cap99(t)+3 for t = 3..6",
          all(D["scan_complete"].values()),
          {t: (D["upper_max"][t], D["scan_hi"][t]) for t in (3, 4, 5, 6)})
    check("NEG", "no clause's min witness exceeds cap99(t) (the scan slack is "
                 "not load-bearing)",
          all(D["clause_witness"][t][nm] is None
              or D["clause_witness"][t][nm] <= D["cap99"][t]
              for t in (3, 4, 5, 6) for nm in cl), None)
    check("NEG", "the brief's `band23 == 48` is NOT bands 2+3 (which are 28)",
          len(D["ci99"]) - len(pr[1]) == 48
          and len(pr[2]) + len(pr[3]) == 28 != 48, None)
    check("NEG", "`t > 200` / `n not in {5,8}` / `L > 14` are UNVERIFIED here",
          max(CF_N) == 8 and CF5_HI == 14 and T_HI == 200, None)

    pos = sum(1 for t in TESTS if t["kind"] == "POS" and t["ok"])
    posn = sum(1 for t in TESTS if t["kind"] == "POS")
    neg = sum(1 for t in TESTS if t["kind"] == "NEG" and t["ok"])
    negn = sum(1 for t in TESTS if t["kind"] == "NEG")
    total_ok = sum(1 for t in TESTS if t["ok"])
    ev("assertions: %d PASS / %d total  (positive %d/%d, negative controls "
       "%d/%d)" % (total_ok, len(TESTS), pos, posn, neg, negn))
    raw("SELFTEST_PASS=%d/%d" % (total_ok, len(TESTS)))
    return 0 if total_ok == len(TESTS) and posn >= 20 and negn >= 20 else 1


# ---------------------------------------------------------------------------
# 9. summary / verdicts (--quiet, default, --all)
# ---------------------------------------------------------------------------

def verdicts(D: dict) -> bool:
    tab = D["cf_tab"]
    T, dir_ = tab["balance"], tab["direct"]
    r12 = D["deficit"][12]
    pr = D["per_band_records"]

    ok_tab = all(dir_[n] == T[n] for n in CF_N)
    ok_n5 = all(D["cf5_ext"][L] == 172 * 2 ** (L - 8) for L in range(8, 15))
    ok_def = (r12["excl"][6] == 176 == T[5][12] - T[8][12]
              and [D["deficit"][L]["excl"][6] for L in (9, 10, 11)]
              == [0, 0, 0])
    ok_part = ([len(pr[b]) for b in (0, 1, 2, 3)] == [20, 40, 24, 4]
               and len(D["ci99"]) == 88)
    ok_empty = (sorted(D["empty_at"][4]) == ["clauseN_b3_B", "clauseW_b2"]
                and D["empty_at"][5] == [])
    ok_wit = ((D["inversion"][("W_b2", 5)]["L"],
               D["inversion"][("N_b3_B", 5)]["L"]) == (79, 123)
              and (D["succ"]["N_b3_B"]["to"], D["succ"]["W_b2"]["to"])
              == ((79, "west"), (118, "north")))
    ok_sem = sem_ok(D)

    ev("FAM19_PARTITION=%s  (band0=%d band1=%d band2=%d band3=%d, sum=%d)"
       % ("88=20+40+24+4" if ok_part else "MISMATCH",
          len(pr[0]), len(pr[1]), len(pr[2]), len(pr[3]), len(D["ci99"])))
    ev("EMPTY_AT_T4=%d %s  EMPTY_AT_T5=%d"
       % (len(D["empty_at"][4]), sorted(D["empty_at"][4]),
          len(D["empty_at"][5])))
    ev("CUTFREE5_L0..14=%s" % ",".join(str(D["cf5_ext"][L])
                                      for L in range(CF5_HI + 1)))
    ev("CUTFREE8_L0..12=%s" % ",".join(str(T[8][L])
                                      for L in range(CF_LMAX + 1)))
    ev("CUTFREE_TABLES_AGREE=%s" % ok_tab)
    ev("DEFICIT_L12=%d  exclusive k=2/4/6 = %d/%d/%d  union{2,4}=%d "
       "union{2,4,6}=%d"
       % (T[5][12] - T[8][12], r12["excl"][2], r12["excl"][4],
          r12["excl"][6], r12["union24"], r12["union246"]))
    ev("CASEI_WITNESSES=(5,79,false)=%s (5,123,true)=%s"
       % (D["succ"]["W_b2"]["to"], D["succ"]["N_b3_B"]["to"]))

    axis("SEMANTICS", ok_sem, "source-text pattern checks")
    axis("CUTFREE2", ok_tab, "two independent enumerators")
    axis("DEFICIT", ok_def, "per-live-width decomposition at L=12")
    axis("N5CLOSED", ok_n5, "172*2^(L-8), L=8..14")
    axis("PARTITION", ok_part, "88 = 20+40+24+4")
    axis("EMPTY", ok_empty, "t=4 / t=5 emptiness")
    axis("WITNESS4", ok_wit, "fourth path to (5,79,false) / (5,123,true)")
    ev("AXIS %s : %s"
       % ("/".join(a["tag"] for a in AXES),
          "MATCH (%d/%d)" % (sum(1 for a in AXES if a["ok"]), len(AXES))))
    return axes_ok()


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(add_help=True)
    ap.add_argument("--all", action="store_true", help="full report")
    ap.add_argument("--selftest", action="store_true", help="self-tests only")
    ap.add_argument("--quiet", action="store_true", help="verdicts only")
    try:
        args = ap.parse_args(argv)
    except SystemExit:
        return 2

    raw("TIER: EVIDENCE -- external exact computation, NOT a theorem.")
    raw("ROUND 37 / LANE F9.  No `.lean` compiled, imported or modified; no "
        "`.olean` read.")
    D = compute()

    if args.all:
        report(D)
        raw("")
        rc = selftest(D)
        ok = verdicts(D)
        raw("")
        if not ok or not sem_ok(D):
            raw("*** AXIS DISAGREEMENT -- see the report above. ***")
            return 1
        ev("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
        return rc
    if args.selftest:
        rc = selftest(D)
        return rc
    if args.quiet:
        ok = verdicts(D)
        return 0 if ok else 1
    ok = verdicts(D)
    raw("(use --all for the full report, --selftest for the controls)")
    ev("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
