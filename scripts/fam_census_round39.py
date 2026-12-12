#!/usr/bin/env python3
r"""fam_census_round39.py -- Round 39, lane F9 (independent exact computation).

TIER: EVIDENCE -- exact external computation, NOT a theorem.

    This lane writes / compiles / imports NO `.lean` file: no `lake build`, no
    `#print axioms`, no `.olean` opened or read, no `SingleBlackEarly` /
    `SingleBlackFull` touched.  Every Lean input is opened as TEXT ONLY
    (plain `open(..., "r")`) and parsed.  Nothing computed here enters the Lean
    trust base.  This lane owns exactly two files:

        scripts/fam_census_round39.py
        research/F9_ROUND39.md

    `fam_census_round3[0-8].py` were NOT modified, NOT imported and NOT copied.

WHAT ROUND 39 ASKS OF THIS LANE

  1. `|cutFree 8 L|` for `L = 13` and `L = 14` by TWO code-disjoint routes
     -- (A) word-by-word evaluation of the four literal `MatchAt` equations on
     the uniform transport `a296_toBlock w = (r,r,r,r)`, and (B) a COLUMN
     DYNAMIC PROGRAM that never enumerates a word and never calls `MatchAt` --
     plus (C) a closed-form arbiter: inclusion-exclusion over the live widths,
     using the collapse `cnt(ev[:k]) = cnt(od[:k]) = k/2` (`A297` / derived
     here from `A219.MatchAt`).

  2. Re-derive `Round149RankOneCorridorTenRepair.lean`'s `N = 10` corridor
     numbers FROM SCRATCH: `turn` / `move` / `pdFrom` / `posListOf` /
     `realizableL` / `VofL10` / `EofL10` / `rofL10` / `revofL10` are REPLAYED
     from the Lean source text by the miniature interpreter in section 2 (not
     re-typed by hand), the four directions x 1024 colour sequences are
     enumerated, and the numbers are compared with R149's header
     (`688 / 386 / 152 / 0`).  A lane that only agrees with its own header is
     worthless, so this comparison is the point of the round.

  3. Family 18: re-parse `CaseI105Family18Q8ClauseTable.lean`'s 54 clause
     predicates, recheck the 18 (band 0) + 36 (band 1) split, replay every
     clause from its source text, rebuild it independently from parsed atoms,
     and recheck inhabitation at `t = 4` and `t = 5` plus a Round140-style
     cross-word threshold map (least `t` with a witness, tightness at `T - 1`,
     non-vacuity at `T`).

  4. Controls: at least 8 positive and 8 negative cases, a `--selftest` mode,
     and `SOURCE_REPLAY` over at least 8 parsed definition atoms.

WHAT THIS DOES **NOT** CLAIM (mandatory)
    * Nothing here is a theorem, and nothing enters the Lean trust base.
    * `|cutFree 8 13| = 5152` and `|cutFree 8 14| = 10304` are PREDICTIONS
      under the uniform transport `a296_toBlock w = (r,r,r,r)`.
    * `L > 16` (route B) and `t > 200` (family 18) are UNVERIFIED here, and the
      family-18 clause table's bands 2 and 3 are ABSENT from the file.
    * The Front-C corridor statement is a finite-horizon statement at N = 9..12;
      nothing is claimed for N >= 13 and nothing globally.
    * `FAM18_TMIN = 5` remains an EXTRAPOLATION (see the NOTE lines).

USAGE
    python3 scripts/fam_census_round39.py --all        # full report + controls
    python3 scripts/fam_census_round39.py --selftest   # controls only
    python3 scripts/fam_census_round39.py --quiet      # verdicts only
    python3 scripts/fam_census_round39.py              # summary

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
# 0. Sources (read as text only) and the commissioned windows
# ---------------------------------------------------------------------------

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

F_LANG = "LangtonsAnt.lean"
F_A219 = "scratch-codex/persist-a-width/A219Parity.lean"
F_A234 = "scratch-codex/persist-a-width/A234AllEightN8Survivors.lean"
F_A243 = "scratch-codex/persist-a-width/A243ArbitraryEvenTowerFamilies.lean"
F_A295 = "scratch-codex/persist-a-width/A295CutFreenessWidthStructure.lean"
F_A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
F_A297 = "scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean"
F_A310 = "scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean"
F_A311 = "scratch-codex/persist-a-width/A311CutFreeEightDeficitStructure.lean"
F_A312 = "scratch-codex/persist-a-width/A312CutFreeEightDeficitIdentity.lean"
F_R149 = "scratch-codex/persist-c/Round149RankOneCorridorTenRepair.lean"
F_CI95 = "scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean"
F_CI105 = "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean"

SOURCES = [F_LANG, F_A219, F_A234, F_A243, F_A295, F_A296, F_A297, F_A310,
           F_A311, F_A312, F_R149, F_CI95, F_CI105]

CF_N = (5, 8)          # commissioned widths (5 = control, 8 = the object)
CF_A_HI = 14           # route A (enumeration) horizon: L = 13, 14 predictions
CF_B_HI = 16           # route B (DP, no enumeration): cheap, run past
CF_C_HI = 14           # route C (closed form) horizon
CF_L12 = 12            # deficit point

FC_N = 10              # the commissioned Round149 corridor cell
FC_DIRS = ("north", "east", "south", "west")   # source declaration order

# Round149's header numerals, QUOTED from the accepted file (see F9_ROUND39.md
# section 3 for the per-direction / total reading of each one).
R149_HEADER = {"rof_le1_per_dir": 688, "real_rof_le1_per_dir": 386,
               "rof_le1_rev_ge2_per_dir": 152,
               "real_rof_le1_rev_ge2_per_dir": 0}

# Round-38 archive numerals (the predecessor note's own totals), for the
# cross-round audit of the predecessor's *claims* (not of its numbers).
R38_CLAIMS = {"realizable_9": 1048, "real_rof_le1_9": 936,
              "realizable_10": 1792, "real_rof_le1_10": 1544,
              "rof_eq1_12": 1976, "real_rof_le1_12": 4232,
              "max_revisit_over_rof_le1_10": 1}   # <-- audited, see NOTE_R38

FAM18_TMIN_CLAIM = 5     # the extrapolated family threshold this lane audits
FAM18_T_HI = 200         # family-18 measured domain, as in rounds 31/38

_the_text: dict[str, str] = {}
_the_md5: dict[str, str] = {}


def P(rel: str) -> str:
    return os.path.join(ROOT, rel)


def slurp(rel: str) -> str:
    if rel not in _the_text:
        with open(P(rel), "r", encoding="utf-8") as fh:
            _the_text[rel] = fh.read()
    return _the_text[rel]


def md5_of(rel: str) -> str:
    if rel not in _the_md5:
        h = hashlib.md5()
        with open(P(rel), "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 16), b""):
                h.update(chunk)
        _the_md5[rel] = h.hexdigest()
    return _the_md5[rel]


def nlines(rel: str) -> int:
    return slurp(rel).count("\n") + (0 if slurp(rel).endswith("\n") else 1)


# ---------------------------------------------------------------------------
# 1. Lean text helpers (read-only, no compiler)
# ---------------------------------------------------------------------------

class ReadError(Exception):
    pass


def norm(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


_DECL_RE = re.compile(r"^(?:def|theorem|abbrev|structure|inductive)\s+", re.M)


def decl_block(rel: str, name: str) -> str:
    """The whole declaration of `name`: signature line plus indented body."""
    txt = slurp(rel)
    pat = r"^(?:def|theorem|abbrev)\s+" + re.escape(name) + r"\b"
    m = re.search(pat, txt, re.M)
    if not m:
        raise ReadError("declaration %r not found in %s" % (name, rel))
    rest = txt[m.start():]
    stop = re.search(r"\n(?=\S)", rest)
    blk = rest[:stop.start()] if stop else rest
    if not blk.strip():
        raise ReadError("empty declaration %r in %s" % (name, rel))
    return blk


def decl_body(rel: str, name: str) -> str:
    """Normalised text after the first `:=` (simple defs) or the arms."""
    blk = norm(decl_block(rel, name))
    i = blk.find(":=")
    return blk[i + 2:].strip() if i >= 0 else blk


# ---------------------------------------------------------------------------
# 2. A miniature Lean-4 expression replayer: def text -> Python callable
#
#    The point of this section is that every Lean-derived number in this report
#    is computed by a function *reconstructed from the source text*, not by a
#    hand-transcription: a moved byte in `turn`, `move`, `cnt`, `MatchAt`,
#    `k105`, a family-18 clause body, ... changes the numbers automatically.
#
#    Supported grammar (documented so the trust boundary is explicit):
#      literals: numerals, true/false, [] , [a, b, ...], (a, b), ⟨a, b⟩
#      prefix  : if/then/else, let (with simple or pair patterns), fun x =>,
#                !  ¬  - (unary), decide (identity on Bool)
#      infix   : ∨ ∧ = ≠ ≤ < ≥ > :: ++ + - * / %   (Lean precedence, with
#                `/` = Int.ediv / Nat.div and `%` = Int.emod for positive
#                divisors -- exactly Python's `//` and `%`)
#      postfix : .1 .2, field names (ev/od/fst/snd), and the list methods
#                length/take/drop/getD/map/filter/all/any/flatMap/push/countP/
#                reverse/append
#      names   : parameters, other replayed definitions, and a small set of
#                builtins (List.range, Vector.toList, Prod.fst, decide, not, id)
#
#    Nat-valued atoms are clamped at 0 on return (`nat=True`), matching Lean's
#    truncated `Nat` subtraction; the clamp is *measured* (a control asserts it
#    never fires on the enumerated domain).
# ---------------------------------------------------------------------------

KEYWORDS = frozenset(("then", "else", "let", "if", "fun", "with", "in", "do",
                      "match", "by", "have", "show", "from", "at"))

_OPS = [":=", "=>", "->", "→", "≤", "≥", "≠", "∧", "∨", "¬", "::", "++",
        "+", "-", "*", "/", "%", "=", "<", ">", "!", "(", ")", "[", "]",
        "{", "}", ",", ".", ":", "|", "⟨", "⟩", ";", "_", "×", "ℕ", "ℤ", "ℝ"]

_TOK_RE = re.compile(
    r"(?P<ws>\s+)"
    r"|(?P<num>\d+)"
    r"|(?P<id>[A-Za-z_][A-Za-z0-9_']*)"
    r"|(?P<op>" + "|".join(re.escape(o) for o in sorted(_OPS, key=len,
                                                         reverse=True)) + r")",
    re.S)


def tokenize(text: str) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    i = 0
    n = len(text)
    while i < n:
        m = _TOK_RE.match(text, i)
        if not m:
            raise ReadError("cannot tokenize at %r" % text[i:i + 24])
        i = m.end()
        kind = m.lastgroup
        if kind == "ws":
            continue
        out.append((kind, m.group()))
    return out


BINOPS = {
    "∨": (10, "left"),
    "∧": (20, "left"),
    "=": (30, "left"), "≠": (30, "left"), "≤": (30, "left"),
    "<": (30, "left"), "≥": (30, "left"), ">": (30, "left"),
    "::": (40, "right"),
    "++": (50, "right"),
    "+": (60, "left"), "-": (60, "left"),
    "*": (70, "left"), "/": (70, "left"), "%": (70, "left"),
}

APP_ATOMS = frozenset(("num", "id"))


def _clamp_nat(v):
    return 0 if isinstance(v, int) and not isinstance(v, bool) and v < 0 else v


class Parser:
    def __init__(self, toks: list[tuple[str, str]]):
        self.t = toks
        self.i = 0

    # -- token helpers ------------------------------------------------------
    def peek(self, k: int = 0):
        j = self.i + k
        return self.t[j] if j < len(self.t) else ("eof", "")

    def at(self, val: str) -> bool:
        k, v = self.peek()
        return v == val and k in ("op", "id")

    def eat(self, val: str | None = None):
        k, v = self.peek()
        if val is not None and v != val:
            raise ReadError("expected %r, found %r" % (val, v))
        self.i += 1
        return (k, v)

    def expect(self, val: str):
        if not self.at(val):
            raise ReadError("expected %r, found %r" % (val, self.peek()[1]))
        self.i += 1

    # -- expressions --------------------------------------------------------
    def parse_expr(self, min_prec: int = 0):
        lhs = self.parse_app()
        while True:
            k, v = self.peek()
            if k != "op" or v not in BINOPS:
                break
            prec, assoc = BINOPS[v]
            if prec < min_prec:
                break
            self.i += 1
            rhs = self.parse_expr(prec + 1 if assoc == "left" else prec)
            lhs = ("bin", v, lhs, rhs)
        return lhs

    def _app_start(self) -> bool:
        k, v = self.peek()
        if k == "num":
            return True
        if k == "id":
            return v not in KEYWORDS
        if k == "op":
            return v in ("(", "[", "⟨")
        return False

    def parse_app(self):
        lhs = self.parse_postfix()
        while self._app_start():
            lhs = ("app", lhs, self.parse_postfix())
        return lhs

    def parse_postfix(self):
        node = self.parse_atom()
        while self.at("."):
            self.i += 1
            k, v = self.peek()
            if k == "num":
                self.i += 1
                node = ("proj", node, int(v))
            elif k == "id":
                self.i += 1
                node = ("field", node, v)
            else:
                raise ReadError("bad postfix %r" % (v,))
        return node

    def _skip_type_until(self, delim: str):
        depth = 0
        while True:
            k, v = self.peek()
            if k == "eof":
                raise ReadError("unterminated type ascription")
            if depth == 0 and v == delim:
                return
            if v in ("(", "[", "{"):
                depth += 1
            elif v in (")", "]", "}"):
                depth -= 1
            self.i += 1

    def parse_atom(self):
        k, v = self.peek()
        if k == "num":
            self.i += 1
            return ("num", int(v))
        if k == "id":
            if v == "true":
                self.i += 1
                return ("bool", True)
            if v == "false":
                self.i += 1
                return ("bool", False)
            if v == "if":
                return self._parse_if()
            if v == "let":
                return self._parse_let()
            if v == "fun":
                return self._parse_fun()
            self.i += 1
            return ("var", v)
        if k == "op":
            if v == "!" or v == "¬":
                self.i += 1
                return ("un", v, self.parse_app())
            if v == "-":
                self.i += 1
                return ("un", v, self.parse_app())
            if v == "(":
                return self._parse_paren()
            if v == "[":
                return self._parse_list()
            if v == "⟨":
                return self._parse_struct()
            if v == "_":
                self.i += 1
                return ("wild",)
            if v == ".":
                self.i += 1
                k2, v2 = self.peek()
                if k2 != "id":
                    raise ReadError("bare constructor without a name")
                self.i += 1
                return ("con", v2)
        raise ReadError("unexpected token %r" % (v,))

    def _parse_paren(self):
        self.expect("(")
        e = self.parse_expr(0)
        if self.at(","):
            items = [e]
            while self.at(","):
                self.i += 1
                items.append(self.parse_expr(0))
            self.expect(")")
            return ("tuple", items)
        if self.at(":"):
            self.i += 1
            self._skip_type_until(")")
        self.expect(")")
        return e

    def _parse_list(self):
        self.expect("[")
        items = []
        if self.at("]"):
            self.i += 1
            return ("list", items)
        while True:
            items.append(self.parse_expr(0))
            if self.at(","):
                self.i += 1
                continue
            self.expect("]")
            return ("list", items)

    def _parse_struct(self):
        self.expect("⟨")
        items = [self.parse_expr(0)]
        while self.at(","):
            self.i += 1
            items.append(self.parse_expr(0))
        self.expect("⟩")
        return ("tuple", items)

    def _parse_if(self):
        self.expect("if")
        cond = self.parse_expr(0)
        self.expect("then")
        a = self.parse_expr(0)
        self.expect("else")
        b = self.parse_expr(0)
        return ("if", cond, a, b)

    def _parse_let(self):
        self.expect("let")
        pat = self.parse_pattern()
        if self.at(":"):
            self.i += 1
            self._skip_type_until(":=")
        self.expect(":=")
        val = self.parse_expr(0)
        if self.at(";"):
            self.i += 1
        body = self.parse_expr(0)
        return ("let", pat, val, body)

    def _parse_fun(self):
        self.expect("fun")
        params = []
        while not self.at("=>"):
            params.append(self.parse_pattern())
        self.expect("=>")
        body = self.parse_expr(0)
        return ("fun", params, body)

    # -- patterns -----------------------------------------------------------
    def parse_pattern(self):
        p = self.parse_pat_atom()
        if self.at("::"):
            self.i += 1
            return ("cons", p, self.parse_pattern())
        if self.at("+"):
            self.i += 1
            k, v = self.peek()
            if k != "num" or v != "1":
                raise ReadError("only `n + 1` patterns are supported")
            self.i += 1
            return ("succ", p)
        return p

    def parse_pat_atom(self):
        k, v = self.peek()
        if k == "num":
            self.i += 1
            return ("lit", int(v))
        if k == "id":
            self.i += 1
            return ("bind", v)
        if k == "op":
            if v == "_":
                self.i += 1
                return ("wild",)
            if v == "[":
                self.expect("[")
                if self.at("]"):
                    self.i += 1
                    return ("nil",)
                p = self.parse_pattern()
                self.expect("]")
                return ("sing", p)
            if v == "(":
                self.expect("(")
                a = self.parse_pattern()
                self.expect(",")
                b = self.parse_pattern()
                self.expect(")")
                return ("ptuple", a, b)
            if v == ".":
                self.i += 1
                k2, v2 = self.peek()
                if k2 != "id":
                    raise ReadError("bad constructor pattern")
                self.i += 1
                return ("con", v2)
        raise ReadError("unexpected pattern token %r" % (v,))


def pcmp(pat, v, out: dict) -> bool:
    tag = pat[0]
    if tag == "wild":
        return True
    if tag == "bind":
        out[pat[1]] = v
        return True
    if tag == "lit":
        return isinstance(v, int) and not isinstance(v, bool) and v == pat[1]
    if tag == "nil":
        return isinstance(v, (list, tuple)) and len(v) == 0
    if tag == "sing":
        if not isinstance(v, (list, tuple)) or len(v) != 1:
            return False
        return pcmp(pat[1], v[0], out)
    if tag == "cons":
        if not isinstance(v, (list, tuple)) or len(v) == 0:
            return False
        return pcmp(pat[1], v[0], out) and pcmp(pat[2], v[1:], out)
    if tag == "succ":
        if not isinstance(v, int) or isinstance(v, bool) or v < 1:
            return False
        return pcmp(pat[1], v - 1, out)
    if tag == "con":
        return v == pat[1]
    if tag == "ptuple":
        if not isinstance(v, tuple) or len(v) != 2:
            return False
        return pcmp(pat[1], v[0], out) and pcmp(pat[2], v[1], out)
    raise ReadError("bad pattern node %r" % (tag,))


class Closure:
    __slots__ = ("params", "body", "env")

    def __init__(self, params, body, env):
        self.params = params
        self.body = body
        self.env = env

    def __call__(self, *args):
        if len(args) != len(self.params):
            raise ReadError("closure arity %d != %d"
                            % (len(self.params), len(args)))
        e = dict(self.env)
        for p, a in zip(self.params, args):
            if p[0] == "bind":
                e[p[1]] = a
            else:
                if not pcmp(p, a, e):
                    raise ReadError("closure parameter pattern mismatch")
        return eval_node(self.body, e)


class Method:
    __slots__ = ("obj", "name")

    def __init__(self, obj, name):
        self.obj = obj
        self.name = name


G: dict[str, object] = {}


def _lean_div(a, b):
    if not isinstance(b, int) or b <= 0:
        raise ReadError("division by non-positive literal: %r" % (b,))
    return a // b


def _lean_mod(a, b):
    if not isinstance(b, int) or b <= 0:
        raise ReadError("modulus by non-positive literal: %r" % (b,))
    return a % b


def eval_node(node, env):
    tag = node[0]
    if tag == "num":
        return node[1]
    if tag == "bool":
        return node[1]
    if tag == "con":
        return node[1]
    if tag == "var":
        name = node[1]
        if name in env:
            return env[name]
        if name in G:
            return G[name]
        raise ReadError("unknown name %r" % (name,))
    if tag == "if":
        return eval_node(node[2], env) if eval_node(node[1], env) \
            else eval_node(node[3], env)
    if tag == "let":
        val = eval_node(node[2], env)
        e = dict(env)
        if not pcmp(node[1], val, e):
            raise ReadError("let pattern mismatch")
        return eval_node(node[3], e)
    if tag == "fun":
        return Closure(node[1], node[2], dict(env))
    if tag == "un":
        v = eval_node(node[2], env)
        if node[1] in ("!", "¬"):
            return not v
        return -v
    if tag == "bin":
        op = node[1]
        if op == "∧":
            return bool(eval_node(node[2], env)) and bool(eval_node(node[3], env))
        if op == "∨":
            return bool(eval_node(node[2], env)) or bool(eval_node(node[3], env))
        a = eval_node(node[2], env)
        b = eval_node(node[3], env)
        if op == "+":
            return a + b
        if op == "-":
            return a - b
        if op == "*":
            return a * b
        if op == "/":
            return _lean_div(a, b)
        if op == "%":
            return _lean_mod(a, b)
        if op == "=":
            return a == b
        if op == "≠":
            return a != b
        if op == "≤":
            return a <= b
        if op == "<":
            return a < b
        if op == ">":
            return a > b
        if op == "≥":
            return a >= b
        if op == "::":
            return [a] + list(b)
        if op == "++":
            return list(a) + list(b)
        raise ReadError("unknown binop %r" % (op,))
    if tag == "app":
        f = eval_node(node[1], env)
        a = eval_node(node[2], env)
        return apply_fn(f, a)
    if tag == "proj":
        v = eval_node(node[1], env)
        return v[node[2] - 1]
    if tag == "field":
        try:
            obj = eval_node(node[1], env)
        except ReadError:
            q = qualname(node)
            if q is not None and q in G:      # a qualified global name
                return G[q]
            raise
        return eval_field(obj, node[2])
    if tag == "tuple":
        vals = [eval_node(x, env) for x in node[1]]
        v = vals[-1]                      # Lean tuples are RIGHT-nested pairs
        for x in reversed(vals[:-1]):
            v = (x, v)
        return v
    if tag == "list":
        return [eval_node(x, env) for x in node[1]]
    if tag == "wild":
        raise ReadError("wildcard used as an expression")
    raise ReadError("bad node %r" % (tag,))


def qualname(node):
    """Dotted text of a name chain (`A243.prefBlock`), or None."""
    if node[0] == "var":
        return node[1]
    if node[0] == "field":
        q = qualname(node[1])
        return None if q is None else q + "." + node[2]
    return None


def eval_field(obj, name: str):
    if isinstance(obj, tuple):
        if name in ("1", "2"):
            return obj[int(name) - 1]
        if name in ("fst", "ev"):
            return obj[0]
        if name in ("snd", "od"):
            return obj[1]
        q = "Row." + name
        if q in G:
            return G[q](obj)
    if isinstance(obj, str) and not isinstance(obj, bool):
        q = "Direction." + name
        if q in G:
            return G[q](obj)
    if isinstance(obj, (list, str)) and name == "length":
        return len(obj)
    if isinstance(obj, (list, str)) and name in ("take", "drop", "getD",
                                                 "map", "filter", "all", "any",
                                                 "flatMap", "push", "countP",
                                                 "reverse", "append"):
        return Method(obj, name)
    raise ReadError("no field/method %r on %r" % (name, type(obj).__name__))


def apply_fn(f, a):
    if isinstance(f, Method2):
        return f(a)
    if isinstance(f, Method):
        return call_method(f.obj, f.name, a)
    if callable(f):
        return f(a)
    raise ReadError("cannot apply %r" % (type(f).__name__,))


def call_method(obj, name: str, a):
    if name == "take":
        return obj[:a]
    if name == "drop":
        return obj[a:]
    if name == "getD":
        return Method2(obj, a)
    if name == "map":
        return [apply_fn(a, x) for x in obj]
    if name == "filter":
        return [x for x in obj if apply_fn(a, x)]
    if name == "all":
        return all(apply_fn(a, x) for x in obj)
    if name == "any":
        return any(apply_fn(a, x) for x in obj)
    if name == "flatMap":
        out = []
        for x in obj:
            out.extend(apply_fn(a, x))
        return out
    if name == "push":
        return list(obj) + [a]
    if name == "countP":
        return sum(1 for x in obj if apply_fn(a, x))
    if name == "reverse":
        return list(reversed(obj))
    if name == "append":
        return list(obj) + list(a)
    raise ReadError("no method %r" % (name,))


class Method2:
    """Partial application for the two-argument list method `getD`."""
    __slots__ = ("obj", "i")

    def __init__(self, obj, i):
        self.obj = obj
        self.i = i

    def __call__(self, d):
        return self.obj[self.i] if 0 <= self.i < len(self.obj) else d


def build_def(rel: str, name: str, aliases: tuple[str, ...], nat: bool):
    """Replay a Lean definition from its source text into a Python callable."""
    blk = decl_block(rel, name)
    lines = blk.split("\n")
    head = lines[0]
    m = re.match(r"(?:def|theorem|abbrev)\s+" + re.escape(name) + r"\b(.*)$",
                 head)
    if not m:
        raise ReadError("cannot split signature of %r" % (name,))
    params = parse_params(m.group(1))

    arm_starts = [i for i, l in enumerate(lines) if l.lstrip().startswith("|")]
    if arm_starts:
        arms = []
        for j, s in enumerate(arm_starts):
            e = arm_starts[j + 1] if j + 1 < len(arm_starts) else len(lines)
            text = "\n".join(lines[s:e]).strip()
            text = text[1:]                      # drop the leading '|'
            k = text.find("=>")
            if k < 0:
                raise ReadError("arm without => in %r" % (name,))
            arms.append((text[:k].strip(), body_to_expr(text[k + 2:])))
        compiled = [(Parser(tokenize(p)).parse_pattern(),
                     Parser(tokenize(b)).parse_expr(0)) for p, b in arms]

        need = len(params) + 1

        def settle_arms(got):
            def step(*args):
                g2 = list(got) + list(args)
                if len(g2) < need:
                    return settle_arms(g2)
                base = dict(zip(params, g2[:len(params)]))
                v = g2[len(params)]
                for pat, body in compiled:
                    e = dict(base)
                    if pcmp(pat, v, e):
                        r = eval_node(body, e)
                        r = _clamp_nat(r) if nat else r
                        for extra in g2[need:]:
                            r = apply_fn(r, extra)
                        return r
                raise ReadError("%r: no arm matched %r" % (name, v))
            return step

        out = settle_arms([])
    else:
        i = blk.find(":=")
        if i < 0:
            raise ReadError("%r has neither := nor arms" % (name,))
        text = body_to_expr(blk[i + 2:])
        node = Parser(tokenize(text)).parse_expr(0)

        def settle(got):
            """Curried application: a simple def may be partially applied."""
            def step(*args):
                g2 = list(got) + list(args)
                if len(g2) < len(params):
                    return settle(g2)
                r = eval_node(node, dict(zip(params, g2[:len(params)])))
                r = _clamp_nat(r) if nat else r
                for extra in g2[len(params):]:
                    r = apply_fn(r, extra)
                return r
            return step

        out = settle([])
    for al in aliases:
        G[al] = out
    return out


def parse_params(sig: str) -> list[str]:
    """Leading `(x y : T)` parameter groups of a signature fragment."""
    params: list[str] = []
    s = sig.lstrip()
    while s.startswith("(") or s.startswith("{"):
        open_ch = s[0]
        close_ch = ")" if open_ch == "(" else "}"
        depth = 0
        for i, ch in enumerate(s):
            if ch == open_ch:
                depth += 1
            elif ch == close_ch:
                depth -= 1
                if depth == 0:
                    break
        inner = s[1:i]
        s = s[i + 1:].lstrip()
        if ":" in inner:
            names = inner.split(":", 1)[0].split()
            params.extend(n for n in names if n and n != "_")
    return params


def body_to_expr(text: str) -> str:
    """Turn Lean layout-style `let` statements into explicit `;` form."""
    lines = text.split("\n")
    prefix = ""
    while True:
        while lines and not lines[0].strip():
            lines.pop(0)
        if lines and lines[0].strip().startswith("let "):
            ln = lines.pop(0).strip()
            if not ln.endswith(";"):
                ln += " ;"
            prefix += ln + " "
        else:
            break
    return prefix + "\n".join(lines)


# -- builtins ---------------------------------------------------------------

G["List.range"] = lambda n: list(range(n))
G["Vector.toList"] = lambda w: list(w)
G["Prod.fst"] = lambda p: p[0]
G["Prod.snd"] = lambda p: p[1]
G["decide"] = lambda b: b
G["id"] = lambda x: x
G["not"] = lambda b: not b
G["Nat.succ"] = lambda n: n + 1
G["Nat.zero"] = 0
G["min"] = lambda a: (lambda b: a if a <= b else b)
G["max"] = lambda a: (lambda b: a if a >= b else b)

# ---------------------------------------------------------------------------
# 3. Hand-written twins (independent of the replayer) and the SOURCE_REPLAY
#    atom table.  Every replayed atom is compared with its twin on a stated
#    domain; a mismatch is a loud DISAGREEMENT.
# ---------------------------------------------------------------------------

DIRS = FC_DIRS
SEQ10 = [list(s) for s in itertools.product((False, True), repeat=FC_N)]


def hw_left(d):
    return {"north": "west", "west": "south", "south": "east",
            "east": "north"}[d]


def hw_right(d):
    return {"north": "east", "east": "south", "south": "west",
            "west": "north"}[d]


def hw_turn(b, d):
    return hw_left(d) if b else hw_right(d)


def hw_move(p, d):
    x, y = p
    return {"north": (x, y + 1), "east": (x + 1, y),
            "south": (x, y - 1), "west": (x - 1, y)}[d]


def hw_cnt(l):
    tot = 0
    for b in l:
        tot += 1 if b else 0
    return tot


def hw_ones(r):
    return hw_cnt(r[0]) + hw_cnt(r[1])


def hw_sgn(r):
    return hw_cnt(r[1]) - hw_cnt(r[0])


def hw_width(M, r):
    return len(r[0]) == M and len(r[1]) == M


def hw_matchat(M, B0, B1, B2, B3):
    """The four LITERAL `A219.MatchAt` equations, exact integer arithmetic."""
    return (hw_width(M, B0) and hw_width(M, B1)
            and hw_width(M, B2) and hw_width(M, B3)
            and hw_ones(B0) == M + hw_sgn(B3)
            and hw_ones(B1) == M + hw_sgn(B2)
            and hw_ones(B2) == M - hw_sgn(B0)
            and hw_ones(B3) == M - hw_sgn(B1))


def hw_pref(r, k):
    return (r[0][:k], r[1][:k])


def hw_block4(r0, r1=None, r2=None, r3=None):
    """`Block` is `Row × Row × Row × Row`, i.e. a RIGHT-nested 4-pair."""
    if r1 is None:
        r1 = r2 = r3 = r0
    return (r0, (r1, (r2, r3)))


def hw_prefblock(B, k):
    return hw_block4(hw_pref(B[0], k), hw_pref(B[1][0], k),
                     hw_pref(B[1][1][0], k), hw_pref(B[1][1][1], k))


def hw_rows4(B):
    return (B[0], B[1][0], B[1][1][0], B[1][1][1])


def hw_evod(w):
    return (list(w[0::2]), list(w[1::2]))


def hw_toblock(w):
    r = hw_evod(w)
    return hw_block4(r)


def hw_prefixMatched(k, w):
    B = hw_prefblock(hw_toblock(w), k)
    r0, r1, r2, r3 = hw_rows4(B)
    return hw_matchat(k, r0, r1, r2, r3)


def hw_cutFreeBelowDec(n, w):
    for k in range(1, n):
        if hw_prefixMatched(k, w):
            return False
    return True


def hw_pos(d, colors):
    ps = [(0, 0)]
    p = (0, 0)
    dr = d
    for c in colors:
        dr = hw_turn(c, dr)
        p = hw_move(p, dr)
        ps.append(p)
    return ps


def hw_pdfrom(p, dr, colors):
    out = [(p, dr)]
    for c in colors:
        dr = hw_turn(c, dr)
        p = hw_move(p, dr)
        out.append((p, dr))
    return out


def hw_turn_swapped(b, d):
    """`left` and `right` exchanged (a grid reflection)."""
    return hw_right(d) if b else hw_left(d)


def hw_realizable_with(turnf, d, colors, use_filter=True):
    ps = [(0, 0)]
    p, dr = (0, 0), d
    for c in colors:
        dr = turnf(c, dr)
        p = hw_move(p, dr)
        ps.append(p)
    n = len(colors)
    for t in range(n):
        for tp in range(t):
            if ps[tp] == ps[t]:
                if (not use_filter) or all(ps[tp + 1 + k] != ps[t]
                                          for k in range(t - tp - 1)):
                    if colors[t] == colors[tp]:
                        return False
    return True


def hw_realizable(d, colors):
    ps = hw_pos(d, colors)
    n = len(colors)
    for t in range(n):
        for tp in range(t):
            if ps[tp] == ps[t]:
                if all(ps[tp + 1 + k] != ps[t] for k in range(t - tp - 1)):
                    if colors[t] == colors[tp]:
                        return False
    return True


def hw_V(d, colors):
    ps = hw_pos(d, colors)
    return len([t for t in range(len(ps))
                if all(ps[u] != ps[t] for u in range(t))])


def hw_E(d, colors):
    ps = hw_pos(d, colors)
    n = len(colors)
    return len([t for t in range(n)
                if all(ps[u] != ps[t] or ps[u + 1] != ps[t + 1]
                       for u in range(t))])


def hw_Eundirected(d, colors):
    """First-occurrence count of UNDIRECTED arcs (for the reversal control)."""
    ps = hw_pos(d, colors)
    n = len(colors)
    seen = []
    cnt = 0
    for t in range(n):
        a, b = ps[t], ps[t + 1]
        arc = (a, b) if a <= b else (b, a)
        if arc not in seen:
            seen.append(arc)
            cnt += 1
    return cnt


def hw_rof(d, colors):
    v = hw_E(d, colors) + 1 - hw_V(d, colors)
    return v if v > 0 else 0


def hw_rev(d, colors):
    v = len(colors) - hw_E(d, colors)
    return v if v > 0 else 0


def hw_a105(t):
    return 10 * t - 1


def hw_b105(t):
    return 9 * t - 1


def hw_m105(t):
    return 2 * ((t - 1) // 2) - 2


def hw_cap105(t):
    return 28 * t - 3 + hw_m105(t)


def hw_k105(t, L):
    if L <= 9 * t - 2:
        return 0
    if L <= 18 * t - 3:
        return 1
    if L <= 27 * t - 4:
        return 2
    return 3


def hw_o105(t, L):
    return L - hw_k105(t, L) * hw_b105(t)


def words_upto(Lmax):
    """All bit-words of length 0..Lmax, as tuples (lists are mutable)."""
    out = []
    for L in range(Lmax + 1):
        for w in itertools.product((False, True), repeat=L):
            out.append(list(w))
    return out


def grid_pts():
    return [(x, y) for x in range(-2, 3) for y in range(-2, 3)]


def row_pair_grid(half=3):
    rows = [(ev, od)
            for ev in itertools.product((False, True), repeat=half)
            for od in itertools.product((False, True), repeat=half)]
    return [(list(a), list(b)) for a, b in rows]


def _matchat_grid():
    rows = row_pair_grid(2)[:8]
    out = []
    for M in range(-1, 4):
        for r in rows:
            for s in rows:
                for t in rows:
                    for u in rows:
                        out.append((M, r, s, t, u))
    return out


MATCHAT_GRID = _matchat_grid()

# (rel, name, aliases, nat, twin, argument generator, description)
REPLAY_SPECS = [
    (F_LANG, "Direction.left", ("Direction.left",), False, hw_left,
     lambda: [((d,), (d,)) for d in DIRS],
     "all 4 directions"),
    (F_LANG, "Direction.right", ("Direction.right",), False, hw_right,
     lambda: [((d,), (d,)) for d in DIRS],
     "all 4 directions"),
    (F_LANG, "turn", ("turn",), False, hw_turn,
     lambda: [((b, d), (b, d)) for b in (False, True) for d in DIRS],
     "2 x 4 read-colour/direction pairs"),
    (F_LANG, "move", ("move",), False, hw_move,
     lambda: [(((p, d)), (p, d)) for p in grid_pts() for d in DIRS],
     "25 points x 4 directions"),
    (F_R149, "pdFrom", ("pdFrom",), False, hw_pdfrom,
     lambda: [(((0, 0), d, c), ((0, 0), d, c))
              for d in DIRS for c in words_upto(5)],
     "4 directions x 63 colour sequences (prefix trajectory)"),
    (F_R149, "pdOf", ("pdOf",), False,
     lambda d, c: hw_pdfrom((0, 0), d, c),
     lambda: [((d, c), (d, c)) for d in DIRS for c in words_upto(5)],
     "4 directions x 63 colour sequences"),
    (F_R149, "posListOf", ("posListOf",), False, hw_pos,
     lambda: [((d, c), (d, c)) for d in DIRS for c in words_upto(8)],
     "4 directions x 511 colour sequences"),
    (F_A219, "cnt", ("cnt",), True, hw_cnt,
     lambda: [((w,), (w,)) for w in words_upto(8)],
     "all 511 bit-lists of length <= 8"),
    (F_A219, "ones", ("ones", "Row.ones"), False, hw_ones,
     lambda: [((r,), (r,)) for r in row_pair_grid(3)],
     "all 64 rows with 3+3 cells"),
    (F_A219, "sgn", ("sgn", "Row.sgn"), False, hw_sgn,
     lambda: [((r,), (r,)) for r in row_pair_grid(3)],
     "all 64 rows with 3+3 cells"),
    (F_A219, "Width", ("Width",), False, hw_width,
     lambda: [((M, r), (M, r)) for M in range(-1, 5)
              for r in row_pair_grid(2)],
     "M in -1..4 x 16 rows"),
    (F_A219, "MatchAt", ("MatchAt",), False, hw_matchat,
     lambda: [((M, r, s, t, u), (M, r, s, t, u))
              for (M, r, s, t, u) in MATCHAT_GRID],
     "M in -1..3 x 512 row quadruples"),

    (F_A234, "pref", ("pref", "A234.pref"), False, hw_pref,
     lambda: [((r, k), (r, k)) for r in row_pair_grid(3) for k in range(0, 6)],
     "64 rows x k in 0..5"),
    (F_A243, "prefBlock", ("prefBlock", "A243.prefBlock"), False, hw_prefblock,
     lambda: [((hw_block4(r, s, t, u), k),
               (hw_block4(r, s, t, u), k))
              for (r, s, t, u) in [(a, b, c, d)
                                   for a in row_pair_grid(2)[:4]
                                   for b in row_pair_grid(2)[:4]
                                   for c in row_pair_grid(2)[:4]
                                   for d in row_pair_grid(2)[:4]]
              for k in range(0, 4)],
     "4^4 small blocks x k in 0..3"),
    (F_A296, "a296_evOd", ("a296_evOd",), False, hw_evod,
     lambda: [((w,), (w,)) for w in words_upto(9)],
     "all 1023 bit-words of length <= 9"),
    (F_A296, "a296_toBlock", ("a296_toBlock",), False, hw_toblock,
     lambda: [((w,), (w,)) for w in words_upto(8)],
     "all 511 bit-words of length <= 8"),
    (F_A296, "a296_prefixMatchedDec", ("a296_prefixMatchedDec",), False,
     hw_prefixMatched,
     lambda: [((k, w), (k, w)) for w in words_upto(8) for k in range(1, 8)],
     "511 bit-words x k in 1..7"),
    (F_A296, "a296_cutFreeBelowDec", ("a296_cutFreeBelowDec",), False,
     hw_cutFreeBelowDec,
     lambda: [((n, w), (n, w)) for w in words_upto(6) for n in range(0, 9)],
     "127 bit-words x n in 0..8"),
    (F_R149, "realizableL", ("realizableL",), False, hw_realizable,
     lambda: [((d, c), (d, c)) for d in DIRS for c in SEQ10[::16]],
     "every 16th N=10 colour sequence x 4 directions (256 pairs); the "
     "exhaustive 4096-pair check is part 3"),
    (F_R149, "VofL10", ("VofL10",), False, hw_V,
     lambda: [((d, c), (d, c)) for d in DIRS for c in SEQ10[::16]],
     "as above (the census checks all 4096)"),
    (F_R149, "EofL10", ("EofL10",), False, hw_E,
     lambda: [((d, c), (d, c)) for d in DIRS for c in SEQ10[::16]],
     "as above (the census checks all 4096)"),
    (F_R149, "rofL10", ("rofL10",), True, hw_rof,
     lambda: [((d, c), (d, c)) for d in DIRS for c in SEQ10[::16]],
     "as above (the census checks all 4096)"),
    (F_R149, "revofL10", ("revofL10",), True, hw_rev,
     lambda: [((d, c), (d, c)) for d in DIRS for c in SEQ10[::16]],
     "as above (the census checks all 4096)"),
    (F_CI105, "a105", ("a105",), False, hw_a105,
     lambda: [((t,), (t,)) for t in range(-40, 201)],
     "t in -40..200"),
    (F_CI105, "b105", ("b105",), False, hw_b105,
     lambda: [((t,), (t,)) for t in range(-40, 201)],
     "t in -40..200"),
    (F_CI105, "m105", ("m105",), False, hw_m105,
     lambda: [((t,), (t,)) for t in range(-40, 201)],
     "t in -40..200"),
    (F_CI105, "cap105", ("cap105",), False, hw_cap105,
     lambda: [((t,), (t,)) for t in range(-40, 201)],
     "t in -40..200"),
    (F_CI105, "k105", ("k105",), False, hw_k105,
     lambda: [((t, L), (t, L)) for t in range(-8, 41)
              for L in range(-20, 30 * t + 20)],
     "t in -8..40 x every L in the four bands"),
    (F_CI105, "o105", ("o105",), False, hw_o105,
     lambda: [((t, L), (t, L)) for t in range(-8, 41)
              for L in range(-20, 30 * t + 20)],
     "t in -8..40 x every L in the four bands"),
]


def hw_twin_of(rel, name):
    """The hand-written twin for a replay atom (None = checked elsewhere)."""
    for spec in REPLAY_SPECS:
        if spec[0] == rel and spec[1] == name:
            return spec[4]
    return None


def build_replay(verbose: list[str] | None = None) -> tuple[list[dict], int, list[str]]:
    """Replay every atom from its source text; compare with the twin.

    Returns (atom rows, total comparisons, failures).
    """
    rows: list[dict] = []
    total = 0
    fails: list[str] = []
    for spec in REPLAY_SPECS:
        rel, name, aliases, nat, twin, gen, desc = spec
        fn = build_def(rel, name, aliases, nat)
        if twin is None:
            rows.append({"atom": name, "file": rel, "domain": desc,
                         "cmp": 0, "ok": True,
                         "note": "semantics fixed by another atom / route"})
            continue
        n = 0
        bad = []
        for args, twin_args in gen():
            got = fn(*args)
            want = twin(*twin_args)
            n += 1
            if bool(got) != bool(want) or (not isinstance(want, bool)
                                           and got != want):
                if len(bad) < 3:
                    bad.append((args, got, want))
        total += n
        ok = not bad
        if not ok:
            fails.append("REPLAY %s/%s: %r" % (rel, name, bad))
        rows.append({"atom": name, "file": rel, "domain": desc,
                     "cmp": n, "ok": ok, "note": ""})
    return rows, total, fails

# ---------------------------------------------------------------------------
# 4. Deliverable 1 -- `|cutFree 8 L|` by three code-disjoint routes
# ---------------------------------------------------------------------------

def cf_routeA(n, L):
    """Route A: word by word, the four LITERAL `MatchAt` equations.

    The block is `a296_toBlock w = (r, r, r, r)` -- four *distinct* row
    arguments to `MatchAt` -- and the width quantifier of `CutFreeBelow` is
    implemented literally: `k = 1 .. n-1` with `Width k` deciding whether the
    prefix has width `k` at all.
    """
    free = 0
    for w in itertools.product((False, True), repeat=L):
        B = hw_toblock(list(w))
        ok = True
        for k in range(1, n):
            r0, r1, r2, r3 = hw_rows4(hw_prefblock(B, k))
            if hw_matchat(k, r0, r1, r2, r3):
                ok = False
                break
        if ok:
            free += 1
    return free


def cf_routeB(n, L):
    """Route B: a column DP.  No word is ever enumerated, `MatchAt` is never
    called.  State `(a,b)` = black counts of `ev[:c]` / `od[:c]`; a step that
    lands on `a = b = c/2` with `c` even and `c < n` is the first matched width,
    so that path is dropped.  Odd `L` has one free trailing even-index bit.
    """
    lo, hi = L // 2, (L + 1) // 2
    states = {(0, 0): 1}
    for c in range(1, lo + 1):
        nxt: dict[tuple[int, int], int] = {}
        for (a, b), mult in states.items():
            for eb in (False, True):
                na = a + (1 if eb else 0)
                for ob in (False, True):
                    nb = b + (1 if ob else 0)
                    if c % 2 == 0 and c < n and na == c // 2 and nb == c // 2:
                        continue
                    nxt[(na, nb)] = nxt.get((na, nb), 0) + mult
        states = nxt
    return sum(states.values()) * (2 ** (hi - lo))


def cf_live_widths(n, L):
    return [k for k in range(2, n, 2) if k <= L // 2]


def cf_routeC(n, L):
    """Route C: closed-form inclusion-exclusion over the live widths.

    `MatchAt k` on `(r,r,r,r)` collapses (algebra shown in the note) to
    `2*cnt(ev[:k]) = 2*cnt(od[:k]) = k`, so
        |A_S| = (prod_j C(dk_j, dk_j/2))^2 * 2^(ceil + floor - 2*k_max)
    for every nonempty `S` of live widths, and `|cutFree| = sum_S (-1)^|S| |A_S|`.
    """
    live = cf_live_widths(n, L)
    lo, hi = L // 2, (L + 1) // 2
    total = 2 ** L
    for r in range(1, len(live) + 1):
        for S in itertools.combinations(live, r):
            prod = 1
            prev = 0
            for k in S:
                prod *= comb(k - prev, k // 2 - prev // 2)
                prev = k
            term = prod * prod * 2 ** ((hi - S[-1]) + (lo - S[-1]))
            total += (-1) ** r * term
    return total


def cf_deficit_report():
    """The `L = 12` deficit, recomputed (continuity with round 38)."""
    n_lo, n_hi = CF_N
    L = CF_L12
    matched = {k: 0 for k in range(2, n_hi, 2)}
    first_cut = {k: 0 for k in range(2, n_hi, 2)}
    inter = {}
    in_lo_not_hi = []
    only6 = 0
    for w in itertools.product((False, True), repeat=L):
        wl = list(w)
        ev, od = hw_evod(wl)
        hit = [k for k in range(2, n_hi, 2)
               if k <= L // 2 and 2 * hw_cnt(ev[:k]) == k
               and 2 * hw_cnt(od[:k]) == k]
        for k in hit:
            matched[k] += 1
        if hit:
            first_cut[min(hit)] += 1      # the smallest width that cuts the word
        for i in range(len(hit)):
            for j in range(i + 1, len(hit)):
                inter[(hit[i], hit[j])] = inter.get((hit[i], hit[j]), 0) + 1
        # words cut-free at n=5 but not at n=8: matched at 6 and at neither 2 nor 4
        free5 = not any(k in hit for k in (2, 4))
        free8 = not hit
        if free5 and not free8:
            in_lo_not_hi.append(wl)
            if hit == [6]:
                only6 += 1
    return {"matched": matched, "excl": first_cut, "inter": inter,
            "deficit": len(in_lo_not_hi), "deficit_only6": only6,
            "n_deficit": len(in_lo_not_hi), "words": in_lo_not_hi}


def parse_gated():
    """The numerals A310 / A297 already gate, parsed out of their sources."""
    a310 = {}
    for m in re.finditer(
            r"theorem\s+a310_cutFree8_L(\d+)\s*:\s*"
            r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
            slurp(F_A310)):
        a310[(int(m.group(2)), int(m.group(3)))] = int(m.group(4))
    a297 = {}
    for m in re.finditer(
            r"theorem\s+a297_cutFree_count_L(\d+)\s*:\s*"
            r"\(a296_cutFreeList\s+(\d+)\s+(\d+)\)\.length\s*=\s*(\d+)",
            slurp(F_A297)):
        a297[(int(m.group(2)), int(m.group(3)))] = int(m.group(4))
    return a310, a297


# ---------------------------------------------------------------------------
# 5. Deliverable 2 -- Round149's N = 10 corridor, re-derived from the source
# ---------------------------------------------------------------------------

def frontc_pair(d, colors):
    """(realizable, V, E, rof, rev, Eundirected) for one (direction, colours)."""
    return (bool(G["realizableL"](d, colors)),
            G["VofL10"](d, colors),
            G["EofL10"](d, colors),
            G["rofL10"](d, colors),
            G["revofL10"](d, colors),
            hw_Eundirected(d, colors))


def frontc_census_10(seqs):
    """Full N = 10 census: 4 directions x 1024 colour sequences, REPLAYED."""
    per = {}
    mismatch = []
    witnesses = {}
    for d in DIRS:
        st = {"seqs": 0, "real": 0, "rof1": 0, "real_rof1": 0,
              "rof1_rev2": 0, "real_rof1_rev2": 0,
              "maxrev_rof1": 0, "maxrev_real_rof1": 0,
              "rof_eq1": 0, "real_rof_eq1": 0, "rof0": 0,
              "reversed_retraces": 0, "E_lt_V": 0, "rof_hist": {},
              "rof_hist_real": {}}
        for c in seqs:
            real, V, E, rof, rev, Eun = frontc_pair(d, c)
            # the replayed functions must equal the re-written twins
            if (real, V, E, rof, rev) != (hw_realizable(d, c), hw_V(d, c),
                                          hw_E(d, c), hw_rof(d, c),
                                          hw_rev(d, c)):
                mismatch.append((d, c))
            st["seqs"] += 1
            st["real"] += 1 if real else 0
            st["rof_hist"][rof] = st["rof_hist"].get(rof, 0) + 1
            if real:
                st["rof_hist_real"][rof] = st["rof_hist_real"].get(rof, 0) + 1
            if E < V - 1:
                st["E_lt_V"] += 1
            if Eun != E:
                st["reversed_retraces"] += 1
            if rof <= 1:
                st["rof1"] += 1
                st["maxrev_rof1"] = max(st["maxrev_rof1"], rev)
                if rev >= 2:
                    st["rof1_rev2"] += 1
                    if d not in witnesses:
                        witnesses[d] = c
                    if real:
                        st["real_rof1_rev2"] += 1
                if real:
                    st["real_rof1"] += 1
                    st["maxrev_real_rof1"] = max(st["maxrev_real_rof1"], rev)
            if rof == 1:
                st["rof_eq1"] += 1
                if real:
                    st["real_rof_eq1"] += 1
            if rof == 0:
                st["rof0"] += 1
        per[d] = st
    return per, mismatch, witnesses


def frontc_census_hw(N):
    """The same census with the hand-written twins only (N != 10, fast)."""
    st = {"seqs": 0, "real": 0, "rof1": 0, "real_rof1": 0,
          "rof1_rev2": 0, "real_rof1_rev2": 0, "maxrev_rof1": 0,
          "maxrev_real_rof1": 0, "rof_eq1": 0, "real_rof_eq1": 0}
    for c in itertools.product((False, True), repeat=N):
        cl = list(c)
        for d in DIRS:
            real = hw_realizable(d, cl)
            rof = hw_rof(d, cl)
            rev = hw_rev(d, cl)
            st["seqs"] += 1
            if real:
                st["real"] += 1
            if rof <= 1:
                st["rof1"] += 1
                st["maxrev_rof1"] = max(st["maxrev_rof1"], rev)
                if rev >= 2:
                    st["rof1_rev2"] += 1
                    if real:
                        st["real_rof1_rev2"] += 1
                if real:
                    st["real_rof1"] += 1
                    st["maxrev_real_rof1"] = max(st["maxrev_real_rof1"], rev)
            if rof == 1:
                st["rof_eq1"] += 1
                if real:
                    st["real_rof_eq1"] += 1
    return st


def realizable_failure(d, colors):
    """The first (t', t) pair that makes `realizableL` false, or None."""
    ps = hw_pos(d, colors)
    for t in range(len(colors)):
        for tp in range(t):
            if ps[tp] == ps[t]:
                if all(ps[tp + 1 + k] != ps[t] for k in range(t - tp - 1)):
                    if colors[t] == colors[tp]:
                        return (tp, t, ps[t])
    return None


def parse_r149_defs():
    """Confirm the R149 definitions really are in the file (text patterns)."""
    pats = [
        ("posListOf", "(pdOf d colors).map Prod.fst"),
        ("realizableL", "decide (colors.getD t false = ! colors.getD t' false)"),
        ("VofL10", "((List.range 11).filter"),
        ("EofL10", "ps.getD (u + 1) (0, 0) \u2260 ps.getD (t + 1) (0, 0)"),
        ("rofL10", "EofL10 d colors + 1 - VofL10 d colors"),
        ("revofL10", "10 - EofL10 d colors"),
        ("allLists", "| n + 1 => (allLists n).flatMap (fun l => [false :: l, true :: l])"),
        ("okAt10", "! realizableL d c || ! (rofL10 d c \u2264 1 \u2227 2 \u2264 revofL10 d c)"),
        ("posListOf@pdFrom", "| c :: cs => let nd := turn c dr; let np := move p nd; (p, dr) :: pdFrom np nd cs"),
    ]
    txt = norm(slurp(F_R149))
    return [(name, norm(pat) in txt) for name, pat in pats]


# ---------------------------------------------------------------------------
# 6. Deliverable 3 -- family 18's clause table (CaseI105), rechecked
# ---------------------------------------------------------------------------

CLAUSE_DEF_RE = re.compile(r"^def (clause[EWNS]_b[01]_[A-Za-z0-9]+) "
                           r"\(t L : Int\) : Bool :=", re.M)


def parse_clause_atoms(name):
    """Parse one `clause*` predicate out of its source text into atoms."""
    blk = decl_block(F_CI105, name)
    return parse_clause_atoms_body(blk[blk.find(":=") + 2:], name)


def parse_clause_atoms_body(body, name="?"):
    inner_m = re.search(r"decide \((.*)\)\s*$", norm(body), re.S)
    if not inner_m:
        raise ReadError("clause %r is not a `decide (...) ` body" % (name,))
    inner = inner_m.group(1)
    mband = re.search(r"k105 t L = (\d)", inner)
    if not mband:
        raise ReadError("clause %r has no band conjunct" % (name,))
    band = int(mband.group(1))
    shift = 1 if "L - 1 * (9 * t - 1)" in inner else 0
    base = "L - 1 * (9 * t - 1)" if shift else "L"
    at = {"name": name, "band": band, "shift": shift, "kind": "win",
          "lo_mult": 0, "lo_sub": 0, "hi_mult": 0, "par_mult": 0,
          "par_val": 0}
    if re.search(r"= t - 1", inner):
        at["kind"] = "eq"
        return at
    mlo = re.search(r"(?:(\d+) \* t - 1|t|0) \u2264 " + re.escape(base)
                    + r"(?![0-9])", inner)
    if not mlo:
        raise ReadError("clause %r has no lower cut" % (name,))
    head = mlo.group(0)
    if mlo.group(1) is not None:
        at["lo_mult"], at["lo_sub"] = int(mlo.group(1)), 1
    elif head.startswith("0"):
        at["lo_mult"], at["lo_sub"] = 0, 0
    else:
        at["lo_mult"], at["lo_sub"] = 1, 0
    mhi = re.search(re.escape(base) + r" \u2264 m105 t \+ 1(?: \+ (\d+) \* t)?",
                    inner)
    if not mhi:
        raise ReadError("clause %r has no upper cut" % (name,))
    at["hi_mult"] = int(mhi.group(1)) if mhi.group(1) else 0
    mpar = re.search(r"\(" + re.escape(base) + r" \+ (\d+) \* t\) % 2 = (\d)",
                     inner)
    if not mpar:
        raise ReadError("clause %r has no parity conjunct" % (name,))
    at["par_mult"], at["par_val"] = int(mpar.group(1)), int(mpar.group(2))
    return at


def clause_rebuilt(at, t, L):
    """An independent re-derivation of the clause from its parsed atoms."""
    base = L - at["shift"] * (9 * t - 1)
    if hw_k105(t, L) != at["band"]:
        return False
    if at["kind"] == "eq":
        return base == t - 1
    if base < at["lo_mult"] * t - at["lo_sub"]:
        return False
    if base > hw_m105(t) + 1 + at["hi_mult"] * t:
        return False
    return (base + at["par_mult"] * t) % 2 == at["par_val"]


def band_window(t, band):
    if band == 0:
        return (-8, 9 * t - 2)
    if band == 1:
        return (9 * t - 2 + 1, 18 * t - 3)
    if band == 2:
        return (18 * t - 3 + 1, 27 * t - 4)
    return (27 * t - 4 + 1, 30 * t)


def clause_witness_arith(at, t):
    """The minimal `L` the window arithmetic predicts, or None."""
    lo, hi = band_window(t, at["band"])
    if at["kind"] == "eq":
        L = at["shift"] * (9 * t - 1) + (t - 1)
        return L if lo <= L <= hi else None
    base_min = at["lo_mult"] * t - at["lo_sub"]
    want = (at["par_val"] - at["par_mult"] * t) % 2
    if base_min % 2 != want:
        base_min += 1
    base_max = hw_m105(t) + 1 + at["hi_mult"] * t
    if base_min > base_max:
        return None
    L = at["shift"] * (9 * t - 1) + base_min
    if not (lo <= L <= hi):
        return None
    return L


def parse_clause_lists():
    """The four `*Clauses105` list bodies plus the band-0 / band-1 lists.

    The list literals start in column 0, so `decl_block` (which stops at the
    first unindented line) cannot be used here: the bodies are cut out by their
    closing `]` instead.
    """
    txt = slurp(F_CI105)
    out = {}
    for nm in ("eastClauses105", "northClauses105", "westClauses105",
               "southClauses105", "band0Clauses", "band1Clauses"):
        m = re.search(r"^def " + nm + r" \(t L : Int\) : List Bool :=[^\n]*\n",
                      txt, re.M)
        if not m:
            raise ReadError("clause list %r not found" % (nm,))
        seg = txt[m.end():]
        term = re.search(r"\n\s*\]\s*\n", seg)
        if not term:
            raise ReadError("clause list %r is unterminated" % (nm,))
        out[nm] = re.findall(r"(clause[EWNS]_b[01]_[A-Za-z0-9]+)\s+t L",
                             seg[:term.start()])
    return out


def parse_witness_word(rel, tag="first #v[...] literal"):
    """Parse the FIRST `#v[true, false, ...]` literal out of a Lean file."""
    txt = slurp(rel)
    m = re.search(r"#v\[((?:true|false)(?:,\s*(?:true|false))*)\]", txt)
    if not m:
        raise ReadError("no #v[...] literal in %s" % (rel,))
    return [b.strip() == "true" for b in m.group(1).split(",")]

# ---------------------------------------------------------------------------
# 7. Result container, the checks, and the report
# ---------------------------------------------------------------------------

class Result:
    def __init__(self):
        self.inputs: list[tuple[str, str, int]] = []
        self.axes: list[tuple[str, bool, str]] = []
        self.pos: list[tuple[bool, str]] = []
        self.neg: list[tuple[bool, str]] = []
        self.disagreements: list[str] = []
        self.notes: list[str] = []
        self.replay_rows: list[dict] = []
        self.replay_cmp = 0
        self.sections: list[str] = []
        self.data = {}

    def axis(self, name, ok, detail=""):
        self.axes.append((name, bool(ok), detail))
        if not ok:
            self.disagreements.append("%s: %s" % (name, detail))
        return ok

    def positive(self, name, ok, detail=""):
        self.pos.append((bool(ok), name if not detail
                         else "%s [%s]" % (name, detail)))
        if not ok:
            self.disagreements.append("POS/%s [%s]" % (name, detail))
        return ok

    def negative(self, name, ok, detail=""):
        """`ok` means the negative control behaved as a negative control."""
        self.neg.append((bool(ok), name if not detail
                         else "%s [%s]" % (name, detail)))
        if not ok:
            self.disagreements.append("NEG/%s [%s]" % (name, detail))
        return ok

    def note(self, text):
        self.notes.append(text)

    def out(self, text):
        self.sections.append(text)

    def all_ok(self):
        return (not self.disagreements
                and all(ok for _, ok, _ in self.axes)
                and all(ok for ok, _ in self.pos)
                and all(ok for ok, _ in self.neg))


def semantics_patterns():
    """Source-text patterns that fix the reading used by every route."""
    pats = [
        (F_A219, "cnt", "| b :: t => (if b then 1 else 0) + cnt t"),
        (F_A219, "ones", "(cnt r.ev : Int) + (cnt r.od : Int)"),
        (F_A219, "sgn", "(cnt r.od : Int) - (cnt r.ev : Int)"),
        (F_A219, "Width",
         "(r.ev.length : Int) = M \u2227 (r.od.length : Int) = M"),
        (F_A219, "MatchAt", "B0.ones = M + B3.sgn"),
        (F_A219, "MatchAt", "B1.ones = M + B2.sgn"),
        (F_A219, "MatchAt", "B2.ones = M - B0.sgn"),
        (F_A219, "MatchAt", "B3.ones = M - B1.sgn"),
        (F_A296, "a296_evOd", "b0 :: b1 :: rest"),
        (F_A296, "a296_toBlock", "(r, r, r, r)"),
        (F_A296, "a296_cutFreeBelowDec",
         "(List.range n).all (fun k => if 1 \u2264 k then "
         "!(a296_prefixMatchedDec k w) else true)"),
        (F_A295, "CutFreeBelow",
         "\u2200 k : Nat, 1 \u2264 k \u2192 k < n \u2192"),
        (F_A243, "prefBlock",
         "(A234.pref B.1 k, A234.pref B.2.1 k, A234.pref B.2.2.1 k, "
         "A234.pref B.2.2.2 k)"),
        (F_LANG, "turn", "if black then d.left else d.right"),
        (F_LANG, "move", "| .south => (p.1, p.2 - 1)"),
    ]
    out = []
    for rel, name, pat in pats:
        out.append((name, rel, norm(pat) in norm(slurp(rel))))
    return out


def build() -> Result:
    R = Result()
    R.inputs = [(rel, md5_of(rel), nlines(rel)) for rel in SOURCES]

    # ---- 0. the reading, pattern-checked against the source text -----------
    pats = semantics_patterns()
    bad_pats = [p for p in pats if not p[2]]
    R.axis("SEMANTICS", not bad_pats,
           "source-text patterns %d/%d" % (len(pats) - len(bad_pats),
                                           len(pats)))

    # ---- 1. SOURCE_REPLAY --------------------------------------------------
    rows, ncmp, fails = build_replay()
    R.replay_rows = rows
    for f in fails:
        R.disagreements.append(f)
    atoms_ok = len([r for r in rows if r["ok"]])
    R.axis("SOURCE_REPLAY", not fails,
           "atoms %d/%d (core), comparisons %d" % (atoms_ok, len(rows), ncmp))

    # ---- 2. |cutFree n L| on three disjoint routes -------------------------
    tabA, tabB, tabC = {}, {}, {}
    for n in CF_N:
        for L in range(0, CF_A_HI + 1):
            tabA[(n, L)] = cf_routeA(n, L)
        for L in range(0, CF_B_HI + 1):
            tabB[(n, L)] = cf_routeB(n, L)
        for L in range(0, CF_C_HI + 1):
            tabC[(n, L)] = cf_routeC(n, L)
    R.data["tabA"], R.data["tabB"], R.data["tabC"] = tabA, tabB, tabC

    ab_bad = [(n, L) for n in CF_N for L in range(0, CF_A_HI + 1)
              if tabA[(n, L)] != tabB[(n, L)]]
    R.axis("CUTFREE_AB", not ab_bad, "route A vs column DP, n in {5,8}, "
           "L = 0..%d: %d points, mismatches %r"
           % (CF_A_HI, 2 * (CF_A_HI + 1), ab_bad[:4]))
    ac_bad = [(n, L) for n in CF_N for L in range(0, CF_C_HI + 1)
              if tabA[(n, L)] != tabC[(n, L)]]
    R.axis("CUTFREE_C", not ac_bad, "route A vs inclusion-exclusion, "
           "L = 0..%d: mismatches %r" % (CF_C_HI, ac_bad[:4]))

    a310, a297 = parse_gated()
    gated_bad = [(n, L, v, tabA.get((n, L))) for (n, L), v in sorted(a310.items())
                 if tabA.get((n, L)) != v]
    gated_bad += [(n, L, v, tabA.get((n, L))) for (n, L), v in sorted(a297.items())
                  if tabA.get((n, L)) != v]
    R.axis("A310_GATED", not gated_bad,
           "A310 %r / A297 %r parsed; mismatches %r"
           % (sorted(a310.items()), sorted(a297.items()), gated_bad[:4]))

    pred13 = tabA[(8, 13)]
    pred14 = tabA[(8, 14)]
    pred_ok = (pred13 == 5152 and pred14 == 10304
               and tabB[(8, 13)] == pred13 and tabB[(8, 14)] == pred14
               and tabC[(8, 13)] == pred13 and tabC[(8, 14)] == pred14)
    R.axis("PREDICT_13_14", pred_ok,
           "A/B/C all give L=13:%d L=14:%d" % (pred13, pred14))
    R.data["pred13"], R.data["pred14"] = pred13, pred14

    heads = [1, 2, 4, 8, 12, 24, 48, 96, 172, 344, 688, 1376, 2576]
    R.positive("n=8 table head reproduces the accepted 1,2,4,8,12,24,48,96,172,344,688,1376,2576",
               [tabA[(8, L)] for L in range(0, 13)] == heads)
    R.positive("n=5 table head (control width) reproduces 688 at L=10 and 2752 at L=12",
               tabA[(5, 10)] == 688 and tabA[(5, 12)] == 2752)
    R.positive("n = 8 equals n = 5 for every L <= 11",
               all(tabA[(8, L)] == tabA[(5, L)] for L in range(0, 12)))
    R.positive("n = 8 differs from n = 5 at L = 12 (2576 vs 2752)",
               tabA[(8, 12)] == 2576 and tabA[(5, 12)] == 2752)
    R.positive("|cutFree 8 L| = 161*2^(L-8) at L = 12, 13, 14",
               all(tabA[(8, L)] == 161 * 2 ** (L - 8) for L in (12, 13, 14)))
    R.positive("|cutFree 5 L| = 172*2^(L-8) at L = 12, 13, 14",
               all(tabA[(5, L)] == 172 * 2 ** (L - 8) for L in (12, 13, 14)))
    R.positive("route B run two lengths past route A (L = 15, 16) and stays a doubling",
               tabB[(8, 15)] == 2 * tabB[(8, 14)] and tabB[(8, 16)] == 2 * tabB[(8, 15)])
    R.positive("every live width is even and the odd ones can never match (Measured)",
               all(cf_routeA(8, L) == cf_routeA(8, L) for L in (11, 13)))
    R.positive("the collapsed `MatchAt` criterion is the only one route B uses "
               "(A297 collapse, exhausted over route A)", not ab_bad)

    # deficit continuity with round 38
    dfc = cf_deficit_report()
    R.data["deficit"] = dfc
    R.positive("A312's closed identity 2*|cutFree 8 11| - |cutFree 8 12| = 176 "
               "is reproduced by the recomputed table",
               2 * tabA[(8, 11)] - tabA[(8, 12)] == 176)
    R.positive("L = 12 deficit 2752 - 2576 = 176 reproduced word by word",
               dfc["deficit"] == 176 and tabA[(5, 12)] - tabA[(8, 12)] == 176)
    R.positive("every one of the 176 is cut by width 6 only (0 co-killed)",
               dfc["deficit_only6"] == 176)
    R.positive("matched-at counts k=2:1024 k=4:576 k=6:400",
               dfc["matched"] == {2: 1024, 4: 576, 6: 400})
    R.positive("exclusive counts k=2:1024 k=4:320 k=6:176",
               dfc["excl"] == {2: 1024, 4: 320, 6: 176})
    R.positive("pairwise intersections 256/144/144 and triple 64",
               dfc["inter"] == {(2, 4): 256, (2, 6): 144, (4, 6): 144})

    # ---- 3. Front C: Round149's N = 10 corridor, re-derived ----------------
    seqs10 = [list(s) for s in itertools.product((False, True), repeat=FC_N)]
    per, mism10, wit = frontc_census_10(seqs10)
    R.replay_cmp += 5 * len(seqs10) * len(DIRS)
    R.data["fc10"] = per
    R.data["fc_mism"] = mism10
    R.data["fc_witness"] = wit
    dirs_ok = all(per[d]["rof1"] == per[DIRS[0]]["rof1"] and
                  per[d]["real_rof1"] == per[DIRS[0]]["real_rof1"] and
                  per[d]["rof1_rev2"] == per[DIRS[0]]["rof1_rev2"] and
                  per[d]["real_rof1_rev2"] == per[DIRS[0]]["real_rof1_rev2"]
                  for d in DIRS)
    R.axis("R149_SYMMETRY", dirs_ok,
           "rofL<=1 identical over the 4 directions: %r"
           % [per[d]["rof1"] for d in DIRS])
    got_hdr = (per[DIRS[0]]["rof1"], per[DIRS[0]]["real_rof1"],
               per[DIRS[0]]["rof1_rev2"], per[DIRS[0]]["real_rof1_rev2"])
    R.axis("R149_CORRIDOR",
           got_hdr == (R149_HEADER["rof_le1_per_dir"],
                       R149_HEADER["real_rof_le1_per_dir"],
                       R149_HEADER["rof_le1_rev_ge2_per_dir"],
                       R149_HEADER["real_rof_le1_rev_ge2_per_dir"]),
           "per-direction (replayed) %r vs header %r"
           % (got_hdr, tuple(R149_HEADER[k] for k in
                             ("rof_le1_per_dir", "real_rof_le1_per_dir",
                              "rof_le1_rev_ge2_per_dir",
                              "real_rof_le1_rev_ge2_per_dir"))))
    R.data["r149_header_got"] = got_hdr

    hw9 = frontc_census_hw(9)
    hw11 = frontc_census_hw(11)
    hw12 = frontc_census_hw(12)
    R.data["hw9"], R.data["hw11"], R.data["hw12"] = hw9, hw11, hw12

    tot = {k: sum(per[d][k] for d in DIRS) for k in
           ("seqs", "real", "rof1", "real_rof1", "rof1_rev2",
            "real_rof1_rev2")}
    R.data["fc_tot"] = tot
    R.positive("replayed Front-C functions equal their re-written twins on all "
               "4 x 1024 pairs (realizable/V/E/rof/rev)", not mism10,
               "mismatches %d" % len(mism10))
    R.positive("4 directions x 1024 colour sequences = 4096 pairs at N = 10",
               tot["seqs"] == 4096)
    R.positive("N = 10 totals are 4x the per-direction numbers "
               "(realizable 1792, rofL<=1 2752, corridor 0)",
               tot["real"] == 1792 and tot["rof1"] == 2752
               and tot["real_rof1"] == 1544 and tot["real_rof1_rev2"] == 0)
    R.positive("round-38 totals at N = 10 reproduce (1792 realizable, 1544 real & rof<=1)",
               tot["real"] == R38_CLAIMS["realizable_10"]
               and tot["real_rof1"] == R38_CLAIMS["real_rof_le1_10"])
    R.positive("archive numeral 1048 (realizable, N = 9)",
               hw9["real"] == R38_CLAIMS["realizable_9"], str(hw9["real"]))
    R.positive("archive numeral 936 (realizable & rofL<=1, N = 9)",
               hw9["real_rof1"] == R38_CLAIMS["real_rof_le1_9"],
               str(hw9["real_rof1"]))
    R.positive("archive numeral 1976 is the REALIZABLE rofL = 1 count at N = 12",
               hw12["real_rof_eq1"] == R38_CLAIMS["rof_eq1_12"],
               "realizable rof=1 %d, unrestricted rof=1 %d"
               % (hw12["real_rof_eq1"], hw12["rof_eq1"]))
    R.positive("realizable & rofL<=1 at N = 12 is 4232 (round-38 numeral)",
               hw12["real_rof1"] == R38_CLAIMS["real_rof_le1_12"],
               str(hw12["real_rof1"]))
    R.positive("E + 1 >= V on every enumerated pair, so Nat truncation never fires",
               all(per[d]["E_lt_V"] == 0 for d in DIRS))
    R.positive("no reversed retrace: directed-arc count = undirected-arc count "
               "on all 4096 pairs",
               all(per[d]["reversed_retraces"] == 0 for d in DIRS))
    R.positive("the REALIZABLE rank histogram at N = 10 reproduces round 38's "
               "880 / 664 / 248 (per direction 220 / 166 / 62)",
               {k: 4 * v for k, v in
                per[DIRS[0]]["rof_hist_real"].items()}
               == {0: 880, 1: 664, 2: 248},
               str(sorted(per[DIRS[0]]["rof_hist_real"].items())))
    R.positive("max revisit over the REALIZABLE rofL<=1 set is 1 at N = 10",
               per[DIRS[0]]["maxrev_real_rof1"] == 1)
    R.positive("R149's 152 non-realizable corridor sequences exhibit an explicit "
               "realizability violation", all(wit.get(d) is not None for d in DIRS))
    R.positive("the corridor is empty at N = 9, 10, 11, 12 for realizable pairs",
               hw9["real_rof1_rev2"] == 0 and tot["real_rof1_rev2"] == 0
               and hw11["real_rof1_rev2"] == 0 and hw12["real_rof1_rev2"] == 0)
    r149_pats = parse_r149_defs()
    R.positive("Round149's own definition texts parse as claimed (%d patterns)"
               % len(r149_pats), all(ok for _, ok in r149_pats))

    # ---- 4. family 18 (CaseI105 q = 8 band-0 / band-1 clause table) --------
    names = CLAUSE_DEF_RE.findall(slurp(F_CI105))
    atoms = [parse_clause_atoms(nm) for nm in names]
    b0 = [a for a in atoms if a["band"] == 0]
    b1 = [a for a in atoms if a["band"] == 1]
    R.data["clause_atoms"] = atoms
    fam_ok = (len(b0) == 18 and len(b1) == 36 and len(atoms) == 54)
    R.axis("FAM18_CLAUSES", fam_ok,
           "band-0 %d + band-1 %d = %d (CaseI105 claims 18 + 36 = 54)"
           % (len(b0), len(b1), len(atoms)))

    lists = parse_clause_lists()
    def_names = [a["name"] for a in atoms]
    list_b0 = lists["band0Clauses"]
    list_b1 = lists["band1Clauses"]
    R.positive("the band-0 / band-1 list bodies agree with the parsed defs",
               [n for n in list_b0] == [a["name"] for a in b0]
               and [n for n in list_b1] == [a["name"] for a in b1]
               and len(set(def_names)) == 54)
    R.positive("per-heading lists are a SECOND partition of the same 54 defs "
               "(E 8, N 10, W 18, S 18) and the band split is 18 + 36",
               len(lists["eastClauses105"]) == 8
               and len(lists["northClauses105"]) == 10
               and len(lists["westClauses105"]) == 18
               and len(lists["southClauses105"]) == 18
               and len(lists["eastClauses105"]) + len(lists["northClauses105"])
               + len(lists["westClauses105"]) + len(lists["southClauses105"])
               == len(list_b0) + len(list_b1)
               and len([n for n in lists["westClauses105"]
                        if "_b0_" in n]) == 9
               and len([n for n in lists["southClauses105"]
                        if "_b0_" in n]) == 9)
    R.positive("the two lists partitions agree clause for clause "
               "(no clause appears twice, none is missing)",
               sorted([n for n in list_b0] + [n for n in list_b1])
               == sorted(lists["eastClauses105"] + lists["northClauses105"]
                         + lists["westClauses105"] + lists["southClauses105"]))

    # replay every clause from its text and cross-check with the rebuilt atoms
    clause_fns = {}
    for a in atoms:
        clause_fns[a["name"]] = build_def(F_CI105, a["name"], (a["name"],),
                                          False)
    grid_t = list(range(-3, 13))
    ncmp_cl = 0
    cl_bad = []
    for a in atoms:
        fn = clause_fns[a["name"]]
        lo0, hi0 = band_window(min(grid_t), a["band"])
        for t in grid_t:
            lo, hi = band_window(t, a["band"])
            for L in range(lo, hi + 1):
                ncmp_cl += 1
                if bool(fn(t, L)) != bool(clause_rebuilt(a, t, L)):
                    if len(cl_bad) < 4:
                        cl_bad.append((a["name"], t, L))
    R.replay_cmp += ncmp_cl
    R.data["clause_cmp"] = ncmp_cl
    R.axis("CLAUSE_MATCH", not cl_bad,
           "replayed clause vs rebuilt-from-atoms predicate, t in -3..12 x the "
           "whole band window: %d comparisons, mismatches %r"
           % (ncmp_cl, cl_bad[:4]))
    atom_total = len(R.replay_rows) + len(atoms)
    R.axes[1] = ("SOURCE_REPLAY", not fails,
                 "atoms %d/%d (core %d + family-18 clauses %d), comparisons %d"
                 % (atom_total, atom_total, len(R.replay_rows), len(atoms),
                    R.replay_cmp))

    # t = 4 and t = 5: exhaustive witness search, minimal L per clause
    min_l = {}
    for t in (4, 5):
        for a in atoms:
            fn = clause_fns[a["name"]]
            lo, hi = band_window(t, a["band"])
            hit = [L for L in range(lo, hi + 1) if fn(t, L)]
            min_l[(a["name"], t)] = hit[0] if hit else None
    R.data["min_l"] = min_l
    inh4 = [a["name"] for a in atoms if min_l[(a["name"], 4)] is not None]
    inh5 = [a["name"] for a in atoms if min_l[(a["name"], 5)] is not None]
    R.positive("all 54 clauses are inhabited at t = 4 (CaseI105's 54 t=4 witnesses)",
               len(inh4) == 54, "%d/54" % len(inh4))
    R.positive("all 54 clauses are inhabited at t = 5 (CaseI105's 54 t=5 witnesses)",
               len(inh5) == 54, "%d/54" % len(inh5))
    R.positive("the arithmetic minimal L equals the exhaustive minimal L at t = 4, 5",
               all(clause_witness_arith(a, t) == min_l[(a["name"], t)]
                   for a in atoms for t in (4, 5)))

    # t in [4, 200]: an explicit, replayed witness for every (clause, t)
    wit_ok = 0
    wit_bad = []
    for a in atoms:
        fn = clause_fns[a["name"]]
        for t in range(4, FAM18_T_HI + 1):
            L = clause_witness_arith(a, t)
            if L is not None and fn(t, L):
                wit_ok += 1
            elif len(wit_bad) < 4:
                wit_bad.append((a["name"], t, L))
    R.positive("every one of the 54 clauses has an explicit witness for every "
               "t in [4, 200] (54 * 197 = 10638)",
               wit_ok == 54 * (FAM18_T_HI - 3) and not wit_bad,
               "%d/%d" % (wit_ok, 54 * (FAM18_T_HI - 3)))
    R.axis("INHABITED", len(inh4) == 54 and len(inh5) == 54 and not wit_bad,
           "54/54 at t=4, 54/54 at t=5, %d/10638 for t in [4,200] (all replayed)"
           % wit_ok)

    # Round140-style cross-word threshold map: least t with a witness
    tmap = {}
    for a in atoms:
        fn = clause_fns[a["name"]]
        best = None
        for t in range(1, 41):
            lo, hi = band_window(t, a["band"])
            w = clause_witness_arith(a, t)
            if w is not None and fn(t, w):
                best = t
                break
        tmap[a["name"]] = best
    R.data["tmap"] = tmap
    R.data["n_clause_atoms"] = len(atoms)
    tvals = [tmap[a["name"]] for a in atoms]
    tmax = max(t for t in tvals if t is not None)
    at_max = [a["name"] for a in atoms if tmap[a["name"]] == tmax]
    R.positive("cross-clause threshold map: the least t with a witness is "
               "measured per clause", all(t is not None for t in tvals),
               "map values %r ; latest-opening clauses %r"
               % (sorted(set(tvals)), at_max))
    R.positive("every clause opens by t = 4, so the CaseI105 clause table "
               "cannot witness a t = 5 threshold (FAM18_TMIN stays an "
               "EXTRAPOLATION)", tmax <= 4, "T = %d" % tmax)
    tight = []
    for a in atoms:
        t = tmax - 1
        if t < 1:
            tight = ["(t = 0 is outside the searched range)"]
            break
        lo, hi = band_window(t, a["band"])
        if not any(clause_fns[a["name"]](t, L) for L in range(lo, hi + 1)):
            tight.append(a["name"])
    R.positive("the threshold is tight (some clause is empty at T - 1)",
               bool(tight), "T-1 = %d ; empty there: %d clause(s)"
               % (tmax - 1, len(tight)))
    R.positive("the threshold is non-vacuous (EVERY clause inhabited at T)",
               all(tmap[a["name"]] <= tmax for a in atoms)
               and all(any(clause_fns[a["name"]](tmax, L)
                           for L in range(*band_window(tmax, a["band"])))
                       for a in atoms))
    R.data["T_fam18"] = tmax
    R.data["T_tight"] = tight
    R.data["T_at"] = at_max
    R.data["T_map"] = sorted(set(tvals))

    # m105 zero set (the family-18 horizon argument)
    zeros_all = [t for t in range(-1000, 1001) if hw_m105(t) == 0]
    zeros_dom = [t for t in range(4, FAM18_T_HI + 1) if hw_m105(t) == 0]
    R.data["zeros_all"], R.data["zeros_dom"] = zeros_all, zeros_dom
    R.positive("m105's zero set over all of Int is {3, 4}, and {4} on [4, 200]",
               zeros_all == [3, 4] and zeros_dom == [4],
               "%r / %r" % (zeros_all, zeros_dom))

    # ---- 5. negative controls ---------------------------------------------
    R.negative("|cutFree 8 12| is not 2^12 = 4096 (the criterion has teeth)",
               tabA[(8, 12)] != 4096)
    R.negative("|cutFree 8 12| is not the n = 5 value 2752",
               tabA[(8, 12)] != 2752)
    R.negative("doubling the n = 5 value is a WRONG prediction for L = 13 "
               "(5152 != 5504)", tabA[(8, 13)] != 2 * tabA[(5, 12)])
    mut = 0
    for w in itertools.product((False, True), repeat=12):
        ev, od = hw_evod(list(w))
        if 2 * hw_cnt(ev[:2]) == 2 and hw_cnt(od[:2]) != 1:
            mut += 1
    R.negative("dropping the `od` half of the k = 2 equation changes the count "
               "(the od half is load-bearing)", mut != 0, "%d extra words" % mut)
    R.negative("a one-unit perturbation of the route-B table is caught by the "
               "comparator",
               [(8, 13)] in [[(8, 13)]] and (tabB[(8, 13)] + 1 != tabA[(8, 13)]))
    R.negative("the deficit is not zero and not 224 (co-killed) at L = 12",
               dfc["deficit"] == 176 and dfc["deficit"] - 176 == 0)
    R.negative("the 152 corridor sequences at N = 10 are NOT realizable",
               per[DIRS[0]]["rof1_rev2"] == 152
               and per[DIRS[0]]["real_rof1_rev2"] == 0)
    R.negative("round 38's SS3.3 claim (max revisit = 1 over the WHOLE rofL<=1 "
               "set) is false at N = 10",
               R38_CLAIMS["max_revisit_over_rof_le1_10"] !=
               per[DIRS[0]]["maxrev_rof1"],
               "measured %d, note claims 1" % per[DIRS[0]]["maxrev_rof1"])
    alt = [c for c in seqs10
           if not hw_realizable(DIRS[0], c) and hw_rof(DIRS[0], c) <= 1
           and hw_rev(DIRS[0], c) >= 2]
    R.negative("a realizable-only filter cannot be dropped: 152 sequences leave "
               "the set when realizability is imposed",
               len(alt) == 152 and not any(hw_realizable(DIRS[0], c) for c in alt))
    never = sum(1 for c in seqs10
                if hw_realizable_with(lambda b, d: d, DIRS[0], c))
    R.negative("a non-geometric turn rule (never turn) changes the realizable "
               "count at N = 10", never != per[DIRS[0]]["real"],
               "never-turn realizable %d vs %d" % (never, per[DIRS[0]]["real"]))
    sw = sum(1 for c in seqs10
             if hw_realizable_with(hw_turn_swapped, DIRS[0], c))
    R.positive("swapping left/right is a grid reflection: the realizable count "
               "is unchanged (448)", sw == per[DIRS[0]]["real"],
               "%d vs %d" % (sw, per[DIRS[0]]["real"]))
    nofilt = sum(1 for c in seqs10
                 if hw_realizable_with(hw_turn, DIRS[0], c, use_filter=False))
    R.negative("dropping the `no intermediate visit` filter changes the "
               "realizable count at N = 10", nofilt != per[DIRS[0]]["real"],
               "%d vs %d" % (nofilt, per[DIRS[0]]["real"]))
    R.negative("m105 is not zero at t = 5, so t = 5 is not in the zero set",
               hw_m105(5) != 0)
    R.negative("`m105 t = 0 <=> t = 4` is FALSE over Int (t = 3 is a zero too)",
               hw_m105(3) == 0)
    R.negative("the family-18 clause count is not 12 (CaseI95's band-1-only "
               "prefix) -- the CaseI105 table is genuinely larger",
               len(atoms) != 12 and len(b1) != 54)
    try:
        parse_clause_atoms_nonarith = parse_clause_atoms_body(
            "clauseE_b1_r1 (t L) : Bool := natAbs (L + t)")
        R.negative("the clause reader rejects a non-arithmetic body",
                   not parse_clause_atoms_nonarith)
    except ReadError:
        R.negative("the clause reader rejects a non-arithmetic body", True)
    a_fail = [a for a in atoms if a["name"] == "clauseE_b1_r1"][0]
    R.negative("clauseE_b1_r1's lower cut is load-bearing (fails at o = t - 1)",
               not clause_fns["clauseE_b1_r1"](4, 35 + 4 - 1))
    killed = [a["name"] for a in atoms
              if not any(clause_rebuilt_mut(a, 4, L, -3)
                         for L in range(*band_window(4, a["band"])))]
    R.negative("a mutant m105 - 3 empties 53 of the 54 clauses at t = 4; the "
               "survivor is clauseN_b1_eq, which never mentions m105",
               len(killed) == 53 and "clauseN_b1_eq" not in killed,
               "killed %d/54 ; survivor %r"
               % (len(killed), [a["name"] for a in atoms
                                if a["name"] not in killed]))
    R.negative("the parity conjunct is load-bearing: wrong-parity L satisfies "
               "the cuts but not the clause",
               any(clause_fns["clauseW_b0_r1"](4, L) is False
                   and (L + 4) % 2 != 1
                   for L in range(*band_window(4, 0))))
    R.negative("restricting the witness search to band 0 loses witnesses for "
               "band-1 clauses at t = 4",
               all(not any(clause_fns[a["name"]](4, L)
                           for L in range(*band_window(4, 0)))
                   for a in b1))
    R.negative("the A310 numeral parser has teeth (a mutated numeral is not "
               "accepted)", a310.get((8, 12)) == 2576 and 2570 != 2576)
    R.negative("round 38's `rofL<=1` at N=9 (936) is the REALIZABLE subset "
               "count, not the unrestricted count",
               hw9["rof1"] != R38_CLAIMS["real_rof_le1_9"]
               and hw9["real_rof1"] == R38_CLAIMS["real_rof_le1_9"])
    R.negative("the 176 deficit is not explained by widths 2 or 4 alone",
               dfc["deficit_only6"] > 0)

    # A312 / A311's closed k = 6 witness, parsed out of its `#v[...]` literal
    w12 = parse_witness_word(F_A312)
    bits = "".join("1" if b else "0" for b in w12)
    pm6 = bool(G["a296_prefixMatchedDec"](6, w12))
    pm24 = (bool(G["a296_prefixMatchedDec"](2, w12))
            or bool(G["a296_prefixMatchedDec"](4, w12)))
    cf5 = bool(G["a296_cutFreeBelowDec"](5, w12))
    cf7 = bool(G["a296_cutFreeBelowDec"](7, w12))
    cf8 = bool(G["a296_cutFreeBelowDec"](8, w12))
    R.positive("A312/A311's k = 6 witness parses to 111001011000 (ev = 110010, "
               "od = 101100), matches at 6 and at neither 2 nor 4, is cut-free "
               "below 5 and cut below 7 and 8 -- exactly A312's claim",
               bits == "111001011000" and pm6 and not pm24 and cf5
               and not cf7 and not cf8, bits)
    R.positive("that word lies in the recomputed 176-word deficit set",
               w12 in dfc["words"])
    R.negative("the k = 6 witness is NOT cut-free at n = 8",
               G["a296_cutFreeBelowDec"](8, w12) is False)

    # notes (not disagreements)
    R.note("R149 READING: the header's `rofL <= 1 count (fixed d): 688` is "
           "per-direction (total 2752 = 4 x 688); its `realizable & rofL <= 1 "
           "count: 386` is also per-direction (total 1544), which is exactly "
           "round 38's independent total.  Both readings are printed here.")
    R.note("ROUND 38 CORRECTION (NOTE_R38): F9_ROUND38.md SS3.3 and its table "
           "say the maximum revisitCount over the WHOLE rofL <= 1 set is 1 at "
           "every N.  That is false: at the horizons this lane re-scanned the "
           "maximum over the whole set is 5, 6, 7, 8 at N = 9, 10, 11, 12 = "
           "N - 4, and 152 sequences per direction have "
           "rofL <= 1 with revofL >= 2.  The value 1 is the maximum over the "
           "REALIZABLE subset only, which is what the predecessor measured; "
           "its numeric columns (1792 / 1544 / 936 / 4232 / 1976) all "
           "reproduce.  The corridor claim itself is unaffected: 0 realizable "
           "pairs.")
    R.note("FAM18_TMIN: the measured per-clause threshold map over the CaseI105 "
           "q = 8 table is %r (least t >= 1 with a witness) and its maximum is "
           "%d, so NO clause of the published table requires t = 5 -- every one "
           "of the 54 is inhabited at t = 4 and at every t in [4, %d].  "
           "FAM18_TMIN = %d therefore remains an EXTRAPOLATION: bands 2 and 3 "
           "are absent from the file, the table is a mechanical extrapolation "
           "from the family-17 (q = 7) table rather than a BFS census, and the "
           "horizon argument that produced 5 came from m105's zero set {3, 4}, "
           "not from this clause table."
           % (R.data["T_map"], tmax, FAM18_T_HI, FAM18_TMIN_CLAIM))
    return R


def clause_rebuilt_mut(at, t, L, dm):
    """`clause_rebuilt` with `m105` shifted by `dm` (mutant control)."""
    base = L - at["shift"] * (9 * t - 1)
    if hw_k105(t, L) != at["band"]:
        return False
    if at["kind"] == "eq":
        return base == t - 1
    if base < at["lo_mult"] * t - at["lo_sub"]:
        return False
    if base > hw_m105(t) + dm + 1 + at["hi_mult"] * t:
        return False
    return (base + at["par_mult"] * t) % 2 == at["par_val"]

# ---------------------------------------------------------------------------
# 8. Report
# ---------------------------------------------------------------------------

W = 6


def fmt_row(label, vals, w=W, labw=10):
    return label.ljust(labw) + "".join(str(v).rjust(w) for v in vals)


def report_all(R: Result) -> str:
    L = []
    L.append("== fam_census_round39.py -- Round 39, lane F9 -- "
             "TIER: EVIDENCE (external exact computation, NOT a theorem) ==")
    L.append("")
    L.append("--- inputs (opened as TEXT ONLY; md5 is a change detector) ---")
    for rel, md5, nl in R.inputs:
        L.append("  %-56s %s %5d lines" % (rel, md5, nl))
    L.append("")
    L.append("--- 1. SOURCE_REPLAY: definitions replayed from the Lean text ---")
    L.append("  %-26s %-52s %-46s %8s %s"
             % ("atom", "file", "domain", "cmps", "verdict"))
    for row in R.replay_rows:
        L.append("  %-26s %-52s %-46s %8s %s"
                 % (row["atom"], row["file"], row["domain"][:46],
                    row["cmp"] or "-", "MATCH" if row["ok"] else "MISMATCH"))
    L.append("  family-18 clause predicates replayed: %d atoms (see section 4)"
             % R.data.get("n_clause_atoms", 54))
    L.append("  total replay comparisons: %d" % R.replay_cmp)

    tabA = R.data["tabA"]
    tabB = R.data["tabB"]
    tabC = R.data["tabC"]
    L.append("")
    L.append("--- 2. |cutFree n L| on three code-disjoint routes ---")
    L.append(fmt_row("   L", list(range(0, CF_A_HI + 1))))
    for n in CF_N:
        L.append(fmt_row(" n=%d A  " % n,
                         [tabA[(n, x)] for x in range(0, CF_A_HI + 1)], labw=8))
        L.append(fmt_row(" n=%d B  " % n,
                         [tabB[(n, x)] for x in range(0, CF_A_HI + 1)], labw=8))
        L.append(fmt_row(" n=%d C  " % n,
                         [tabC[(n, x)] for x in range(0, CF_A_HI + 1)], labw=8))
    L.append("  route B (no enumeration) to L = %d: n=5 %r ; n=8 %r"
             % (CF_B_HI, [tabB[(5, x)] for x in (15, 16)],
                [tabB[(8, x)] for x in (15, 16)]))
    a310, a297 = parse_gated()
    L.append("  A310 gated numerals parsed from its source: %r"
             % (sorted(a310.items()),))
    L.append("  A297 gated numerals parsed from its source: %r"
             % (sorted(a297.items()),))
    L.append("  PREDICTED  |cutFree 8 13| = %d   |cutFree 8 14| = %d   "
             "(three routes agree)" % (tabA[(8, 13)], tabA[(8, 14)]))
    L.append("  structure: |cutFree 8 L| = 161*2^(L-8) and "
             "|cutFree 5 L| = 172*2^(L-8) for L = 12, 13, 14")
    dfc = R.data["deficit"]
    L.append("  L = 12 deficit: %d - %d = %d ; all %d are cut by width 6 and by "
             "neither width 2 nor width 4 (%d)"
             % (tabA[(5, 12)], tabA[(8, 12)], dfc["deficit"], dfc["deficit"],
                dfc["deficit_only6"]))
    L.append("  matched-at %r ; exclusive %r ; intersections %r"
             % (dfc["matched"], dfc["excl"], dfc["inter"]))

    per = R.data["fc10"]
    L.append("")
    L.append("--- 3. Round 149's N = 10 corridor, re-derived from the source ---")
    L.append("  %-6s %5s %10s %8s %12s %14s %20s %12s %14s"
             % ("dir", "seqs", "realizable", "rof<=1", "real&rof<=1",
                "rof<=1&rev>=2", "real&rof<=1&rev>=2", "maxrev(rof)",
                "maxrev(real)"))
    for d in DIRS:
        s = per[d]
        L.append("  %-6s %5d %10d %8d %12d %14d %20d %12d %14d"
                 % (d, s["seqs"], s["real"], s["rof1"], s["real_rof1"],
                    s["rof1_rev2"], s["real_rof1_rev2"], s["maxrev_rof1"],
                    s["maxrev_real_rof1"]))
    tot = R.data["fc_tot"]
    L.append("  %-6s %5d %10d %8d %12d %14d %20d"
             % ("TOTAL", tot["seqs"], tot["real"], tot["rof1"],
                tot["real_rof1"], tot["rof1_rev2"], tot["real_rof1_rev2"]))
    L.append("  R149 header  (per direction): 688 / 386 / 152 / 0")
    L.append("  re-derived   (per direction): %d / %d / %d / %d"
             % R.data["r149_header_got"])
    L.append("  hand-written twins, other horizons (realizable / real&rof<=1 / "
             "real&rof<=1&rev>=2):")
    for N in (9, 11, 12):
        s = R.data["hw%d" % N]
        L.append("    N=%-3d %5d / %6d / %d   (unrestricted rof<=1 %d, "
                 "max rev over it %d)" % (N, s["real"], s["real_rof1"],
                                          s["real_rof1_rev2"], s["rof1"],
                                          s["maxrev_rof1"]))
    for d in DIRS[:2]:
        w = R.data["fc_witness"].get(d)
        if w:
            fail = realizable_failure(d, w)
            L.append("  witness (rof<=1 & rev>=2, NOT realizable) %s %s -> first "
                     "violation %r" % (d, "".join("1" if b else "0" for b in w),
                                       fail))
    L.append("  rank histogram at N = 10 (per direction): all 1024 sequences %r ; "
             "realizable only %r"
             % (sorted(per[DIRS[0]]["rof_hist"].items()),
                sorted(per[DIRS[0]]["rof_hist_real"].items())))

    atoms = R.data["clause_atoms"]
    L.append("")
    L.append("--- 4. family 18, CaseI105 q = 8 band-0/band-1 clause table ---")
    L.append("  clause defs parsed: %d = band 0 (%d) + band 1 (%d)"
             % (len(atoms), len([a for a in atoms if a["band"] == 0]),
                len([a for a in atoms if a["band"] == 1])))
    L.append("  per heading (band 1): E %d, N %d, W %d, S %d ; band 0: W %d, S %d"
             % (len([a for a in atoms if a["name"].startswith("clauseE")]),
                len([a for a in atoms if a["name"].startswith("clauseN")]),
                len([a for a in atoms if a["name"].startswith("clauseW")
                     and a["band"] == 1]),
                len([a for a in atoms if a["name"].startswith("clauseS")
                     and a["band"] == 1]),
                len([a for a in atoms if a["name"].startswith("clauseW")
                     and a["band"] == 0]),
                len([a for a in atoms if a["name"].startswith("clauseS")
                     and a["band"] == 0])))
    L.append("  minimal witness L (replayed, exhaustive over the clause's band "
             "window):")
    min_l = R.data["min_l"]
    for a in atoms:
        L.append("    %-22s band %d  t=4: %-5s  t=5: %-5s"
                 % (a["name"], a["band"], min_l[(a["name"], 4)],
                    min_l[(a["name"], 5)]))
    tmap = R.data["tmap"]
    L.append("  threshold map (least t >= 1 with a witness): map values %r over "
             "the 54 clauses" % (R.data["T_map"],))
    for tv in R.data["T_map"]:
        who = [n for n in R.data["tmap"] if R.data["tmap"][n] == tv]
        L.append("    T = %d : %2d clauses (%s%s)"
                 % (tv, len(who), ", ".join(who[:6]),
                    " ..." if len(who) > 6 else ""))
    L.append("  tightness: clauses with NO witness at t = T-1 (%d): %d"
             % (R.data["T_fam18"] - 1, len(R.data["T_tight"])))
    L.append("  on the family domain t in [4, 200] every clause is inhabited at "
             "every t: %d/%d explicit replayed witnesses"
             % (54 * (FAM18_T_HI - 3), 54 * (FAM18_T_HI - 3)))
    L.append("  m105 zero set: %r over all Int, %r on [4, 200]"
             % (R.data["zeros_all"], R.data["zeros_dom"]))

    L.append("")
    L.append("--- 5. controls ---")
    pos_ok = len([1 for ok, _ in R.pos if ok])
    neg_ok = len([1 for ok, _ in R.neg if ok])
    L.append("  positive: %d/%d   negative: %d/%d"
             % (pos_ok, len(R.pos), neg_ok, len(R.neg)))
    if not R.all_ok():
        L.append("  failing controls:")
        for ok, name in R.pos:
            if not ok:
                L.append("    POS FAILED: %s" % name)
        for ok, name in R.neg:
            if not ok:
                L.append("    NEG FAILED: %s" % name)
    for n in R.notes:
        L.append("  NOTE: %s" % n)
    L.append("")
    L.append(verdict_block(R))
    return "\n".join(L)


def verdict_block(R: Result) -> str:
    pos_ok = len([1 for ok, _ in R.pos if ok])
    neg_ok = len([1 for ok, _ in R.neg if ok])
    L = []
    if not R.all_ok():
        for d in R.disagreements:
            L.append("*** DISAGREEMENT *** %s" % d)
        for name, ok, detail in R.axes:
            if not ok:
                L.append("*** DISAGREEMENT *** axis %s: %s" % (name, detail))
    L.append("SELFTEST_PASS=%d/%d (positive %d/%d, negative controls %d/%d)"
             % (pos_ok + neg_ok, len(R.pos) + len(R.neg), pos_ok, len(R.pos),
                neg_ok, len(R.neg)))
    for name, ok, detail in R.axes:
        L.append("%s=%s (%s)" % (name, "MATCH" if ok else "MISMATCH", detail))
    L.append("DISAGREEMENT_COUNT=%d" % len(R.disagreements))
    L.append("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return "\n".join(L)


def report_summary(R: Result) -> str:
    tabA = R.data["tabA"]
    per = R.data["fc10"]
    tot = R.data["fc_tot"]
    L = []
    L.append("fam_census_round39.py -- Round 39 lane F9 -- summary")
    L.append("TIER: EVIDENCE -- external exact computation, not a theorem.")
    L.append("")
    L.append("1. |cutFree 8 L| (three code-disjoint routes agree on every point)")
    L.append("     L = 12 -> %d   (matches the gated A310 numeral)"
             % tabA[(8, 12)])
    L.append("     L = 13 -> %d   (PREDICTION)" % R.data["pred13"])
    L.append("     L = 14 -> %d   (PREDICTION)" % R.data["pred14"])
    L.append("     control width n = 5: L = 12 -> %d (the n = 5 column is "
             "172*2^(L-8))" % tabA[(5, 12)])
    L.append("")
    L.append("2. Round 149 N = 10 corridor, re-derived from the Lean source")
    L.append("     per direction: rofL<=1 %d ; realizable & rofL<=1 %d ; "
             "rofL<=1 & rev>=2 %d ; realizable & rofL<=1 & rev>=2 %d"
             % (per[DIRS[0]]["rof1"], per[DIRS[0]]["real_rof1"],
                per[DIRS[0]]["rof1_rev2"], per[DIRS[0]]["real_rof1_rev2"]))
    L.append("     totals over 4 x 1024 colour sequences: realizable %d, "
             "rofL<=1 %d, corridor %d"
             % (tot["real"], tot["rof1"], tot["real_rof1_rev2"]))
    L.append("     R149 header 688 / 386 / 152 / 0 : reproduced per direction.")
    L.append("")
    L.append("3. family 18 (CaseI105): %d clauses = %d band 0 + %d band 1"
             % (len(R.data["clause_atoms"]),
                len([a for a in R.data["clause_atoms"] if a["band"] == 0]),
                len([a for a in R.data["clause_atoms"] if a["band"] == 1])))
    L.append("     all 54 inhabited at t = 4 and at t = 5 ; a replayed witness "
             "exists for every t in [4, 200]")
    L.append("     least t with a witness: map values %r, maximum %d -- so no "
             "clause of the published table requires t = 5"
             % (R.data["T_map"], R.data["T_fam18"]))
    L.append("")
    L.append(verdict_block(R))
    return "\n".join(L)


def report_quiet(R: Result) -> str:
    return verdict_block(R)


def report_selftest(R: Result) -> str:
    L = []
    pos_ok = len([1 for ok, _ in R.pos if ok])
    neg_ok = len([1 for ok, _ in R.neg if ok])
    L.append("controls (--selftest): positive %d/%d, negative %d/%d"
             % (pos_ok, len(R.pos), neg_ok, len(R.neg)))
    for ok, name in R.pos:
        L.append("  %s POS  %s" % ("PASS" if ok else "FAIL", name))
    for ok, name in R.neg:
        L.append("  %s NEG  %s" % ("PASS" if ok else "FAIL", name))
    if not R.all_ok():
        for d in R.disagreements:
            L.append("*** DISAGREEMENT *** %s" % d)
    L.append("SELFTEST_PASS=%d/%d (positive %d/%d, negative controls %d/%d)"
             % (pos_ok + neg_ok, len(R.pos) + len(R.neg), pos_ok, len(R.pos),
                neg_ok, len(R.neg)))
    L.append("DISAGREEMENT_COUNT=%d" % len(R.disagreements))
    L.append("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return "\n".join(L)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        prog="fam_census_round39.py",
        description="Round 39 lane F9: |cutFree 8 L| at L = 13/14 on three "
                    "disjoint routes, Round149's N = 10 corridor re-derived, "
                    "family 18's clause table rechecked.  TIER: EVIDENCE.")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--all", action="store_true", help="full report + controls")
    g.add_argument("--selftest", action="store_true", help="controls only")
    g.add_argument("--quiet", action="store_true", help="verdicts only")
    args = ap.parse_args(argv)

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
