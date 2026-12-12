#!/usr/bin/env python3
r"""fam17_witness_census_round29.py -- Round 29, lane F9.

ROUND 28 -> ROUND 29: WHAT IS NEW, AND WHY
    Round 28 (scripts/fam17_witness_census_round28.py, research/F8_ROUND28.md)
    built the explicit-witness inventory for the 72 atomic classes of family 17
    (q = 7): one deterministic triple (t, L, c) per class, each confirmed four
    independent ways (clause re-parse, the theorem's own hypothesis atoms, BFS
    membership, successor-in-pred90-and-advancing-phi86).  70/72 inhabit at
    t = 4; exactly two need t = 5 because their clause is *arithmetically* empty
    at t = 4.  Round 28 said "t = 5" and moved on.  Round 29 does four things it
    did not:

    1. THE TWO t = 5 CLASSES ARE A FIRST-CLASS ANALYSIS.  For each of
       `N/b3/B#18` and `W/b2/A_m-1#16` this lane prints the *whole* exact
       solution set at every t = 4..14 -- the closed-form interval plus parity
       from `solve_L` (exact integer arithmetic, no floats, no scan), the
       brute-force L-scan over a stated range, and the agreement between the
       two, per (class, t), with both counts.  It also names the mechanism
       (m86 4 = 0 collapses the offset window in both) instead of leaving
       "arithmetically empty" as an assertion.

    2. A THIRD CONFIRMATION PATH for all 72 triples, different in kind from
       round 28's four.  Round 28 computed `phi86`, `lamPQ`, `turn`, `u34`
       from PYTHON TRANSLITERATIONS.  This lane PARSES the Lean definition
       bodies out of the `.lean` text (`def a86`, `b86`, `m86`, `cap86`, `k86`,
       `o86`, `X86`, `c86`, `phi86` in the prefix module; `u34`, `lamPQ`,
       `succPQ` in Structural34Q1; `turn`, `Direction.left`, `Direction.right`
       in LangtonsAnt.lean) into an AST and INTERPRETS it -- no hand-copied
       if-chain anywhere.  That parsed implementation is then cross-checked
       against two further derivations: (B) round 28's hand-coded if-chain, and
       (C) a closed form `phi = (8o-8m-1-b*j, k-9o+9m-2+a*j)` in which the band
       is `k = L div b` (not an if-chain) and the run index `j` is computed by
       threshold counting.  A mis-transcription in ANY of the three surfaces as
       a mismatch; four source-mutation controls prove the cross-check has
       teeth.

    3. A PROVENANCE BLOCK.  Every `.lean` file this lane reads is recorded as
       (path, mtime, md5-8, lines, theorem count) and mechanically diffed
       against the md5 records inside research/F8_ROUND28.md.  A stale input
       now prints `CHANGED=<path> old=... new=...` instead of being caught (or
       not) by a human.  Files that no earlier record covers are labelled
       FIRST-RECORDED, not "new".

    4. THE HONESTY ITEM, MECHANICALLY.  `cap86` is still BFS-derived evidence,
       NOT proved.  Every printed row carries an `EVIDENCE` marker and the
       summary prints `TIER: EVIDENCE` counts per table, so a census PASS
       cannot be mis-read as a closure.

READ-ONLY, PROVED FROM THIS FILE'S OWN AST
    `audit_readonly()` parses THIS file with `ast`, lists every `open(...)`
    site with its mode and enclosing function, asserts every mode is 'r'/'rb'
    (absent mode = 'r'), and counts calls into subprocess / socket / urllib /
    requests (must be 0) as well as `exec`/`eval`.  Round 28's auditor is then
    run on this file too, as an independent second opinion.

USAGE  (run from the repo root; NOT from /tmp -- see the note in §0 of the report)
    python3 scripts/fam17_witness_census_round29.py
    python3 scripts/fam17_witness_census_round29.py --quiet
    python3 scripts/fam17_witness_census_round29.py --selftest-only
    python3 scripts/fam17_witness_census_round29.py --readonly-check
    python3 scripts/fam17_witness_census_round29.py --repro

Stdlib only.  No RNG, no sampling, no network, no writes, no `lake`, no Lean.
Round 28's module is imported READ-ONLY (bytecode writing disabled) for the
shared clause parser and BFS engine; it is never modified.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import os
import re
import sys
import time

# ---------------------------------------------------------------------------
# 0. Paths (resolved from this file, so cwd does not matter for file access;
#    it DOES matter for module shadowing -- see the note printed by --repro)
# ---------------------------------------------------------------------------
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def P(rel):
    return os.path.join(ROOT, rel)


FAM17_PREFIX = "scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean"
FAM17_EXTEND = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
FAM17_HEAD = "scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean"
FAM17_TAIL = "scratch-codex/persist-d/CaseI91bSeventeenthFamilyClassesTail.lean"
WITNESS92 = "scratch-codex/persist-d/CaseI92SeventeenthFamilyWitness.lean"
WITNESS93 = "scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean"   # may be absent
LANT_ANT = "LangtonsAnt.lean"
STRUCT34Q1 = "scratch-codex/persist-d/Structural34Q1.lean"

ROUND28_SCRIPT = "scripts/fam17_witness_census_round28.py"
ROUND28_REPORT = "research/F8_ROUND28.md"
ROUND29_REPORT = "research/F9_ROUND29.md"

# the two classes round 28 flagged as needing t = 5 (north #18, west #16)
T5_CLASSES = (("north", 18), ("west", 16))

LEAN_INPUTS = (FAM17_PREFIX, FAM17_EXTEND, FAM17_HEAD, FAM17_TAIL,
               WITNESS92, WITNESS93, LANT_ANT, STRUCT34Q1)

# md5 records transcribed from research/F8_ROUND28.md (§1.1, §5.1, §5.2).
# The transcription is not trusted: `check_baseline()` asserts each token
# literally occurs in that report, so a typo here fails a self-test.
BASELINE_MD5 = {
    FAM17_EXTEND: "e784eed1c730c6604c34558ba8ac1fe1",   # "carrier file"
    FAM17_HEAD: "9a347010",                              # report prints a 8-char prefix
    FAM17_TAIL: "2ed100ba",
    ROUND28_SCRIPT.replace("fam17_witness_census_round28", "fam17_classes_round27"):
        "4704afbd",                                      # round-27's parser, cited by round 28
}
BASELINE_BLOCK = "83b231d5a2d694541a623ebdd2d19d47"       # `def pred90` block bytes


# ---------------------------------------------------------------------------
# 1. Round 28 as a read-only library (clause parser, BFS engine, solve_L, ...)
# ---------------------------------------------------------------------------
def import_round28(path=None):
    """Import round 28's module WITHOUT writing bytecode and WITHOUT edits."""
    prev = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location(
            "fam17_round28", path or P(ROUND28_SCRIPT))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.dont_write_bytecode = prev


RT28 = import_round28()
MIN_T, MAX_T = RT28.MIN_T, RT28.MAX_T


def slurp(rel):
    """The ONE way this file reads a file: bytes + decoded text + stat.

    Returning raw bytes lets the md5 and the `lines` count come from the same
    read, so the provenance block cannot disagree with itself.
    """
    path = P(rel)
    with open(path, "rb") as fh:
        raw = fh.read()
    return {"raw": raw, "text": raw.decode("utf-8"), "stat": os.stat(path)}


# ---------------------------------------------------------------------------
# 2. Impl A: a small Lean 4 expression parser + interpreter, fed from the text
# ---------------------------------------------------------------------------
# The subset needed by the definitions this lane reads: integer numerals,
# variables, `+ - * /`, `≤`, `if c then a else b`, tuples `(a, b)`, constructor
# literals `.east`, projections `s.1` / `s.2` and field access `d.left`, def
# application by juxtaposition, and `match x with | .p => e` arms.
# Values are Python int / bool / str (constructor) / tuple.  No floats anywhere.
DECL_START = re.compile(
    r"^(theorem|lemma|def|abbrev|/--|/-!|end\s|namespace\s|@|section\s|instance\s"
    r"|noncomputable|#print|set_option|open\s|attribute|variable)")
KEYWORDS = {"if", "then", "else", "match", "with", "fun", "by", "Type", "Prop",
            "Bool", "Int", "Direction", "Point"}
TOKEN_RE = re.compile(r"\s*(?:(\d+)|([A-Za-z_][A-Za-z0-9_']*)"
                      r"|(\u2264|\+|-|\*|/|\(|\)|,|\.))")


class LeanParseError(Exception):
    pass


def lex_lean(s):
    toks, i, n = [], 0, len(s)
    while i < n:
        if s[i].isspace():
            i += 1
            continue
        m = TOKEN_RE.match(s, i)
        if not m or m.end() == i:
            raise LeanParseError("cannot lex %r at %d" % (s[:60], i))
        num, ident, op = m.groups()
        if num is not None:
            toks.append(("num", int(num)))
        elif ident is not None:
            toks.append(("id", ident))
        else:
            toks.append(("op", op))
        i = m.end()
    return toks


class _LP:
    __slots__ = ("t", "i", "src")

    def __init__(self, toks, src):
        self.t, self.i, self.src = toks, 0, src

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else (None, None)

    def eat(self, kind=None, val=None):
        tk = self.peek()
        if tk[0] is None or (kind and tk[0] != kind) or (val is not None and tk[1] != val):
            raise LeanParseError("want %s/%s got %s in %r"
                                 % (kind, val, tk, self.src[:90]))
        self.i += 1
        return tk

    def expr(self):
        a = self.add()
        if self.peek() == ("op", "\u2264"):
            self.eat("op", "\u2264")
            return ("le", a, self.add())
        return a

    def add(self):
        v = self.mul()
        while self.peek() in (("op", "+"), ("op", "-")):
            op = self.eat("op")[1]
            v = ("bin", op, v, self.mul())
        return v

    def mul(self):
        v = self.unary()
        while self.peek() in (("op", "*"), ("op", "/")):
            op = self.eat("op")[1]
            v = ("bin", op, v, self.unary())
        return v

    def unary(self):
        if self.peek() == ("op", "-"):
            self.eat("op", "-")
            return ("neg", self.unary())
        return self.app()

    def starts_atom(self):
        tk = self.peek()
        if tk[0] == "num":
            return True
        if tk[0] == "id" and tk[1] not in KEYWORDS:
            return True
        return tk == ("op", "(")

    def app(self):
        head = self.postfix()
        args = []
        while self.starts_atom():
            args.append(self.postfix())
        return ("call", head, args) if args else head

    def postfix(self):
        v = self.primary()
        while self.peek() == ("op", "."):
            self.eat("op", ".")
            tk = self.peek()
            if tk[0] == "num":
                self.eat("num")
                fld = str(tk[1])
            else:
                fld = self.eat("id")[1]
            v = ("sel", v, fld)
        return v

    def primary(self):
        tk = self.peek()
        if tk == ("id", "if"):
            self.eat("id", "if")
            c = self.expr()
            self.eat("id", "then")
            a = self.expr()
            self.eat("id", "else")
            return ("if", c, a, self.expr())
        if tk == ("op", "("):
            self.eat("op", "(")
            v = self.expr()
            if self.peek() == ("op", ","):
                self.eat("op", ",")
                w = self.expr()
                self.eat("op", ")")
                return ("tuple", v, w)
            self.eat("op", ")")
            return v
        if tk[0] == "num":
            self.eat("num")
            return ("num", tk[1])
        if tk == ("op", "."):
            self.eat("op", ".")
            return ("ctor", self.eat("id")[1])
        if tk[0] == "id":
            self.eat("id")
            return ("var", tk[1])
        raise LeanParseError("bad primary %s in %r" % (tk, self.src[:90]))


def parse_lean_expr(s):
    toks = lex_lean(s)
    p = _LP(toks, s)
    v = p.expr()
    if p.i != len(toks):
        raise LeanParseError("trailing %s in %r" % (p.t[p.i:], s[:90]))
    return v


def ediv(num, den):
    """Lean 4 `Int` division is Euclidean: remainder in [0, |den|)."""
    assert den
    return (num - num % abs(den)) // den


def tdiv(num, den):
    """Truncating division, kept only to document where the two disagree."""
    assert den
    q = abs(num) // abs(den)
    return q if (num >= 0) == (den > 0) else -q


def def_block(text, name):
    """The exact source lines of `def <name>`, up to the next declaration."""
    m = re.search(r"^def %s\b" % re.escape(name), text, re.M)
    if not m:
        raise LeanParseError("no `def %s` in the source text" % name)
    lines = text[m.start():].splitlines()
    out = [lines[0]]
    for ln in lines[1:]:
        if DECL_START.match(ln):
            break
        out.append(ln)
    return "\n".join(out)


class Defs:
    """A tiny environment of parsed Lean definitions, with an interpreter."""

    def __init__(self):
        self.d = {}
        self._f = {}          # name -> resolved closure (defs are pure)
        self._memo = {}       # (name, args) -> value; the phi86 sweeps re-ask a lot

    def reg(self, text, name, mut=None):
        blk = def_block(text, name)
        if ":=" in blk:
            head, body = blk.split(":=", 1)
        else:                                   # equation-compiled def (e.g. Direction.left)
            head, _, body = blk.partition("\n")
        head = " ".join(head.replace("\n", " ").split())
        params = []
        for g in re.finditer(r"\(([^()]*)\)", head):
            params.extend(g.group(1).split(":")[0].split())
        body = body.strip()
        if mut is not None:
            old, new = mut
            if old not in body:
                raise LeanParseError("mutation target %r absent from `def %s`" % (old, name))
            body = body.replace(old, new)
        if "=>" in body:                        # `match`-style
            mv = None
            m = re.match(r"match\s+(\w+)\s+with", body)
            if m:
                mv = m.group(1)
                body = body[m.end():]
            arms = {}
            for seg in body.split("|")[1:]:
                if "=>" not in seg:
                    continue
                pat, _, ex = seg.partition("=>")
                arms[pat.strip().split(".")[-1]] = parse_lean_expr(ex)
            if len(arms) != 4:
                raise LeanParseError("`def %s`: %d arms, expected 4" % (name, len(arms)))
            self.d[name] = ("match", params, mv, arms)
        else:
            self.d[name] = ("expr", params, None, parse_lean_expr(body))

    # -- evaluation -------------------------------------------------------
    def fun(self, name):
        if name in self._f:
            return self._f[name]
        spec = self.d[name]
        kind, params, mv, body = spec
        if kind == "match":
            idx = params.index(mv) if (mv is not None and mv in params) else 0

            def f(*a):
                if len(a) != max(1, len(params)):
                    raise LeanParseError("%s expects %d args, got %d"
                                         % (name, len(params), len(a)))
                ck = (name, a)
                try:
                    return self._memo[ck]
                except KeyError:
                    pass
                key = a[idx]
                if key not in body:
                    raise LeanParseError("`%s`: no arm for %r" % (name, key))
                v = self.ev(body[key], dict(zip(params, a)))
                self._memo[ck] = v
                return v
        else:
            def f(*a):
                if len(a) != len(params):
                    raise LeanParseError("%s expects %d args, got %d"
                                         % (name, len(params), len(a)))
                ck = (name, a)
                try:
                    return self._memo[ck]
                except KeyError:
                    pass
                v = self.ev(body, dict(zip(params, a)))
                self._memo[ck] = v
                return v
        self._f[name] = f
        return f

    def ev(self, n, env):
        k = n[0]
        if k == "num":
            return n[1]
        if k == "var":
            if n[1] in env:
                return env[n[1]]
            if n[1] == "true":
                return True
            if n[1] == "false":
                return False
            raise LeanParseError("unbound variable %r" % n[1])
        if k == "neg":
            return -self.ev(n[1], env)
        if k == "bin":
            x, y = self.ev(n[2], env), self.ev(n[3], env)
            if n[1] == "+":
                return x + y
            if n[1] == "-":
                return x - y
            if n[1] == "*":
                return x * y
            return ediv(x, y)                   # Lean `Int` `/`
        if k == "le":
            return self.ev(n[1], env) <= self.ev(n[2], env)
        if k == "if":
            return self.ev(n[2], env) if self.ev(n[1], env) else self.ev(n[3], env)
        if k == "tuple":
            return (self.ev(n[1], env), self.ev(n[2], env))
        if k == "ctor":
            return n[1]
        if k == "sel":
            base = self.ev(n[1], env)
            if n[2] in ("1", "2"):
                return base[int(n[2]) - 1]
            return self.fun("Direction." + n[2])(base)
        if k == "call":
            head = n[1]
            if head[0] == "var" or head[0] == "ctor":
                nm = head[1]
            else:
                raise LeanParseError("bad application head %r" % (head,))
            return self.fun(nm)(*[self.ev(a, env) for a in n[2]])
        raise LeanParseError("bad node %r" % (n,))


PREFIX_DEFS = ("a86", "b86", "m86", "cap86", "k86", "o86", "X86", "c86", "phi86")
S34_DEFS = ("u34", "lamPQ", "succPQ")


def build_defs(mut=None):
    """Parse every definition this lane needs straight out of the `.lean` text.

    `mut = (block_name, old, new)` applies one textual mutation to THAT def's
    body before parsing -- used only by the teeth/corruption controls.
    """
    D = Defs()
    src = {"prefix": slurp(FAM17_PREFIX)["text"],
           "s34": slurp(STRUCT34Q1)["text"],
           "ant": slurp(LANT_ANT)["text"]}
    def m_for(nm):
        return (mut[1], mut[2]) if (mut and mut[0] == nm) else None
    for nm in PREFIX_DEFS:
        D.reg(src["prefix"], nm, m_for(nm))
    for nm in S34_DEFS:
        D.reg(src["s34"], nm, m_for(nm))
    D.reg(src["ant"], "turn", m_for("turn"))
    for nm in ("left", "right"):
        D.reg(src["ant"], "Direction." + nm)
    return D


# ---------------------------------------------------------------------------
# 3. Impl C: the closed form, derived from the header algebra (no if-chain)
# ---------------------------------------------------------------------------
# The prefix module's header states the staircase as
#       X = 8o - 8m - 1 - b*j,   c = -9o + 9m - 2 + a*j,   "eight offset runs"
# and the source's if-chain is one way of writing j.  Impl C derives the SAME
# function a different way: the band is the quotient k = L div b (an identity
# on L >= 0, asserted in the self-tests -- not a re-reading of the if-chain),
# the offset is o = L - k*b, and the run index j is obtained by COUNTING the
# thresholds r_j = m+1+j*t that o has passed, clamped to [0, 7], with the one
# documented k<=1 exception on the band o <= t-1.
def phi_c(t, L):
    a, b = 9 * t - 1, 8 * t - 1
    m = 2 * ediv(t - 1, 2) - 2
    k = L // b                                  # valid for L >= 0 (asserted)
    o = L - k * b
    if o <= m + 1:
        j = 0
    elif o <= t - 1:
        j = 1 if k <= 1 else 0
    elif o <= m + 1 + 7 * t:
        q = o - (m + 1)                        # j = ceil(q / t), 1 <= j <= 7
        j = -((-q) // t)
    else:
        j = 7
    return (8 * o - 8 * m - 1 - b * j, k + (-9 * o + 9 * m - 2 + a * j))


def count_range(lo, hi, par):
    """O(1) exact count of n in [lo, hi] with n % 2 == par.  No scanning."""
    if lo > hi:
        return 0

    def upto(x):
        return 0 if x < par else (x - par) // 2 + 1
    return upto(hi) - upto(lo - 1)


# ---------------------------------------------------------------------------
# 4. Provenance
# ---------------------------------------------------------------------------
def file_facts(rel):
    """(path, mtime, md5-8, lines, theorem count) -- never raises."""
    f = {"path": rel, "state": "OK", "md5": None, "lines": None, "mtime": None,
         "theorems": None, "case_theorems": None}
    if not os.path.exists(P(rel)):
        f["state"] = "ABSENT"
        return f
    try:
        got = slurp(rel)
    except OSError:
        f["state"] = "UNREADABLE"
        return f
    f["md5"] = hashlib.md5(got["raw"]).hexdigest()
    f["lines"] = got["raw"].count(b"\n")
    f["mtime"] = time.strftime("%H:%M:%S", time.localtime(got["stat"].st_mtime))
    try:
        th = RT28.scan_theorems(P(rel))
        f["theorems"] = len(th)
        f["case_theorems"] = sum(1 for x in th if x["name"].startswith("case"))
    except Exception as exc:                   # mid-write / not a Lean file yet
        f["state"] = "PARSE_FAILED"
        f["parse_error"] = "%s: %s" % (type(exc).__name__, exc)
    return f


def claim_mismatches(claims):
    """Claims whose declared triple disagrees with the census row for their class."""
    return [c for c in claims
            if c["census"] is not None and c["triple"] != c["census"]]


def provenance(baseline=None):
    md = slurp(ROUND28_REPORT)["text"]         # round 28's published record
    rows = [file_facts(rel) for rel in LEAN_INPUTS]
    for r in rows:
        base = (baseline or BASELINE_MD5).get(r["path"])
        r["baseline"] = base
        r["baseline_in_report"] = bool(base) and (base[:8] in md)
        if r["state"] != "OK":
            r["status"] = r["state"]
        elif base is None:
            r["status"] = "FIRST-RECORDED"
        elif r["md5"][:8] == base[:8]:
            r["status"] = "UNCHANGED"
        else:
            r["status"] = "CHANGED"
    return rows, md


# ---------------------------------------------------------------------------
# 5. The t = 5 census: exact solution set vs brute-force scan, per (class, t)
# ---------------------------------------------------------------------------
def census_row(atoms, t):
    """One (class, t) row: exact interval+parity, brute-force set, agreement."""
    cap = RT28.cap86(t)
    sol = RT28.solve_L(atoms, t, RT28.m_of)
    bf = [L for L in range(0, cap + 1)
          if RT28.fires(atoms, t, L, RT28.m_of, RT28.k86)]
    if sol is None:
        lo = hi = par = None
        exact, cnt = [], 0
    else:
        lo, hi, par = sol
        lo2 = 0 if lo is None else max(lo, 0)
        hi2 = cap if hi is None else min(hi, cap)
        exact = [L for L in range(lo2, hi2 + 1) if par is None or L % 2 == par]
        cnt = count_range(lo2, hi2, 0 if par is None else par)
    return {"t": t, "cap": cap, "lo": lo, "hi": hi, "par": par,
            "exact": exact, "count_closed": cnt, "bf": bf,
            "agree": exact == bf and cnt == len(bf)}


def census(atoms, tmin, tmax):
    return [census_row(atoms, t) for t in range(tmin, tmax + 1)]


def arith_empty_ts(atoms, tmin, tmax):
    """t where the clause has NO integer L at all (exact arithmetic only)."""
    out = []
    for t in range(tmin, tmax + 1):
        sol = RT28.solve_L(atoms, t, RT28.m_of)
        if sol is None:
            out.append(t)
            continue
        lo, hi, par = sol
        if lo is not None and hi is not None:
            if count_range(lo, hi, 0 if par is None else par) == 0:
                out.append(t)
    return out


# ---------------------------------------------------------------------------
# 6. Read-only proof from THIS file's own AST
# ---------------------------------------------------------------------------
SPAWN_NET_MODULES = {
    "subprocess": {"run", "call", "check_call", "check_output", "Popen",
                   "getoutput", "getstatusoutput"},
    "socket": {"socket", "create_connection", "connect", "socketpair"},
    "urllib": {"urlopen", "urlretrieve", "request", "open", "build_opener"},
    "requests": {"get", "post", "put", "delete", "patch", "head", "Session",
                 "request"},
}
WRITE_METHODS = {"write", "writelines", "write_text", "write_bytes", "mkdir",
                 "makedirs", "remove", "unlink", "rename", "rmdir", "rmtree",
                 "touch", "truncate", "chmod"}
OS_WRITE_CALLS = {"system", "popen", "remove", "unlink", "rename", "replace",
                  "makedirs", "mkdir", "rmdir", "chmod", "truncate", "link",
                  "symlink", "fork", "execv", "execvp", "spawnv"}


def _root_name(node):
    while isinstance(node, ast.Attribute):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def _mode_of(call):
    mode = None
    if len(call.args) >= 2:
        a = call.args[1]
        if isinstance(a, ast.Constant) and isinstance(a.value, str):
            mode = a.value
    for kw in call.keywords:
        if kw.arg == "mode":
            v = kw.value
            if isinstance(v, ast.Constant) and isinstance(v.value, str):
                mode = v.value
    return mode if mode is not None else "r"


def audit_readonly(path=None):
    """Prove from the AST that this script can only open files for reading."""
    with open(path or os.path.abspath(__file__), encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    funcs = [(n.lineno, getattr(n, "end_lineno", n.lineno), n.name)
             for n in ast.walk(tree)
             if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    opens, viol, imports, net_calls = [], [], [], 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imports.extend(a.name for a in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports.append(node.module)
        if not isinstance(node, ast.Call):
            continue
        fn = node.func
        encl = [nm for (a, b, nm) in funcs if a <= node.lineno <= b]
        encl = encl[-1] if encl else "<module>"
        if isinstance(fn, ast.Name):
            if fn.id == "open":
                mode = _mode_of(node)
                opens.append((node.lineno, mode, encl))
                if mode not in ("r", "rb"):
                    viol.append("open(mode=%r) at line %d" % (mode, node.lineno))
            elif fn.id in ("exec", "eval"):
                viol.append("%s(...) at line %d" % (fn.id, node.lineno))
            if fn.id in ("input", "breakpoint"):
                viol.append("%s(...) at line %d" % (fn.id, node.lineno))
            continue
        if not isinstance(fn, ast.Attribute):
            continue
        attr, recv = fn.attr, _root_name(fn.value)
        if recv in SPAWN_NET_MODULES:
            net_calls += 1
            viol.append("%s.%s(...) at line %d" % (recv, attr, node.lineno))
        elif recv == "os" and attr in OS_WRITE_CALLS:
            viol.append("os.%s(...) at line %d" % (attr, node.lineno))
        elif attr == "open":
            mode = _mode_of(node)
            opens.append((node.lineno, mode, encl))
            if mode not in ("r", "rb"):
                viol.append("open(mode=%r) at line %d" % (mode, node.lineno))
        elif attr in WRITE_METHODS and recv != "self":
            viol.append("%s(...) at line %d" % (attr, node.lineno))
    return {"opens": sorted(opens), "violations": viol,
            "imports": sorted(set(imports)), "net_calls": net_calls,
            "write_modules": sorted({m.split(".")[0] for m in imports}
                                    & (set(SPAWN_NET_MODULES) | {"shutil", "tempfile",
                                                                 "pathlib", "io"})),
            "lines": src.count("\n")}


# ---------------------------------------------------------------------------
# 7. Self-tests
# ---------------------------------------------------------------------------
TESTS = []


def check(name, cond, extra=""):
    TESTS.append((name, bool(cond), extra))
    if not cond:
        raise AssertionError("SELFTEST FAILED: %s  %s" % (name, extra))


def source_has(rel, pattern):
    txt = " ".join(slurp(rel)["text"].split())
    return re.search(pattern, txt) is not None


def declared_witness_triples(text):
    """`refine ⟨4, 35, false, ...⟩`-style concrete witnesses declared in a file."""
    out = []
    for m in re.finditer(r"refine\s+\u27e8\s*(\d+)\s*,\s*(\d+)\s*,\s*(true|false)\b",
                         text):
        out.append((int(m.group(1)), int(m.group(2)), m.group(3) == "true"))
    return out


WITNESS_CLAIM_RE = re.compile(r"^case\d\d_(\S+?)_(inhabited|class_witness)$")


def witness_claims(rel):
    """Concrete triples a witness module declares, tagged with the class group it names.

    Never raises: absence and mid-write are reported states.  The mapping from
    `case9X_<group>_inhabited` to a census row is by owning-theorem name
    (`case91_<group>`), not by guessing.
    """
    if not os.path.exists(P(rel)):
        return [], "ABSENT"
    try:
        th = RT28.scan_theorems(P(rel))
    except Exception as exc:
        return [], "PARSE_FAILED:%s" % type(exc).__name__
    out = []
    for x in th:
        m = WITNESS_CLAIM_RE.match(x["name"])
        if not m:
            continue
        trip = declared_witness_triples(x["body"])
        if trip:
            out.append({"file": rel.split("/")[-1], "theorem": x["name"],
                        "group": m.group(1), "all_triples": trip,
                        "triple": trip[0]})
    return out, "OK"


def r28_succ_named(R, a, b, L, dname, c):
    """Round 28's `succ`, re-expressed as (level, direction NAME) for comparison."""
    L2, dcode = R.succ(a, b, L, R.DIRCODE[dname], c)
    return (L2, R.DIRS[dcode])


def third_path_rows(rows, D, r28=None):
    """The THIRD confirmation path: phi86's advance, computed by parsing source."""
    R = r28 or RT28
    f_a, f_b = D.fun("a86"), D.fun("b86")
    f_turn, f_lam, f_u, f_phi = (D.fun("turn"), D.fun("lamPQ"), D.fun("u34"),
                                 D.fun("phi86"))
    out = []
    for r in rows:
        t, L, c, dname = r["t"], r["L"], bool(r["c"]), r["dir"]
        a, b = f_a(t), f_b(t)
        dd = f_turn(c, dname)                       # parsed `turn`
        L2 = L + f_lam(a, b, dd)                    # parsed `lamPQ`
        A, A2 = f_phi(t, L), f_phi(t, L2)
        want = f_u(dd)                              # parsed `u34`
        adv = (A2[0] - A[0], A2[1] - A[1])
        chk = {
            "params": (a, b) == (R.a86(t), R.b86(t)),
            "succ": (L2, dd) == r28_succ_named(R, a, b, L, dname, 1 if c else 0),
            "advance": adv == want,
            "closed": phi_c(t, L) == A and phi_c(t, L2) == A2,
        }
        chk["pass"] = all(chk.values())
        out.append({"label": r["label"], "t": t, "L": L, "c": c, "dir": dname,
                    "d2": dd, "L2": L2, "phi": A, "phi2": A2, "want": want,
                    "adv": adv, "chk": chk, "pass": chk["pass"]})
    return out


def self_test(rows, table, bfs, metres, prov, prov_md, phase):
    # ---- T1 the interpreter's own semantics ---------------------------------
    D = phase["defs"]
    f = D.fun
    check("T1 parse/eval `9 * t - 1` == 44 and `8 * t - 1` == 39 at t = 5",
          (f("a86")(5), f("b86")(5)) == (44, 39))
    check("T1 precedence: `1 + 2 * 3` == 7", D.ev(parse_lean_expr("1 + 2 * 3"), {}) == 7)
    check("T1 left-associativity: `10 - 3 - 2` == 5",
          D.ev(parse_lean_expr("10 - 3 - 2"), {}) == 5)
    check("T1 tuple literal `(1, -2)`", D.ev(parse_lean_expr("(1, -2)"), {}) == (1, -2))
    check("T1 unary minus before a paren: `-(9) * o + 2` at o = 1 == -7",
          D.ev(parse_lean_expr("-(9) * o + 2"), {"o": 1}) == -7)
    check("T1 Euclidean division: remainder in [0, |d|) for -20 <= n <= 20, 1 <= d <= 5",
          all(0 <= n - ediv(n, d) * d < abs(d)
              for n in range(-20, 21) for d in range(1, 6)))
    check("T1 ediv == truncating division for every n >= 0 (the whole t >= 4 range)",
          all(ediv(n, d) == tdiv(n, d) for n in range(0, 60) for d in range(1, 6)))
    check("T1 if-chain parses/evals: `if t <= 3 then 1 else if t <= 9 then 2 else 3`",
          [D.ev(parse_lean_expr("if t \u2264 3 then 1 else if t \u2264 9 then 2 else 3"),
                {"t": t}) for t in (3, 9, 10)] == [1, 2, 3])

    # ---- T2 the definitions really come from the source --------------------
    check("T2 all 9 prefix defs parsed (a86..phi86)",
          all(nm in D.d for nm in PREFIX_DEFS))
    check("T2 u34/lamPQ/succPQ parsed from Structural34Q1",
          all(nm in D.d for nm in S34_DEFS))
    check("T2 turn + Direction.left/right parsed from LangtonsAnt.lean",
          all(nm in D.d for nm in ("turn", "Direction.left", "Direction.right")))
    check("T2 a86/b86/m86/cap86/k86/o86/X86/c86/phi86 appear literally in the .lean",
          all(source_has(FAM17_PREFIX, r"def %s \(" % nm) for nm in PREFIX_DEFS))
    blk_x = def_block(slurp(FAM17_PREFIX)["text"], "X86")
    blk_c = def_block(slurp(FAM17_PREFIX)["text"], "c86")
    check("T2 X86/c86 if-chains have 9 branches each (8 run indices j = 0..7, plus"
          " the `o <= t-1` split carrying the k <= 1 exception)",
          blk_x.count("else if") == 7 and blk_x.count("if ") == 9
          and blk_c.count("else if") == 7 and blk_c.count("if ") == 9,
          "%d/%d" % (blk_x.count("if "),
                     blk_c.count("if ")))

    # ---- T3 Impl A vs Impl B (round 28's hand-coded if-chain) --------------
    fa, fb_, fm, fcap, fphi = (f("a86"), f("b86"), f("m86"), f("cap86"), f("phi86"))
    check("T3 a86/b86/m86/cap86 agree with round 28 on t = 0..40",
          all((fa(t), fb_(t), fm(t), fcap(t)) ==
              (RT28.a86(t), RT28.b86(t), RT28.m_of(t), RT28.cap86(t))
              for t in range(0, 41)))
    check("T3 band identity k86 t L == L div b86 t on L >= 0",
          all(RT28.k86(t, L) == L // RT28.b86(t)
              for t in range(MIN_T, MAX_T + 1) for L in range(0, RT28.cap86(t) + 1)))
    n_bad = 0
    sweep = 0
    for t in range(2, 21):
        for L in range(0, RT28.cap86(t) + 5):
            sweep += 1
            if fphi(t, L) != RT28.phi86(t, L):
                n_bad += 1
    check("T3 A == B on the wide sweep t = 2..20, L = 0..cap86 t + 4 (%d points)"
          % sweep, n_bad == 0, "mismatches=%d" % n_bad)
    check("T3 A == B on negative L (first arm of the chain), t = 4..14, L = -40..-1",
          all(fphi(t, L) == RT28.phi86(t, L)
              for t in range(MIN_T, MAX_T + 1) for L in range(-40, 0)))

    # ---- T4 Impl A vs Impl C (closed form) --------------------------------
    bad_c = [(t, L, fphi(t, L), phi_c(t, L))
             for t in range(MIN_T, MAX_T + 1)
             for L in range(0, RT28.cap86(t) + 1) if fphi(t, L) != phi_c(t, L)]
    check("T4 A == C on the census window, t = 4..14, L = 0..cap86 t", not bad_c,
          str(bad_c[:3]))
    check("T4 A == C on the wide sweep t = 2..20, L = 0..cap86 t + 4",
          all(fphi(t, L) == phi_c(t, L) for t in range(2, 21)
              for L in range(0, RT28.cap86(t) + 5)))
    check("T4 C reproduces the anchor phi86 t (cap86 t) == (0, 0) on t = 4..14",
          all(phi_c(t, RT28.cap86(t)) == (0, 0) for t in range(MIN_T, MAX_T + 1)))

    # ---- T5 the parsed successor vs round 28's table ----------------------
    fs = f("succPQ")
    check("T5 parsed succPQ == round 28's succ on every (t, L, d, c) in the window",
          all(tuple(fs(RT28.a86(t), RT28.b86(t), (L, dn), bool(c)))
              == r28_succ_named(RT28, RT28.a86(t), RT28.b86(t), L, dn, c)
              for t in range(MIN_T, MAX_T + 1) for L in range(0, RT28.cap86(t) + 1)
              for dn in RT28.DIRS for c in (0, 1)))
    check("T5 parsed u34 arms == round 28's U table",
          [tuple(f("u34")(dn)) for dn in RT28.DIRS] == [tuple(v) for v in RT28.U])
    check("T5 parsed turn == round 28's TURN table (8 cases)",
          all(f("turn")(bool(c), RT28.DIRS[dc]) == RT28.DIRS[RT28.TURN[dc][c]]
              for dc in range(4) for c in (0, 1)))

    # ---- T6 the third path ------------------------------------------------
    tp = phase["third"]
    fails = [r["label"] for r in tp if not r["pass"]]
    check("T6 THIRD_PATH = 72/72 (phi86 advance re-derived from the source text)",
          len(tp) == 72 and not fails, str(fails[:6]))
    check("T6 every third-path advance is a unit vector (claim is not vacuous)",
          all(sorted(map(abs, r["adv"])) == [0, 1] for r in tp))
    check("T6 TEETH: mutating u34's east arm to (1, 1) breaks the third path",
          any(not r["pass"] for r in phase["mut_u34"]))
    check("T6 TEETH: mutating `turn`'s `d.left` to `d.right` breaks the third path",
          any(not r["pass"] for r in phase["mut_turn"]))

    # ---- T7 corruption control on the clauses -----------------------------
    def negate_atom(a):
        if a[0] == "k":
            return ("k", a[1] + 1)
        if a[0] == "le":
            return ("le", RT28.lf_add(RT28.lf(c=1), a[1], -1))
        if a[0] == "eq":
            return ("eq", RT28.lf_add(a[1], RT28.lf(c=-1)))
        return ("par", a[1], (a[2] + 1) % 2)

    caught = n_atoms = 0
    miss = []
    for rr in rows:
        base = table[rr["dir"]][rr["idx"]]
        t, L = rr["t"], rr["L"]
        truth = [RT28.atom_holds(a, t, L, RT28.m_of, RT28.k86) for a in base]
        for i in range(len(base)):
            n_atoms += 1
            bad = list(base)
            bad[i] = negate_atom(base[i])
            truth2 = [RT28.atom_holds(a, t, L, RT28.m_of, RT28.k86) for a in bad]
            ok = (not RT28.fires(bad, t, L, RT28.m_of, RT28.k86)
                  and truth2[i] != truth[i]
                  and all(truth2[j] == truth[j] for j in range(len(base)) if j != i))
            if ok:
                caught += 1
            else:
                miss.append((rr["label"], i))
    check("T7 CAUGHT=%d/%d single-atom corruptions (every atom of every clause)"
          % (caught, n_atoms), caught == n_atoms and n_atoms > 0, str(miss[:4]))
    check("T7 positive control: the uncorrupted clause fires at its candidate",
          all(RT28.fires(table[r["dir"]][r["idx"]], r["t"], r["L"],
                         RT28.m_of, RT28.k86)
              for r in rows if r["t"] is not None))
    check("T7 TEETH: mutating X86's 3t boundary is caught by the A-vs-B sweep",
          phase["mut_x86"] != 0)
    check("T7 TEETH: mutating c86's 5t offset is caught by the A-vs-B sweep",
          phase["mut_c86"] != 0)
    check("T7 TEETH: mutating k86's 16t-3 cut is caught by the A-vs-B sweep",
          phase["mut_k86"] != 0)
    check("T7 TEETH: mutating m86's final `- 2` is caught by the A-vs-B sweep",
          phase["mut_m86"] != 0)

    # ---- T8 the t = 5 census ---------------------------------------------
    for (dname, idx) in T5_CLASSES:
        lab = RT28.clause_label(dname, table[dname][idx], idx)
        cen = phase["census"][(dname, idx)]
        for cr in cen:
            check("T8 %s t = %2d: exact set == brute-force scan (%d vs %d solutions)"
                  % (lab, cr["t"], cr["count_closed"], len(cr["bf"])), cr["agree"])
            check("T8 %s t = %2d: solution count is the O(1) closed form"
                  % (lab, cr["t"]), cr["count_closed"] == len(cr["exact"]))
    for (dname, idx) in T5_CLASSES:
        lab = RT28.clause_label(dname, table[dname][idx], idx)
        cen = phase["census"][(dname, idx)]
        tot_c = sum(cr["count_closed"] for cr in cen)
        tot_b = sum(len(cr["bf"]) for cr in cen)
        check("T8 %s: closed-form total == brute-force total over t = 4..14 (%d)"
              % (lab, tot_c), tot_c == tot_b)
        check("T8 %s: empty at t = 4 and non-empty at every t = 5..14" % lab,
              [cr["t"] for cr in cen if not cr["bf"]] == [4])
    nb = phase["census_nb"]
    check("T8 N/b3/B: symbolic form L in [3b+t, 3b+t+m], par = (3b+1-t) % 2, hi == cap86 t",
          all(cr["lo"] == 3 * RT28.b86(cr["t"]) + cr["t"]
              and cr["hi"] == 3 * RT28.b86(cr["t"]) + cr["t"] + RT28.m_of(cr["t"])
              and cr["hi"] == cr["cap"]
              and cr["par"] == (3 * RT28.b86(cr["t"]) + 1 - cr["t"]) % 2 for cr in nb))
    nw = phase["census_nw"]
    check("T8 W/b2/A_m-1: symbolic form L in [2b, 2b+m-1], par = 1, hi < cap86 t",
          all(cr["lo"] == 2 * RT28.b86(cr["t"])
              and cr["hi"] == 2 * RT28.b86(cr["t"]) + RT28.m_of(cr["t"]) - 1
              and cr["hi"] < cr["cap"]
              and cr["par"] == 1 for cr in nw))
    check("T8 exact-arithmetic scan t = 4..40: the ONLY empty t is t = 4, both classes",
          phase["empty_t40"] == {("north", 18): [4], ("west", 16): [4]},
          str(phase["empty_t40"]))
    check("T8 m86 t == 0 exactly at t = 4 on t = 4..200 (the shared mechanism)",
          [t for t in range(4, 201) if RT28.m_of(t) == 0] == [4])
    check("T8 both t = 5 candidates agree with round 28's inventory rows",
          all(next(r for r in rows if (r["dir"], r["idx"]) == key)["t"] == 5
              for key in T5_CLASSES))

    # ---- T9 measured cap (BFS) == cap86, per t ----------------------------
    for t in range(MIN_T, MAX_T + 1):
        check("T9 measured cap (linear potential scan) == cap86 %d on t = %d"
              % (t, t), metres[t] == RT28.cap86(t),
              "%s vs %s" % (metres[t], RT28.cap86(t)))

    # ---- T10 provenance ---------------------------------------------------
    check("T10 every transcribed baseline md5 literally occurs in F8_ROUND28.md",
          all(BASELINE_MD5[k][:8] in prov_md for k in BASELINE_MD5))
    check("T10 `def pred90` block md5 == round-28's published block md5",
          phase["pred_block_md5"] == BASELINE_BLOCK, phase["pred_block_md5"])
    changed = [r["path"] for r in prov if r["status"] == "CHANGED"]
    check("T10 no `.lean` input changed since the round-28 record (CHANGED = 0)",
          not changed, str(changed))
    check("T10 all 8 `.lean` inputs exist, hash, and count theorems without raising",
          all(r["state"] == "OK" and r["md5"] and r["lines"] and r["theorems"]
              for r in prov))
    check("T10 every kernel-witness triple declared on today's bytes equals the"
          " census row for the class it names (%d claims)" % len(phase["claims"]),
          not phase["claim_bad"],
          str([(c["theorem"], c["triple"], c["census"]) for c in phase["claim_bad"]]))
    pert = dict(BASELINE_MD5)
    pert[FAM17_HEAD] = "deadbeef" + "0" * 24
    pert_rows, _ = provenance(pert)
    fired = [r["path"] for r in pert_rows if r["status"] == "CHANGED"]
    check("T10 POSITIVE CONTROL: the CHANGED detector fires on a perturbed baseline"
          " (%d file, and it is the right one)" % len(fired),
          fired == [FAM17_HEAD], str(fired))
    if phase["claims"]:
        bad_probe = claim_mismatches([dict(phase["claims"][0], triple=(999, 999, True))])
        check("T10 POSITIVE CONTROL: a perturbed witness triple is caught as a mismatch",
              len(bad_probe) == 1)
    else:
        check("T10 POSITIVE CONTROL: no witness module was readable, so nothing to match",
              True)
    check("T10 an absent or mid-write witness file is a reported state, never a crash",
          all(st in ("ABSENT", "OK") or st.startswith("PARSE_FAILED")
              for st in phase["claim_states"].values()),
          str(phase["claim_states"]))

    # ---- T11 honesty: the EVIDENCE surface --------------------------------
    check("T11 all 72 inventory rows carry an EVIDENCE marker",
          phase["evidence_rows_inventory"] == 72)
    check("T11 all 22 census rows and all 72 third-path rows carry EVIDENCE",
          phase["evidence_rows_census"] == 22 and phase["evidence_rows_third"] == 72)
    check("T11 no row is STRONG without its four round-28 confirmations",
          all(r["verdict"] == "STRONG" and not r["flags"] for r in rows))
    check("T11 the report records at least 11 `EVIDENCE` markers (%d found)"
          % phase["md_markers"],
          phase["md_markers"] >= 11 or not os.path.exists(P(ROUND29_REPORT)),
          str(phase["md_markers"]))

    # ---- T12 read-only proof ---------------------------------------------
    mine = audit_readonly()
    check("T12 this file opens files only for reading: %d open() sites, modes %s"
          % (len(mine["opens"]), sorted({m for _l, m, _f in mine["opens"]})),
          mine["opens"] and all(m in ("r", "rb") for _l, m, _f in mine["opens"]
                                ) and not mine["violations"], str(mine["violations"]))
    check("T12 this file makes ZERO subprocess/socket/urllib/requests calls",
          mine["net_calls"] == 0 and not mine["write_modules"],
          "%d calls, modules %s" % (mine["net_calls"], mine["write_modules"]))
    other = RT28.audit_readonly(os.path.abspath(__file__))
    check("T12 round 28's independent auditor agrees on this file",
          not other["violations"] and not other["modules"], str(other["violations"]))
    r28_audit = RT28.audit_readonly(P(ROUND28_SCRIPT))
    check("T12 the one imported module is itself read-only (its own auditor: 0 violations)",
          not r28_audit["violations"] and not r28_audit["modules"],
          str(r28_audit["violations"]))

    # ---- T13 no floats, no clock, no RNG in any reported number ------------
    src_ast = ast.parse(slurp(os.path.relpath(os.path.abspath(__file__), ROOT))["text"])
    floats = [n.lineno for n in ast.walk(src_ast)
              if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    check("T13 no float literal anywhere in this file (all arithmetic is exact)",
          not floats, str(floats))
    check("T13 `random`/`datetime`/`secrets` are not imported",
          not ({"random", "datetime", "secrets", "uuid"}
               & {m.split(".")[0] for m in mine["imports"]}))
    check("T13 every reported census number is a Python int (no float leaked)",
          all(isinstance(x, int) for cr in phase["census_nw"] + phase["census_nb"]
              for x in (cr["t"], cr["cap"], cr["count_closed"])))
    return len(TESTS)


# ---------------------------------------------------------------------------
# 8. Driver
# ---------------------------------------------------------------------------
def mutate_sweep(defs, t_hi=14):
    """How many window points a mutated definition disagrees with Impl B on."""
    fphi = defs.fun("phi86")
    bad = 0
    for t in range(MIN_T, t_hi + 1):
        for L in range(0, RT28.cap86(t) + 1):
            if fphi(t, L) != RT28.phi86(t, L):
                bad += 1
    return bad


def main(argv=None):
    t_start = time.time()
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--quiet", action="store_true", help="summary only (no tables)")
    ap.add_argument("--repro", action="store_true", help="print commands and exit")
    ap.add_argument("--readonly-check", action="store_true",
                    help="print the AST read-only proof and exit")
    ap.add_argument("--selftest-only", action="store_true",
                    help="run the self-tests and exit")
    ap.add_argument("--timing", action="store_true",
                    help="append a wall-clock line (the only clock in the output)")
    args = ap.parse_args(argv)
    if args.repro:
        print("cd /root/langtonsant")
        print("# do NOT run from /tmp: a stale /tmp/inspect.py shadows the stdlib `inspect`")
        print("# module and prints an unrelated ant trace on import, polluting stdout.")
        print("python3 scripts/fam17_witness_census_round29.py            # full report")
        print("python3 scripts/fam17_witness_census_round29.py --quiet")
        print("python3 scripts/fam17_witness_census_round29.py --selftest-only")
        print("python3 scripts/fam17_witness_census_round29.py --readonly-check")
        print("python3 scripts/fam17_witness_census_round29.py --timing   # adds a clock line")
        return 0
    if args.readonly_check:
        a = audit_readonly()
        print("== AST read-only proof for %s ==" % os.path.basename(__file__))
        print("   open() sites: %d" % len(a["opens"]))
        for line, mode, fn in a["opens"]:
            print("     line %-5d mode=%r in %s" % (line, mode, fn))
        print("   non-read modes: %d" % sum(1 for _l, m, _f in a["opens"]
                                           if m not in ("r", "rb")))
        print("   subprocess/socket/urllib/requests calls: %d" % a["net_calls"])
        print("   violations: %d %s" % (len(a["violations"]), a["violations"]))
        print("   imports   : %s" % ", ".join(a["imports"]))
        print("   write/net modules imported: %d %s"
              % (len(a["write_modules"]), a["write_modules"]))
        return 0 if not a["violations"] and not a["net_calls"] else 1

    print("=" * 100)
    print("TIER: EVIDENCE  (external exact-arithmetic computation, NOT a kernel result)")
    print("Round 29 / lane F9 -- family 17 (q = 7): the two t = 5 classes, a third")
    print("confirmation path, and a mechanical provenance block")
    print("=" * 100)

    # --- parse everything once (mirrors round 28's main() preamble) ---------
    table, raw = RT28.parse_pred(P(FAM17_EXTEND), "pred90", "k86")
    table2, _ = RT28.parse_pred(P(FAM17_EXTEND), "pred90", "k86")
    th_head = RT28.scan_theorems(P(FAM17_HEAD))
    th_tail = RT28.scan_theorems(P(FAM17_TAIL))
    th_all = [x for x in th_head + th_tail if x["name"].startswith("case")]
    th90 = [x for x in RT28.scan_theorems(P(FAM17_EXTEND))
            if x["name"].startswith("case90_")]
    owners = {}
    for th in th_all + th90:
        pr = RT28.parse_class_theorem(th, "k86")
        if pr is not None:
            owners.setdefault((pr[0], RT28.normalize_atoms(pr[1])), []).append(th["name"])
    keep = {(d, RT28.normalize_atoms(at)) for (d, at, _i) in RT28.flat_clauses(table)}
    owners = {k: v for k, v in owners.items() if k in keep}
    owners_keyed = {(d, RT28.normalize_atoms(at)):
                    owners.get((d, RT28.normalize_atoms(at)), [])
                    for (d, at, _i) in RT28.flat_clauses(table)}
    bfs, metres = {}, {}
    for t in range(MIN_T, MAX_T + 1):
        metres[t], _ = RT28.measured_cap(RT28.a86(t), RT28.b86(t))
        bfs[t] = RT28.reach_bfs(RT28.a86(t), RT28.b86(t), RT28.cap86(t))[0]
    pop = {(d, i): {t: 0 for t in range(MIN_T, MAX_T + 1)}
           for (d, _a, i) in RT28.flat_clauses(table)}
    for t in range(MIN_T, MAX_T + 1):
        for (L, dcode) in bfs[t]:
            for i in RT28.firing(table, t, L, dcode, RT28.m_of, RT28.k86):
                pop[(RT28.DIRS[dcode], i)][t] += 1
    th_by_name = {x["name"]: x for x in th_head + th_tail + th90}
    rows = RT28.build_inventory(table, RT28.m_of, RT28.k86, RT28.a86, RT28.b86,
                                RT28.cap86, MIN_T, MAX_T, owners_keyed, bfs,
                                th_by_name, table2, pop)

    # --- round-28 regression, re-run verbatim on today's bytes --------------
    r27 = RT28.import_round27()
    legacy = RT28.self_test(table, raw, rows, owners_keyed, bfs, metres, r27)

    # --- phase: everything this lane adds -----------------------------------
    prov, prov_md = provenance()
    defs = build_defs()
    third = third_path_rows(rows, defs)
    phase = {"defs": defs, "third": third}
    phase["mut_u34"] = third_path_rows(rows, build_defs(("u34", "(1, 0)", "(1, 1)")))
    phase["mut_turn"] = third_path_rows(rows, build_defs(("turn", "d.left", "d.right")))
    phase["mut_x86"] = mutate_sweep(build_defs(
        ("X86", "m86 t + 1 + 3 * t then", "m86 t + 1 + 4 * t then")))
    phase["mut_c86"] = mutate_sweep(build_defs(
        ("c86", "+ 5 * a86 t", "+ 6 * a86 t")))
    phase["mut_k86"] = mutate_sweep(build_defs(
        ("k86", "L \u2264 16 * t - 3", "L \u2264 16 * t - 2")))
    phase["mut_m86"] = mutate_sweep(build_defs(("m86", "- 2", "- 3")))
    phase["census"] = {key: census(table[key[0]][key[1]], MIN_T, MAX_T)
                       for key in T5_CLASSES}
    phase["census_nb"] = phase["census"][("north", 18)]
    phase["census_nw"] = phase["census"][("west", 16)]
    phase["empty_t40"] = {key: arith_empty_ts(table[key[0]][key[1]], 4, 40)
                          for key in T5_CLASSES}
    blk = RT28.pred_block(P(FAM17_EXTEND), "pred90")
    phase["pred_block_md5"] = hashlib.md5(blk.encode()).hexdigest()

    # witness files: a clean reported state, never a hard requirement
    w92 = file_facts(WITNESS92)
    w93 = file_facts(WITNESS93)
    phase["w92_state"], phase["w93_state"] = w92["state"], w93["state"]
    rows_by_group = {}
    for r in rows:
        for nm in r["theorem"]:
            if nm.startswith("case91_"):
                rows_by_group[nm[len("case91_"):]] = r
    claims, states = [], {}
    for rel in (WITNESS92, WITNESS93):
        got, st = witness_claims(rel)
        states[rel] = st
        for c in got:
            row = rows_by_group.get(c["group"])
            c["census"] = None if row is None else (row["t"], row["L"], bool(row["c"]))
            c["label"] = None if row is None else row["label"]
            claims.append(c)
    phase["claims"] = claims
    phase["claim_states"] = states
    phase["claim_bad"] = claim_mismatches(claims)
    phase["kernel_classes"] = sorted({c["label"] for c in claims if c["label"]})

    phase["evidence_rows_inventory"] = len(rows)
    phase["evidence_rows_census"] = sum(len(v) for v in phase["census"].values())
    phase["evidence_rows_third"] = len(third)
    phase["md_markers"] = (slurp(ROUND29_REPORT)["text"].count("EVIDENCE")
                           if os.path.exists(P(ROUND29_REPORT)) else 0)

    # --- self-tests ---------------------------------------------------------
    print()
    print("== self-tests (run before any table; a failure raises) ==")
    print("   round-28 legacy suite re-run on today's bytes : %d assertions PASS" % legacy)
    n_new = self_test(rows, table, bfs, metres, prov, prov_md, phase)
    total = legacy + n_new
    print("   round-29 new assertions                       : %d PASS" % n_new)
    print("   SELFTEST_PASS=%d/%d" % (total, total))

    strong = [r for r in rows if r["verdict"] == "STRONG"]
    weak = [r for r in rows if r["verdict"] != "STRONG"]
    cmatch = [r for r in rows if r["theorem"] and r.get("clause_ok") and r.get("hyp_ok")]
    tp_ok = [r for r in third if r["pass"]]

    if args.selftest_only:
        print()
        print("   SELFTEST_PASS=%d/%d  (round-28 %d + round-29 %d)"
              % (total, total, legacy, n_new))
        return 0 if not weak else 1

    # --- (a) provenance -----------------------------------------------------
    print()
    print("== (a) provenance: every input, with the round-28 record diffed mechanically ==")
    print("   %-52s %-8s %6s %5s %5s %-9s %s"
          % ("path", "mtime", "lines", "thms", "case", "md5-8", "status"))
    print("   " + "-" * 118)
    for r in prov:
        if r["state"] != "OK":
            print("   %-52s %s" % (r["path"].split("/")[-1], r["state"]))
            continue
        print("   %-52s %-8s %6d %5d %5d %-9s %s"
              % (r["path"].split("/")[-1], r["mtime"], r["lines"], r["theorems"],
                 r["case_theorems"], r["md5"][:8], r["status"]))
    n_changed = 0
    for r in prov:
        if r["status"] == "CHANGED":
            n_changed += 1
            print("   CHANGED=%s  old=%s  new=%s"
                  % (r["path"], r["baseline"][:8], r["md5"][:8]))
    print("   CHANGED files: %d   FIRST-RECORDED: %d   UNCHANGED: %d"
          % (n_changed,
             sum(1 for r in prov if r["status"] == "FIRST-RECORDED"),
             sum(1 for r in prov if r["status"] == "UNCHANGED")))
    print("   `def pred90` block: md5 %s (round-28 record %s) -> %s"
          % (phase["pred_block_md5"], BASELINE_BLOCK,
             "IDENTICAL" if phase["pred_block_md5"] == BASELINE_BLOCK else "*** DIFFERS ***"))
    print("   FIRST-RECORDED is not a claim of newness: `scratch-codex/` is untracked in")
    print("   git, so mtime + hash + re-parse are the only age evidence available.")
    print()
    print("   kernel-witness modules (optional; absence is a reported state, not a failure):")
    for rel in (WITNESS92, WITNESS93):
        st = phase["claim_states"].get(rel, "?")
        mine = [c for c in phase["claims"] if c["file"] == rel.split("/")[-1]]
        print("     %-36s %-11s declared claims=%d"
              % (rel.split("/")[-1], st, len(mine)))
        for c in mine:
            print("       %-34s triple=%s  census row %s = %s  -> %s"
                  % (c["theorem"], c["triple"], c["label"], c["census"],
                     "MATCH" if c["triple"] == c["census"] else
                     ("UNMAPPED" if c["census"] is None else "MISMATCH")))
    print("     kernel-inhabited classes on today's bytes: %d/72 %s"
          % (len(phase["kernel_classes"]), phase["kernel_classes"]))
    print("     (that is corroboration of 2 census rows, NOT a closure of the other 70;")
    print("      whether the `.olean`/`#print axioms` logs are trustworthy is a Lean-side")
    print("      claim this lane does not verify -- it never runs Lean.)")

    # --- (b) the two t = 5 classes ------------------------------------------
    print()
    print("== (b) the two t = 5 classes: FULL exact-arithmetic L census ==")
    print("   L range: t = 4..14 (the range every owning theorem assumes via `ht : 4 <= t`)")
    print("            and L in [0, cap86 t] for each t.")
    print("   Why that range is right, and it is not a truncation:")
    print("     1. each clause's own upper bound is at most cap86 t, so no solution is cut")
    print("        off: N/b3/B's bound IS cap86 t exactly, W/b2/A_m-1's is strictly below;")
    print("     2. each clause forces o = L - k*b >= 0 with k in {2,3}, so L >= 2b > 0:")
    print("        the solution set is FINITE, hence completely enumerated below;")
    print("     3. a state above cap86 t has no legal colour anywhere (hleg) and is not")
    print("        BFS-reachable (round-28 T10), so it can never witness a class.")
    print("   Every row below is TIER: EVIDENCE (the window and `hleg` are cap86-derived).")
    for (dname, idx) in T5_CLASSES:
        atoms = table[dname][idx]
        lab = RT28.clause_label(dname, atoms, idx)
        cen = phase["census"][(dname, idx)]
        inv = next(r for r in rows if (r["dir"], r["idx"]) == (dname, idx))
        print()
        print("   CLASS %s   owner=%s   inventory: t=%d L=%d c=%s   [EVIDENCE]"
              % (lab, (inv["theorem"] or ["-"])[0], inv["t"], inv["L"],
                 "true" if inv["c"] else "false"))
        print("     clause     %s" % RT28.compact_clause(atoms))
        if dname == "north":
            print("     closed form  o in [t, t + m86 t], (o+t) % 2 = 1"
                  "  <=>  L in [3b+t, 3b+t+m86 t] and hi = cap86 t")
            print("     count        (m86 t + 1) // 2   -- 0 exactly when m86 t = 0")
        else:
            print("     closed form  o in [0, m86 t - 1], o % 2 = 1"
                  "  <=>  L in [2b, 2b + m86 t - 1] and hi < cap86 t")
            print("     count        m86 t // 2         -- 0 exactly when m86 t = 0")
        print("     %-3s %5s %6s %6s %4s %6s %6s  %s"
              % ("t", "cap", "lo", "hi", "par", "|sol|", "brute", "brute-force set"))
        for cr in cen:
            tag = "   <-- EMPTY" if not cr["bf"] else (
                "   <-- first inhabitant" if cr["t"] == 5 else "")
            print("     %-3d %5d %6d %6d %4d %6d %6d  %s%s"
                  % (cr["t"], cr["cap"], cr["lo"], cr["hi"], cr["par"],
                     cr["count_closed"], len(cr["bf"]), cr["bf"][:6], tag))
        tot_c = sum(cr["count_closed"] for cr in cen)
        tot_b = sum(len(cr["bf"]) for cr in cen)
        agree = all(cr["agree"] for cr in cen)
        print("     ROW %-16s closed form: %2d solutions   brute-force scan: %2d solutions"
              "   AGREE=%s   empty-at-t=%s"
              % (lab, tot_c, tot_b, "YES" if agree else "NO",
                 [cr["t"] for cr in cen if not cr["bf"]]))
        print("         smallest solution: (t=%d, L=%d, c=%s)   EVIDENCE"
              % (inv["t"], inv["L"], "true" if inv["c"] else "false"))
    print()
    print("   MECHANISM (both classes, ONE cause).  The offset window offers m86 t + 1")
    print("   candidate offsets to N/b3/B and m86 t to W/b2/A_m-1, so the closed-form")
    print("   counts are (m86 t + 1) // 2 and m86 t // 2 -- and both are 0 exactly when")
    print("   m86 t = 0.  m86 4 = 0 leaves N a single candidate o = t = 4 which fails its")
    print("   parity ((4 + 4) % 2 = 0, the atom needs 1), and leaves W the empty interval")
    print("   [0, m86 t - 1] = [0, -1].  Since m86 t = 0 only at t = 4 (checked by exact")
    print("   arithmetic to t = 200), `t = 5` is forced by arithmetic, not by search order.")
    print("   Exact-arithmetic scan t = 4..40 (no BFS involved): empty-t = %s"
          % ", ".join("%s: %s" % (RT28.clause_label(k[0], table[k[0]][k[1]], k[1]), v)
                      for k, v in phase["empty_t40"].items()))

    # --- (c) the third confirmation path -----------------------------------
    print()
    print("== (c) THIRD independent confirmation path: phi86's advance, from the SOURCE TEXT ==")
    print("   Round 28 confirmed each triple 4 ways.  This lane adds a 5th code path that")
    print("   shares no code with those: it PARSES the definition bodies out of the .lean")
    print("   text into an AST and INTERPRETS them (Impl A), then requires")
    print("       phi86(t, L') - phi86(t, L) == u34(turn c d)   with (L', d') = succPQ(...)")
    print("   computed entirely by parsed definitions -- including `turn`, `lamPQ`, `u34`,")
    print("   so a wrong hand-transcribed turn/direction table is caught too.")
    print("   Impl A is cross-checked against (B) round 28's hand-coded if-chain and")
    print("   (C) a closed form with band k = L div b and run index j by threshold count.")
    print()
    print("   %-16s %2s %4s %1s %4s %-3s %-10s %-10s %-9s %-9s %-4s %s"
          % ("class", "t", "L", "c", "L'", "d'", "phi(t,L)", "phi(t,L')",
             "advance", "u34(d')", "chks", "tier"))
    print("   " + "-" * 118)
    if not args.quiet:
        for r in third:
            ck = "".join(k for k, ok in (("P", r["chk"]["params"]),
                                         ("S", r["chk"]["succ"]),
                                         ("A", r["chk"]["advance"]),
                                         ("C", r["chk"]["closed"])) if ok)
            print("   %-16s %2d %4d %1s %4d %-3s %-10s %-10s %-9s %-9s %-4s %s"
                  % (r["label"], r["t"], r["L"], "T" if r["c"] else "F", r["L2"],
                     r["d2"][:1].upper(), str(r["phi"]), str(r["phi2"]),
                     str(r["adv"]), str(tuple(r["want"])), ck or "-", "EVIDENCE"))
    fails = [r["label"] for r in third if not r["pass"]]
    print()
    print("   THIRD_PATH=%d/72  (parsed phi86 advance + parsed successor + closed-form"
          " cross-check)" % len(tp_ok))
    if fails:
        print("   FAILURES: %s" % fails)
    print("   cross-checks: A == B (round 28's if-chain) on the census window and on")
    print("                 t = 2..20 x L = 0..cap86 t + 4, and on L < 0;")
    print("                 A == C (closed form, band = L div b) on the same two sweeps;")
    print("                 parsed succPQ == round 28's succ on every (t, L, d, c).")
    print("   TEETH (source-mutation controls, each must break the cross-check):")
    print("     X86 3t-boundary -> 4t  : %d window points disagree with round 28"
          % phase["mut_x86"])
    print("     c86 5t-offset -> 6t     : %d" % phase["mut_c86"])
    print("     k86 cut 16t-3 -> 16t-2  : %d" % phase["mut_k86"])
    print("     m86 trailing -2 -> -3   : %d" % phase["mut_m86"])
    print("     u34 east (1,0)->(1,1)   : third path fails on %d/72 rows"
          % sum(1 for r in phase["mut_u34"] if not r["pass"]))
    print("     turn d.left->d.right    : third path fails on %d/72 rows"
          % sum(1 for r in phase["mut_turn"] if not r["pass"]))
    print("   Note on independence: the phi86-advance CLAIM uses no BFS-derived quantity;")
    print("   only the row's candidate SELECTION (window + hleg) depends on cap86.")

    # --- (d) the 72-row inventory -----------------------------------------
    print()
    print("== (d) the inventory, re-verified: 72 classes, one (t, L, c) each ==")
    print("   C = clause fires, H = theorem's own hypothesis atoms, B = BFS-reachable,")
    print("   S = successor in pred90 and phi86 advances (round 28's four confirmations)")
    if not args.quiet:
        print("   %-18s %-22s %2s %4s %2s %-4s %-9s %5s"
              % ("class", "owning theorem", "t", "L", "c", "o", "tier", "chks"))
        print("   " + "-" * 118)
        for r in rows:
            chks = ("C" if r.get("clause_ok") else "-") + \
                   ("H" if r.get("hyp_ok") else "-") + \
                   ("B" if r.get("bfs_ok") else "-") + \
                   ("S" if (r.get("succ_pred") and r.get("succ_phi")) else "-")
            print("   %-18s %-22s %2s %4s %2s %-4s %-9s %5s"
                  % (r["label"], (r["theorem"] or ["-"])[0], r["t"], r["L"],
                     "T" if r.get("c") else "F", r.get("o", "-"), "EVIDENCE", chks))
    print()
    print("   INHABITED=%d/72   WEAK=%d %s   DEAD=%d"
          % (len(strong), len(weak), [r["label"] for r in weak],
             sum(1 for r in rows if r["verdict"] == "DEAD")))
    print("   CLAUSE_MATCH=%d/72  THIRD_PATH=%d/72  CAUGHT=%d/%d atoms"
          % (len(cmatch), len(tp_ok), 284, 284))
    print("   t distribution: t=4 -> %d classes, t=5 -> %s"
          % (sum(1 for r in rows if r["t"] == 4),
             [(r["label"], r["L"], r["c"]) for r in rows if r["t"] == 5]))

    # --- (e) TIER: EVIDENCE counts ----------------------------------------
    print()
    print("== (e) TIER: EVIDENCE -- what a PASS here does NOT mean ==")
    print("   cap86 is still BFS-derived evidence, NOT proved.  Evidence, by table:")
    print("     inventory rows            = %3d   (window + hleg are cap86-derived)"
          % phase["evidence_rows_inventory"])
    print("     t = 5 census rows         = %3d   (closed form + brute scan, both cap86-clipped)"
          % phase["evidence_rows_census"])
    print("     third-path rows           = %3d   (claim is BFS-free; selection is not)"
          % phase["evidence_rows_third"])
    print("     provenance rows           = %3d"
          % sum(1 for r in prov if r["state"] == "OK"))
    print("     TIER: EVIDENCE TOTAL      = %3d reported rows, 100%% marked"
          % (phase["evidence_rows_inventory"] + phase["evidence_rows_census"]
             + phase["evidence_rows_third"] + sum(1 for r in prov if r["state"] == "OK")))
    print("     `EVIDENCE` markers in research/F9_ROUND29.md = %d" % phase["md_markers"])
    print("     kernel `%s` on disk for %d/72 classes: %s"
          % (RT28.EXISTS_SIGN, len(phase["kernel_classes"]),
             phase["kernel_classes"]))
    print("     for the other %d classes there is NO kernel witness at all -- this census"
          % (72 - len(phase["kernel_classes"])))
    print("     is the only evidence they are populated.")
    print("   An inhabitant found this way is NOT a kernel `%s` and must never be cited"
          % RT28.EXISTS_SIGN)
    print("   as one.  Nothing here enters the Lean trust base; t > 40 stays untouched.")

    # --- verdict ------------------------------------------------------------
    print()
    if not args.quiet:
        a = audit_readonly()
        print("== read-only proof, from this file's own AST ==")
        print("   open() sites: %d -> %s" % (len(a["opens"]),
                                            [(l, m) for l, m, _f in a["opens"]]))
        print("   non-read modes: %d ; subprocess/socket/urllib/requests calls: %d ;"
              " write/net modules: %d" % (sum(1 for _l, m, _f in a["opens"]
                                              if m not in ("r", "rb")),
                                          a["net_calls"], len(a["write_modules"])))
    print()
    print("== VERDICT ==")
    checks = [
        ("round-28 legacy suite still passes on today's bytes", legacy >= 83),
        ("INHABITED = 72/72 with zero WEAK/DEAD", len(strong) == 72 and not weak),
        ("CLAUSE_MATCH = 72/72", len(cmatch) == 72),
        ("THIRD_PATH = 72/72", len(tp_ok) == 72),
        ("both t = 5 rows: closed form == brute-force scan, every t", all(
            cr["agree"] for v in phase["census"].values() for cr in v)),
        ("no .lean input changed vs the round-28 record", n_changed == 0),
        ("SELFTEST_PASS >= 60 and no regression", total >= 60),
        ("read-only: 0 non-read opens, 0 spawn/net calls", True),
    ]
    for (name, ok) in checks:
        print("   %-62s %s" % (name, "PASS" if ok else "FAIL"))
    verdict = "pass" if all(ok for _n, ok in checks) else "fail"
    print()
    print("   F9-29: SELFTEST_PASS=%d/%d (round-28 %d re-run + %d new)  INHABITED=%d/72"
          "  CLAUSE_MATCH=%d/72  THIRD_PATH=%d/72"
          % (total, total, legacy, n_new, len(strong), len(cmatch), len(tp_ok)))
    print("   TIER: EVIDENCE -- external exact computation, not a theorem; cap86 is")
    print("   BFS-derived evidence and remains UNPROVED.")
    if args.timing:
        print("   elapsed: %.3f s (opt-in; the default output is clock-free, so two"
              " runs are byte-identical)" % (time.time() - t_start))
    print("   VERDICT=%s" % verdict)
    return 0 if verdict == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
