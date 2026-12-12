#!/usr/bin/env python3
r"""fam_census_round31.py -- Round 31, lane F9.

WHAT THIS FILE IS
    A READ-ONLY census / certificate script for the family 17 (q = 7) and
    family 18 (q = 8) "t = 4 empty window" question.  It contains NO Lean, it
    edits nothing, and it never runs `lake` or `lean`.  Every number it prints is
    computed by this file, in this run, from bytes on disk whose md5 it also
    prints.

    TIER: EVIDENCE.  Nothing here is a Lean kernel result, and nothing here is
    a theorem.  A census can refute a `forall`; it cannot prove one.  See
    section (f) for the explicit NOT-CLAIMED list.

FIVE THINGS IT DOES
    (1) PARSE, DON'T REMEMBER.  The definitions `a86 / b86 / m86 / cap86 /
        k86 / o86 / X86 / c86 / phi86` are extracted from the `def` blocks of
        `scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean` by a
        hand-written Lean-expression parser (tokenizer + Pratt parser +
        source-to-source code generator + `compile`), never hard-coded.  Where
        a closed form is quoted in this file's prose it is ASSERTED to equal the
        parsed function on a whole range.

    (2) THE m86 ZERO SET, EVERYWHERE.  `m86 t` is evaluated for every integer
        t in 4..200 (and, to expose the boundary, for t in -20..200).  The full
        zero set is printed, not just `t = 4`, and the report says whether the
        sentence `m86 t = 0 <=> t = 4` is TRUE or FALSE as stated.

    (3) THE CLASS COUNT THAT `h2` KILLS AT EACH ZERO t.  The 72 atomic classes
        of `pred90` are parsed out of `CaseI90SeventeenthFamilyExtend.lean`
        (direction -> disjunction of 4-atom conjunctions), each clause is
        compiled into a Python predicate, and its EXACT solution count inside
        `0 <= L <= cap86 t` is computed for every t in 4..200 by scanning the
        clause's own band.  The per-t number of classes with an EMPTY solution
        set is reported, so "the empty window is {4}" is a statement about an
        enumerated set, not a hunch.

    (4) FAMILY 18 (q = 8) -- EXTRAPOLATION, LABELLED AS SUCH.  No
        `persist-d/CaseI95EighteenthFamilyPrefix.lean` exists on disk today, so
        `m95` is NOT read: it is extrapolated from the parsed `m84` (family 16)
        and `m86` (family 17) by the family-ladder difference, and the word
        EXTRAPOLATED appears on the line that prints it.  The one `m95` that
        DOES exist on disk (`persist-d/Structural95LowerHalfR7BandSeven.lean`,
        `m95 b = b - 21`) is a DIFFERENT quantity and is flagged as such.

    (5) A FOURTH INDEPENDENT PATH.  `succPQ` is re-implemented from scratch --
        direction as an integer index, unsigned turn by index arithmetic, level
        weight by an explicit case split -- and NOTHING from round 28/29/30 or
        from `Structural34Q1` is imported or reused.  The two family-17 `t = 5`
        witnesses are recomputed bit by bit and compared against the numbers
        archived in `CaseI93SecondFamilyWitness.lean` / `CaseI94ThirdFamily
        Witness.lean`.

TWO EXTRA CROSS-CHECKS
    (6) `rUsedUpTo` is re-parsed from `persist-c/r69_rank_defs.lean` and the
        `blank` rank at N = 13, 14, 15 is recomputed and compared with the
        `3, 3, 4` that `Round140RankUsedFiniteWindowGate.lean` claims.

USAGE
    python3 scripts/fam_census_round31.py --all
    python3 scripts/fam_census_round31.py --quick
    python3 scripts/fam_census_round31.py --selftest-only
    python3 scripts/fam_census_round31.py --readonly-check

Stdlib only.  No RNG, no clock, no network, no writes.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def P(rel):
    return os.path.join(ROOT, rel)


FAM17_PREFIX = "scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean"
FAM16_PREFIX = "scratch-codex/persist-d/CaseI84SixteenthFamilyPrefix.lean"
FAM15_EXTEND = "scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean"
FAM14_PREFIX = "scratch-codex/persist-d/CaseI80Fam14Prefix.lean"
FAM17_PRED = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
FAM17_CLASSES = "scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean"
FAM18_CANDIDATES = (
    "scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean",
    "scratch-codex/persist-d/CaseI95EighteenthFamilyClasses.lean",
    "scratch-codex/persist-d/CaseI96EighteenthFamilyExtend.lean",
)
STRUCT95 = "scratch-codex/persist-d/Structural95LowerHalfR7BandSeven.lean"
LADDER_REGISTRY = "scratch-codex/persist-d/FamilyLadderRegistry.lean"
SUCCPQ_DEF = "scratch-codex/persist-d/Structural34Q1.lean"
W93 = "scratch-codex/persist-d/CaseI93SecondFamilyWitness.lean"
W94 = "scratch-codex/persist-d/CaseI94ThirdFamilyWitness.lean"
RANK_DEFS = "scratch-codex/persist-c/r69_rank_defs.lean"
R140 = "scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean"
R141 = ("scratch-codex/persist-bprime/B141PortVoltageLowerBoundMaster.lean",
        "scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean")
BLANK_DEF = "LangtonsAnt.lean"

T_LO, T_HI = 4, 200
T_WIDE_LO = -20          # only to expose the t = 3 boundary of the zero set
FAM17_T = (5, 5)         # the two t = 5 witnesses sit at t = 5
W_N = (13, 14, 15)       # the three horizons round 140 publishes for `blank`

TESTS = []


# ---------------------------------------------------------------------------
# 0. read-only plumbing
# ---------------------------------------------------------------------------
def slurp(rel):
    p = rel if os.path.isabs(rel) else P(rel)
    with open(p, "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def md5(rel):
    p = rel if os.path.isabs(rel) else P(rel)
    h = hashlib.md5()
    with open(p, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def audit_readonly(path=__file__):
    """AST proof that this file opens for reading only and spawns nothing."""
    import ast
    src = slurp(os.path.abspath(path))
    tree = ast.parse(src)
    opens, net, write_mods, imports = [], [], set(), set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "open":
                mode = "r"
                if len(node.args) >= 2 and isinstance(node.args[1], ast.Constant):
                    mode = node.args[1].value
                for kw in node.keywords:
                    if kw.arg == "mode" and isinstance(kw.value, ast.Constant):
                        mode = kw.value.value
                opens.append((node.lineno, mode, "<module>"))
            if node.func.id in ("exec", "eval"):
                write_mods.add(node.func.id)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if node.func.attr in ("run", "Popen", "call", "check_output",
                                  "system", "urlopen", "socket", "connect"):
                net.append((node.lineno, node.func.attr))
            if node.func.attr in ("write", "writelines", "unlink", "mkdir"):
                write_mods.add(node.func.attr)
        if isinstance(node, ast.Import):
            for a in node.names:
                imports.add(a.name.split(".")[0])
        if isinstance(node, ast.ImportFrom) and node.module:
            imports.add(node.module.split(".")[0])
    bad_mods = imports & {"subprocess", "socket", "urllib", "requests", "shutil"}
    return {"opens": opens, "net": net, "write_modules": sorted(write_mods),
            "imports": sorted(imports), "bad_modules": sorted(bad_mods),
            "violations": [x for x in opens if x[1] not in ("r", "rb")]}


# ---------------------------------------------------------------------------
# 1. A hand-written Lean-expression parser
#    tokenizer -> Pratt parser -> Python source -> compile()
#    Nothing below is imported from any earlier round.
# ---------------------------------------------------------------------------
LEAN_OPS = ("≤", "≥", "≠", "∧", "∨", "¬", "+", "-", "*", "/", "%",
            "<", ">", "=", "(", ")", ",", ":")
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
NUM_RE = re.compile(r"[0-9]+")


class LeanParseError(Exception):
    pass


def tokenize(text):
    toks, i, n = [], 0, len(text)
    while i < n:
        ch = text[i]
        if ch in " \t\n\r":
            i += 1
            continue
        if ch == "(" or ch == ")" or ch in "+-*/%<>=":
            # keep Lean's unicode relations; ASCII forms are not used in the
            # parsed texts but are translated anyway
            toks.append(ch)
            i += 1
            continue
        if ch in "≤≥≠∧∨¬":
            toks.append(ch)
            i += 1
            continue
        if ch == ",":
            toks.append(",")
            i += 1
            continue
        m = NUM_RE.match(text, i)
        if m:
            toks.append(m.group(0))
            i = m.end()
            continue
        m = IDENT_RE.match(text, i)
        if m:
            toks.append(m.group(0))
            i = m.end()
            continue
        raise LeanParseError("unexpected character %r at %d in %r"
                             % (ch, i, text[:80]))
    return toks


BIN_PREC = {"∨": 2, "∧": 3, "=": 5, "≠": 5, "≤": 5, "≥": 5, "<": 5, ">": 5,
            "+": 6, "-": 6, "*": 7, "/": 7, "%": 7}
APP_PREC = 9


class Parser:
    def __init__(self, text):
        self.text = text
        self.toks = tokenize(text)
        self.i = 0

    def peek(self, k=0):
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else None

    def eat(self, tok=None):
        cur = self.peek()
        if tok is not None and cur != tok:
            raise LeanParseError("expected %r, got %r in %r"
                                 % (tok, cur, self.text[:90]))
        self.i += 1
        return cur

    def parse(self):
        node = self.expr(0)
        if self.peek() is not None:
            raise LeanParseError("trailing token %r in %r"
                                 % (self.peek(), self.text[:90]))
        return node

    def expr(self, min_prec):
        node = self.prim()
        while True:
            tok = self.peek()
            if tok in BIN_PREC and BIN_PREC[tok] >= min_prec:
                self.eat()
                prec = BIN_PREC[tok]
                rhs = self.expr(prec + 1)
                node = ("bin", tok, node, rhs)
            elif (tok is not None and tok not in ("then", "else")
                  and (IDENT_RE.fullmatch(tok) or NUM_RE.fullmatch(tok)
                       or tok == "(")):
                # function application binds tighter than every binary op
                if APP_PREC < min_prec:
                    break
                arg = self.prim()
                node = ("app", node, arg)
            else:
                break
        return node

    def prim(self):
        tok = self.peek()
        if tok == "-":
            self.eat()
            return ("neg", self.expr(8))
        if tok == "¬":
            self.eat()
            return ("not", self.expr(8))
        if tok == "(":
            self.eat()
            inner = self.expr(0)
            elems = [inner]
            while self.peek() == ",":
                self.eat(",")
                elems.append(self.expr(0))
            self.eat(")")
            return inner if len(elems) == 1 else ("tuple", elems)
        if tok == "if":
            self.eat()
            cond = self.expr(0)
            self.eat("then")
            then = self.expr(0)
            self.eat("else")
            other = self.expr(0)
            return ("if", cond, then, other)
        if tok is None:
            raise LeanParseError("unexpected end of %r" % (self.text[:90],))
        if NUM_RE.fullmatch(tok):
            self.eat()
            return ("int", int(tok))
        if IDENT_RE.fullmatch(tok) and tok not in ("then", "else"):
            self.eat()
            return ("var", tok)
        raise LeanParseError("unexpected token %r in %r"
                             % (tok, self.text[:90]))


def flatten_app(node):
    args = []
    while node[0] == "app":
        args.append(node[2])
        node = node[1]
    if node[0] != "var":
        raise LeanParseError("application head is not a name: %r" % (node,))
    return node[1], list(reversed(args))


EMOD_NAME = "_emod"
EDIV_NAME = "_ediv"


def to_py(node, params, gen):
    """Lean AST -> Python source string.  `gen` maps a Lean name to a Python
    callable name; `params` are the bound variables (kept verbatim)."""
    k = node[0]
    if k == "int":
        return "(%d)" % node[1]
    if k == "var":
        if node[1] not in params:
            raise LeanParseError("free variable %r (params %s)"
                                 % (node[1], sorted(params)))
        return node[1]
    if k == "neg":
        return "(-%s)" % to_py(node[1], params, gen)
    if k == "not":
        return "(not %s)" % to_py(node[1], params, gen)
    if k == "bin":
        op = node[1]
        lhs = to_py(node[2], params, gen)
        rhs = to_py(node[3], params, gen)
        if op == "/":
            return "(%s(%s, %s))" % (EDIV_NAME, lhs, rhs)
        if op == "%":
            return "(%s(%s, %s))" % (EMOD_NAME, lhs, rhs)
        pyop = {"∧": "and", "∨": "or", "≤": "<=", "≥": ">=", "≠": "!=",
                "=": "==", "<": "<", ">": ">", "+": "+", "-": "-",
                "*": "*"}[op]
        return "(%s %s %s)" % (lhs, pyop, rhs)
    if k == "if":
        cond = to_py(node[1], params, gen)
        then = to_py(node[2], params, gen)
        other = to_py(node[3], params, gen)
        return "(%s if %s else %s)" % (then, cond, other)
    if k == "tuple":
        return "(%s%s)" % (", ".join(to_py(e, params, gen) for e in node[1]),
                            "," if len(node[1]) == 1 else "")
    if k == "app":
        head, args = flatten_app(node)
        if head not in gen:
            raise LeanParseError("application of unknown name %r" % head)
        return "(%s(%s))" % (gen[head],
                             ", ".join(to_py(a, params, gen) for a in args))
    raise LeanParseError("bad node %r" % (node,))


def emod(a, b):
    """Lean's `Int` Euclidean `%` (always nonnegative for b != 0)."""
    if b == 0:
        raise ZeroDivisionError("Lean Int.emod by 0")
    r = a % abs(b)
    return r


def ediv(a, b):
    """Lean's `Int` Euclidean `/`."""
    if b == 0:
        raise ZeroDivisionError("Lean Int.ediv by 0")
    return (a - emod(a, b)) // b


NS = {EMOD_NAME: emod, EDIV_NAME: ediv, "_NS_KEYS": None}


def py_name(lean_name):
    return "L_" + lean_name


def compile_lean(text, params, gen):
    node = Parser(text).parse()
    src = to_py(node, set(params), gen)
    wrapper = "lambda %s: %s" % (", ".join(params) if params else "", src)
    return wrapper, compile(wrapper, "<lean>", "eval")


def build_defs(rel, names, ns=None, label=""):
    """Extract `def NAME <args> : Type := body` blocks from a .lean text and
    compile them into Python callables, sharing one global namespace."""
    ns = NS if ns is None else ns
    text = slurp(rel)
    lines = text.split("\n")
    out = {}
    for name in names:
        pat = re.compile(r"^\s*def\s+" + re.escape(name) + r"\b")
        hits = [i for i, ln in enumerate(lines) if pat.match(ln)]
        if len(hits) != 1:
            raise LeanParseError("%s: `def %s` found %d times (want 1)"
                                 % (rel, name, len(hits)))
        i0 = hits[0]
        head = lines[i0]
        m = re.match(r"^\s*def\s+" + re.escape(name) + r"\s*(.*)$", head)
        rest = m.group(1)
        # the signature ends at the first `:=` at parenthesis depth 0
        depth = 0
        split_at = None
        for j, ch in enumerate(rest):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            elif depth == 0 and rest.startswith(":=", j):
                split_at = j
                break
        if split_at is None:
            raise LeanParseError("%s: no top-level ':=' in the head of `def %s`"
                                 % (rel, name))
        sig, tail = rest[:split_at], rest[split_at:]
        params = []
        for grp in re.findall(r"\(([^()]*)\)", sig):
            left = grp.split(":")[0]
            params.extend(x.strip() for x in left.split() if x.strip())
        # the body: the tail after `:=` on the head line, plus every following
        # line that is indented (this file style) and non-empty
        body0 = tail[2:] if tail.startswith(":=") else tail
        body_lines = [body0]
        j = i0 + 1
        while j < len(lines):
            ln = lines[j]
            if ln.strip() == "":
                break
            if not ln[:1].isspace():
                break
            body_lines.append(ln)
            j += 1
        body = "\n".join(body_lines).strip()
        gen = {n: py_name(n) for n in list(names) + params}
        src, code = compile_lean(body, params, gen)
        func = eval(code, ns)  # noqa: S307  (compiled from bytes just read)
        ns[py_name(name)] = func
        out[name] = {"params": params, "body": body, "src": src,
                     "func": func, "line": i0 + 1, "rel": rel}
    return out


def mutant_callable(defs, name, old, new):
    """Recompile ONE definition with a single textual substitution.  Used only
    by the negative controls, so that "the check has teeth" is demonstrated
    rather than asserted.  The substitution target must be present, else this
    raises."""
    d = defs[name]
    if old not in d["body"]:
        raise LeanParseError("mutation target %r is absent from `def %s`"
                             % (old, name))
    body2 = d["body"].replace(old, new, 1)
    gen = {n: py_name(n) for n in list(defs) + d["params"]}
    wrapper, code = compile_lean(body2, d["params"], gen)
    ns = dict(NS)
    return eval(code, ns), body2, wrapper      # noqa: S307


def recompiled(defs, name, body2):
    """Compile an edited body in a copy of the shared namespace."""
    d = defs[name]
    gen = {n: py_name(n) for n in list(defs) + d["params"]}
    wrapper, code = compile_lean(body2, d["params"], gen)
    return eval(code, dict(NS)), wrapper       # noqa: S307


# ---------------------------------------------------------------------------
# 2. self-test harness
# ---------------------------------------------------------------------------
def check(name, ok, detail="", kind="POS"):
    TESTS.append({"name": name, "ok": bool(ok), "detail": str(detail),
                  "kind": kind})
    if not ok:
        print("   FAIL [%s] %s   %s" % (kind, name, detail))
    return bool(ok)


# ---------------------------------------------------------------------------
# 3. pred90: the 72 atomic classes, parsed
# ---------------------------------------------------------------------------
def parse_pred90(rel, defs, ns):
    """Split `def pred90 t L : Direction -> Prop` into (direction, index)
    clauses, compile each into a fast Python predicate, and return the table.

    Each clause is one disjunct of one direction branch.  The band index `k0`
    is read from the clause's own first atom `k86 t L = <k0>`."""
    text = slurp(rel)
    lines = text.split("\n")
    i0 = [i for i, ln in enumerate(lines) if ln.startswith("def pred90")]
    if len(i0) != 1:
        raise LeanParseError("%s: %d `def pred90` blocks (want 1)"
                             % (rel, len(i0)))
    i0 = i0[0]
    i1 = [i for i, ln in enumerate(lines[i0:], start=i0)
          if ln.startswith("/-! ## 3")]
    i1 = i1[0] if i1 else len(lines)
    branches, cur = {}, None
    for ln in lines[i0:i1]:
        s = ln.strip()
        m = re.match(r"^\| \.(\w+) =>\s*(.*)$", s)
        if m:
            cur = m.group(1)
            branches[cur] = [m.group(2)]
        elif cur is not None and s:
            branches[cur].append(s)
    gen = {n: py_name(n) for n in ("k86", "m86", "b86", "a86", "o86",
                                   "X86", "c86")}
    out = []
    for direction in ("north", "east", "south", "west"):
        if direction not in branches:
            raise LeanParseError("%s: pred90 has no `| .%s =>` branch"
                                 % (rel, direction))
        body = " ".join(branches[direction])
        for idx, part in enumerate(p.strip() for p in body.split(" ∨ ")):
            m = re.search(r"k86 t L = (\d+)", part)
            if not m:
                raise LeanParseError("clause %s/%d has no band atom: %r"
                                     % (direction, idx, part[:80]))
            k0 = int(m.group(1))
            src = to_py(Parser(part).parse(), {"t", "L"}, gen)
            # hoist the per-t constants out of the inner loop.  The
            # substitution is verified against the unsubstituted predicate
            # below, so it cannot silently change the meaning.
            fast = (src.replace("(L_k86(t, L))", "(%d)" % k0)
                       .replace("(L_m86(t))", "(_m)"))
            if "L_" in fast:
                raise LeanParseError("unhoisted call in %r" % fast)
            out.append({
                "dir": direction, "idx": idx, "k0": k0, "text": part,
                "k86": defs["k86"]["func"], "fast": fast,
                "f": eval(compile("lambda t, L: " + src, "<clause>", "eval"),
                          ns),
                "ff": eval(compile("lambda t, L, _m: " + fast,
                                   "<clause_fast>", "eval"), ns),
                "line": i0 + 1,
            })
    return out, i0 + 1, i1


def clause_solutions(cl, t, cap, b, m):
    """Exact number of L with 0 <= L <= cap at which the clause holds.  The
    clause's own band k0 confines L to [k0*b, k0*b + b - 1]."""
    lo = cl["k0"] * b
    hi = min(lo + b - 1, cap)
    if lo > hi:
        return 0, lo, hi
    ff = cl["ff"]
    n = 0
    for L in range(lo, hi + 1):
        if ff(t, L, m):
            n += 1
    return n, lo, hi


# ---------------------------------------------------------------------------
# 4. the m86 / m95 zero sets
# ---------------------------------------------------------------------------
def zero_set(func, lo=T_LO, hi=T_HI):
    return [t for t in range(lo, hi + 1) if func(t) == 0]


def m86_closed_form(t):
    """The closed form round 30 published, written here as a *prediction* that
    the parsed definition is asserted to satisfy (never used as an input)."""
    return (t - 4) if t % 2 == 0 else (t - 3)


def census_table(clauses, defs, lo, hi):
    """For every t in lo..hi: m86 t, cap86 t, and, per clause, the exact number
    of solutions.  Returns {t: {...}}."""
    m86, cap86, b86 = (defs["m86"]["func"], defs["cap86"]["func"],
                       defs["b86"]["func"])
    table = {}
    for t in range(lo, hi + 1):
        m, b, cap = m86(t), b86(t), cap86(t)
        counts, empties = {}, []
        for cl in clauses:
            key = (cl["dir"], cl["idx"])
            n, _lo, _hi = clause_solutions(cl, t, cap, b, m)
            counts[key] = n
            if n == 0:
                empties.append(key)
        table[t] = {"m": m, "b": b, "cap": cap, "counts": counts,
                    "empties": empties, "n_empty": len(empties)}
    return table


def class_label(cl):
    """A stable, human-readable name for a clause: D/b<k0>/<first-two-atoms>."""
    return "%s/b%d/#%02d" % ({"north": "N", "east": "E", "south": "S",
                              "west": "W"}[cl["dir"]], cl["k0"], cl["idx"])


# ---------------------------------------------------------------------------
# 5. family 18 (q = 8): the ladder rule, applied as an EXTRAPOLATION
# ---------------------------------------------------------------------------
CAP_LADDER = (("CaseI80Fam14Prefix.lean", FAM14_PREFIX, "cap80", 4, "m80"),
              ("CaseI82Fam14ClosureCaseSplit.lean", FAM15_EXTEND, "cap82", 5,
               "m82"),
              ("CaseI84SixteenthFamilyPrefix.lean", FAM16_PREFIX, "cap84", 6,
               "m84"),
              ("CaseI86SeventeenthFamilyPrefix.lean", FAM17_PREFIX, "cap86", 7,
               "m86"))


def cap_coefficient(body):
    """Read `C * t - 3 + mNN t` out of a parsed `cap` body; return C."""
    m = re.match(r"^\s*(\d+)\s*\*\s*t\s*-\s*3\s*\+\s*m\d+\s*t\s*$",
                 " ".join(body.split()))
    if not m:
        raise LeanParseError("cap body is not `C * t - 3 + m t`: %r" % body)
    return int(m.group(1))


# ---------------------------------------------------------------------------
# 6. the FOURTH path: succPQ re-implemented from scratch
#    Direction is an integer index; the turn is index arithmetic; the level
#    weight is an explicit case split.  Nothing from Structural34Q1, round 28,
#    round 29 or round 30 is reused.
# ---------------------------------------------------------------------------
DIR_NAMES = ("north", "east", "south", "west")   # clockwise, i.e. `.right`


def fresh_turn(black, i):
    """white (black=False) turns RIGHT (index + 1), black turns LEFT (- 1)."""
    return (i - 1) % 4 if black else (i + 1) % 4


def fresh_lam(p, q, i):
    if i == 1:            # east
        return p
    if i == 0:            # north
        return q
    if i == 3:            # west
        return -p
    if i == 2:            # south
        return -q
    raise ValueError(i)


def fresh_move(x, y, i):
    if i == 0:
        return x, y + 1
    if i == 1:
        return x + 1, y
    if i == 2:
        return x, y - 1
    return x - 1, y


def fresh_succPQ(p, q, L, i, black):
    """succPQ p q (L, d) c, expanded step by step (no fold, no table)."""
    j = fresh_turn(black, i)
    return L + fresh_lam(p, q, j), j


def parse_match_arms(rel, block_re, arm_re, want=4):
    """Read `| .<dir> => <expr>` arms out of a match-style definition."""
    text = slurp(rel)
    lines = text.split("\n")
    heads = [i for i, ln in enumerate(lines) if re.search(block_re, ln)]
    if len(heads) != 1:
        raise LeanParseError("%s: %d blocks matching %r (want 1)"
                             % (rel, len(heads), block_re))
    arms = {}
    for ln in lines[heads[0]:heads[0] + 12]:
        m = re.search(arm_re, ln)
        if m:
            arms[m.group(1)] = m.group(2).strip()
        if len(arms) == want:
            break
    return arms, heads[0] + 1


def dir_arrows(rel):
    """`Direction.right` / `Direction.left`, read out of their match arms."""
    right, l1 = parse_match_arms(
        rel, r"def Direction\.right", r"\| \.(\w+) => \.(\w+)")
    left, l2 = parse_match_arms(
        rel, r"def Direction\.left", r"\| \.(\w+) => \.(\w+)")
    return right, left, l1, l2


def lam_arms(rel):
    """`lamPQ`, read out of its match arms (the level weight per direction).
    The four arms sit on ONE line in Structural34Q1, so they are collected with
    `finditer` over the joined block rather than one per line."""
    text = slurp(rel)
    lines = text.split("\n")
    heads = [i for i, ln in enumerate(lines)
             if re.search(r"def lamPQ \(p q : Int\)", ln)]
    if len(heads) != 1:
        raise LeanParseError("%s: %d `def lamPQ` blocks (want 1)"
                             % (rel, len(heads)))
    arms = {}
    for ln in lines[heads[0]:heads[0] + 8]:
        for m in re.finditer(r"\| \.(\w+) => (-?[pq])\b", ln):
            arms[m.group(1)] = m.group(2)
        if len(arms) == 4:
            break
    return arms, heads[0] + 1


# ---------------------------------------------------------------------------
# 7. `rUsedUpTo` on `blank`, recomputed with a fresh ant
# ---------------------------------------------------------------------------
def run_ant(black0, n_max):
    """Classical ant: white turns right, black turns left, flip, then move.
    Returns the list of states (pos, dir) for t = 0..n_max."""
    black = set(black0)
    x, y, i = 0, 0, 0            # blank: (0,0) heading north
    states = [((x, y), i)]
    for _ in range(n_max):
        c = (x, y) in black
        j = fresh_turn(c, i)
        if c:
            black.discard((x, y))
        else:
            black.add((x, y))
        x, y = fresh_move(x, y, j)
        i = j
        states.append(((x, y), i))
    return states


def rank_used(states, N):
    """EupTo + 1 - VupTo, with the dedup done by scanning exactly as the Lean
    definitions `vertsUpTo` / `edgesUpTo` do (first occurrence only)."""
    verts, edges = [], []
    for t in range(N + 1):
        p = states[t][0]
        if p not in verts:
            verts.append(p)
    for t in range(N):
        a = states[t][0]
        b = states[t + 1][0]
        e = (a, b)
        if not any(e == f or e == (f[1], f[0]) for f in edges):
            edges.append(e)
    return len(edges) + 1 - len(verts), len(verts), len(edges)


# ---------------------------------------------------------------------------
# 7b. the family ladder registry, and the family-18 Bool clause table
# ---------------------------------------------------------------------------
def family_ladder_registry(n):
    """Read the canonical ladder rule `(a, b) = ((n-8)t-1, (n-9)t-1)` out of
    FamilyLadderRegistry.lean and return the two coefficient offsets."""
    text = slurp(LADDER_REGISTRY)
    m = re.search(r"def famLadder \(n : Nat\) \(a b : Int\) : Prop :=\s*\n"
                  r"\s*\u2203 t : Int, 4 \u2264 t \u2227 a = \(\(n : Int\) - (\d+)\)"
                  r" \* t - 1 \u2227 b = \(\(n : Int\) - (\d+)\) \* t - 1", text)
    if not m:
        raise LeanParseError("%s: the `famLadder` body was not matched"
                             % LADDER_REGISTRY)
    return {"ca": int(m.group(1)), "cb": int(m.group(2)),
            "line": 1 + text[:m.start()].count("\n")}


BOOL_CLAUSE_RE = re.compile(
    r"^\s*def (clause[A-Za-z0-9_]+) \(t L : Int\) : Bool :=\s*(.*)$")


def parse_bool_clauses(rel, defs):
    """Parse `def clauseX (t L : Int) : Bool := decide (..) && decide (..) ...`
    definitions into fast predicates."""
    lines = slurp(rel).split("\n")
    gen = {n: py_name(n) for n in defs}
    out = []
    for i, ln in enumerate(lines):
        m = BOOL_CLAUSE_RE.match(ln)
        if not m:
            continue
        name, body = m.group(1), m.group(2).strip()
        # the body may continue on the following indented line(s)
        j = i + 1
        while j < len(lines) and lines[j][:1].isspace() and lines[j].strip():
            body += " " + lines[j].strip()
            j += 1
        conj = []
        for part in body.split("&&"):
            part = part.strip()
            mm = re.match(r"^decide \((.*)\)$", part)
            if not mm:
                raise LeanParseError("%s:%d conjunct is not `decide (...)` : %r"
                                     % (rel, i + 1, part))
            conj.append(mm.group(1))
        if len(conj) != 3:
            raise LeanParseError("%s:%d has %d conjuncts (want 3)"
                                 % (rel, i + 1, len(conj)))
        mk = re.search(r"k95 t L = (\d+)", conj[0])
        if not mk:
            raise LeanParseError("%s:%d has no band atom" % (rel, i + 1))
        k0 = int(mk.group(1))
        src = " and ".join("(%s)" % to_py(Parser(c).parse(), {"t", "L"}, gen)
                           for c in conj)
        fast = (src.replace("(L_k95(t, L))", "(%d)" % k0)
                   .replace("(L_m95(t))", "(_m)"))
        if "L_" in fast:
            raise LeanParseError("%s:%d leaves a call in %r" % (rel, i + 1, fast))
        out.append({"name": name, "line": i + 1, "k0": k0, "text": body,
                    "f": eval(compile("lambda t, L: " + src, "<f18>", "eval"),
                              NS),
                    "ff": eval(compile("lambda t, L, _m: " + fast, "<f18f>",
                                       "eval"), NS)})
    if not out:
        raise LeanParseError("%s: no `clause*` Bool definitions found" % rel)
    return out


# ---------------------------------------------------------------------------
# 8. driver
# ---------------------------------------------------------------------------
WITNESS_PATS = (
    ("hdr", r"WITNESS CHECK \(t = (\d+), L = (\d+), c = (true|false)\)"),
    ("a", r"a86 \d+ = (\d+)"),
    ("b", r"b86 \d+ = (\d+)"),
    ("m", r"m86 \d+ = (\d+)"),
    ("cap", r"cap86 \d+ = (\d+)"),
    ("k", r"k86 \d+ \d+ = (\d+)"),
    ("o", r"= (\d+) - ([\d\*]+) = (-?\d+)"),
    ("succ", r"succPQ (\d+) (\d+) \((\d+), \.(\w+)\) (true|false)"
             r" = \([^)]*\) = \((\d+), \.(\w+)\)"),
)


def archived_witness(rel, key):
    """Pull the WITNESS CHECK block out of `rel` and return its numbers plus a
    {field: line} map.  Nothing is hard-coded: if a number is not in the file
    this raises."""
    text = slurp(rel)
    lines = text.split("\n")
    i0 = [i for i, ln in enumerate(lines) if "WITNESS CHECK" in ln]
    if len(i0) != 1:
        raise LeanParseError("%s: %d WITNESS CHECK blocks (want 1)"
                             % (rel, len(i0)))
    i0 = i0[0]
    i1 = i0 + 1
    while i1 < len(lines) and not lines[i1].strip().startswith("-/"):
        i1 += 1
    block = "\n".join(lines[i0:i1])
    out, where = {}, {}
    for (name, pat) in WITNESS_PATS:
        m = re.search(pat, block)
        if not m:
            raise LeanParseError("%s: the WITNESS CHECK block has no %r field"
                                 % (rel, name))
        where[name] = i0 + 1 + block[:m.start()].count("\n")
        g = m.groups()
        if name == "hdr":
            out["t"], out["L"], out["c"] = int(g[0]), int(g[1]), g[2]
            for k in ("t", "L", "c"):
                where[k] = where[name]
        elif name == "o":
            num = 1
            for factor in g[1].split("*"):
                num *= int(factor)
            if int(g[0]) - num != int(g[2]):
                raise LeanParseError("%s: the archived offset line %r does not"
                                     " subtract" % (rel, m.group(0)))
            out["o"] = int(g[2])
        elif name == "succ":
            out["succ_p"], out["succ_dir"] = int(g[5]), g[6]
            out["p"] = int(g[0])
            out["q"] = int(g[1])
            out["dir"] = g[3]
            out["succ_c"] = g[4]
            for k in ("p", "q", "dir", "succ_p", "succ_dir", "succ_c"):
                where[k] = where[name]
        else:
            out[name] = int(g[0])
    if key not in block:
        raise LeanParseError("%s: %r is not in the WITNESS CHECK block; the"
                             " file and the brief disagree" % (rel, key))
    return out, where


# ---------------------------------------------------------------------------
# 10. rUsedUpTo on `blank` at N = 13, 14, 15
# ---------------------------------------------------------------------------
def parse_rank_defs():
    """Read `rUsedUpTo`, `EupTo`, `VupTo` out of r69_rank_defs.lean."""
    text = slurp(RANK_DEFS)
    lines = text.split("\n")
    got = {}
    for name, pat in (("rUsedUpTo", r"def rUsedUpTo \(s : State\) \(N : Nat\) :"
                                   r" Nat := EupTo s N \+ 1 - VupTo s N"),
                      ("VupTo", r"def VupTo \(s : State\) \(N : Nat\) : Nat :="
                                r" \(vertsUpTo s N\)\.length"),
                      ("EupTo", r"def EupTo \(s : State\) \(N : Nat\) : Nat :="
                                r" \(edgesUpTo s N\)\.length")):
        hits = [i for i, ln in enumerate(lines) if re.search(pat, ln)]
        if len(hits) != 1:
            raise LeanParseError("%s: `%s` definition not located (%d hits)"
                                 % (RANK_DEFS, name, len(hits)))
        got[name] = {"line": hits[0] + 1,
                     "text": lines[hits[0]].strip()}
    return got


def round140_claims():
    """Read the `blank` rank claims and W/B out of the Round-140 module."""
    text = slurp(R140)
    lines = text.split("\n")
    out = {}
    m = re.search(r"abbrev W : Nat := (\d+)", text)
    if not m:
        raise LeanParseError("%s: no `abbrev W`" % R140)
    out["W"] = int(m.group(1))
    out["W_line"] = 1 + text[:m.start()].count("\n")
    m = re.search(r"abbrev B : Nat := (\d+)", text)
    out["B"] = int(m.group(1)) if m else None
    pat = (r"blank\s*:\s*rank (\d) on N ∈ \[(\d+), ?(\d+)\],\s*"
           r"rank (\d) at N = (\d+)")
    for i, ln in enumerate(lines):
        mm = re.search(pat, ln)
        if mm:
            out["blank"] = {"r_lo": int(mm.group(1)), "n_lo": int(mm.group(2)),
                            "n_hi": int(mm.group(3)),
                            "r_hi": int(mm.group(4)), "n_after": int(mm.group(5)),
                            "line": i + 1}
            break
    else:
        raise LeanParseError("%s: the `blank : rank ...` claim was not located"
                             % R140)
    m = re.search(r"rUsedUpTo blank \(W \+ 1\) = (\d+)", text)
    out["sharp"] = int(m.group(1)) if m else None
    out["sharp_line"] = (1 + text[:m.start()].count("\n")) if m else None
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--all", action="store_true",
                    help="the full report (the per-class and per-t tables)")
    ap.add_argument("--quick", action="store_true", help="summary only")
    ap.add_argument("--selftest-only", action="store_true",
                    help="run the assertions and exit")
    ap.add_argument("--readonly-check", action="store_true",
                    help="print the AST read-only proof and exit")
    args = ap.parse_args(argv)
    verbose = not args.quick
    script_md5 = md5(os.path.abspath(__file__))

    if args.readonly_check:
        a = audit_readonly()
        print("== AST read-only proof for %s ==" % os.path.basename(__file__))
        print("   open() sites: %d" % len(a["opens"]))
        for line, mode, _fn in a["opens"]:
            print("     line %-5d mode=%r" % (line, mode))
        print("   non-read modes            : %d"
              % len([x for x in a["opens"] if x[1] not in ("r", "rb")]))
        print("   spawn/net calls           : %d" % len(a["net"]))
        print("   exec/eval/write used      : %s"
              % (a["write_modules"] or "none"))
        print("   imports                   : %s" % ", ".join(a["imports"]))
        print("   forbidden modules imported: %s" % (a["bad_modules"] or "none"))
        return 0 if not a["violations"] and not a["net"] \
            and not a["bad_modules"] else 1

    print("=" * 100)
    print("TIER: EVIDENCE  (external exact-integer computation, NOT a kernel result)")
    print("Round 31 / lane F9 -- family 17 (q = 7) `t = 4` empty-window census,")
    print("family 18 (q = 8) extrapolation, and two independent recomputation paths")
    print("=" * 100)

    # -- (0) parse everything from bytes ------------------------------------
    fam17 = build_defs(FAM17_PREFIX, ["a86", "b86", "m86", "cap86", "k86",
                                      "o86", "X86", "c86", "phi86"])
    fam16 = build_defs(FAM16_PREFIX, ["a84", "b84", "m84", "cap84"])
    ladder = []
    for (label, rel, capname, q, mname) in CAP_LADDER:
        d = build_defs(rel, [mname, capname])      # shared NS, m first
        ladder.append({"file": label, "rel": rel, "q": q, "cap": capname,
                       "m": mname, "def": d[capname],
                       "coef": cap_coefficient(d[capname]["body"])})
    clauses, pred_l1, pred_l2 = parse_pred90(FAM17_PRED, fam17, NS)
    struct95 = build_defs(STRUCT95, ["d95", "m95", "cap95"],
                          ns={EMOD_NAME: emod, EDIV_NAME: ediv})

    m86, cap86, b86, a86, k86, o86 = (fam17["m86"]["func"],
                                      fam17["cap86"]["func"],
                                      fam17["b86"]["func"],
                                      fam17["a86"]["func"],
                                      fam17["k86"]["func"],
                                      fam17["o86"]["func"])
    m84 = fam16["m84"]["func"]

    # -- (1) the parsed definitions, and assertions on them -----------------
    print()
    print("== (1) the family-17 definitions, PARSED from the .lean text ==")
    print("   source: %s   md5 %s" % (FAM17_PREFIX, md5(FAM17_PREFIX)[:12]))
    print("   %-8s %-5s %-6s %s" % ("def", "line", "arity", "body as read"))
    print("   " + "-" * 92)
    for name in ("a86", "b86", "m86", "cap86", "k86", "o86", "X86", "c86",
                 "phi86"):
        d = fam17[name]
        body = " ".join(d["body"].split())
        print("   %-8s %-5d %-6d %s" % (name, d["line"], len(d["params"]),
                                        body[:70] + ("..." if len(body) > 70
                                                     else "")))
    print()
    print("   PARSE ASSERTIONS (a failure raises here, before any table):")
    got = sorted(fam17)
    check("PARSE all 9 family-17 definitions located exactly once",
          got == sorted(["a86", "b86", "m86", "cap86", "k86", "o86", "X86",
                         "c86", "phi86"]), str(got))
    m86_body = " ".join(fam17["m86"]["body"].split())
    check("PARSE the m86 body reads `2 * ((t - 1) / 2) - 2` (the text on disk,"
          " not a remembered number)",
          m86_body == "2 * ((t - 1) / 2) - 2", m86_body)
    check("PARSE the cap86 body reads `25 * t - 3 + m86 t`",
          " ".join(fam17["cap86"]["body"].split()) == "25 * t - 3 + m86 t",
          " ".join(fam17["cap86"]["body"].split()))
    check("PARSE arities are 1/1/1/1/2/2/3/3/2",
          [len(fam17[n]["params"]) for n in
           ("a86", "b86", "m86", "cap86", "k86", "o86", "X86", "c86",
            "phi86")] == [1, 1, 1, 1, 2, 2, 3, 3, 2])
    bad_ident = 0
    for t in range(T_LO, T_HI + 1):
        if cap86(t) != 3 * b86(t) + t + m86(t):
            bad_ident += 1
    check("PARSE derived identity `cap86 t = 3*b86 t + t + m86 t` on t = 4..200"
          " (this is what makes the band-3 offset window `[t, t+m]`)",
          bad_ident == 0, "%d exceptions" % bad_ident)
    kb = 0
    for t in range(T_LO, T_HI + 1):
        for L in range(0, cap86(t) + 1):
            if k86(t, L) != L // b86(t):
                kb += 1
    check("PARSE `k86 t L = L / b86 t` (Lean `Int` div, L >= 0) for every"
          " t in 4..200 and every L in 0..cap86 t", kb == 0,
          "%d exceptions" % kb)
    check("PARSE `o86 t L = L - k86 t L * b86 t` at the two witnesses",
          (o86(5, 79), o86(5, 123)) == (79 - 2 * b86(5), 123 - 3 * b86(5)),
          str((o86(5, 79), o86(5, 123))))
    closed_bad = [t for t in range(T_LO, T_HI + 1)
                  if m86(t) != m86_closed_form(t)]
    check("PARSE the parsed m86 agrees with the published closed form"
          " (t-4 even / t-3 odd) on every t in 4..200", not closed_bad,
          str(closed_bad[:6]))
    n_clauses_claim = re.search(r"\((\d+) atomic classes\)",
                                slurp(FAM17_PRED))
    check("PARSE `pred90` yields exactly the %s atomic classes its own header"
          " claims" % (n_clauses_claim.group(1) if n_clauses_claim else "?"),
          n_clauses_claim is not None
          and len(clauses) == int(n_clauses_claim.group(1)),
          "%d clauses" % len(clauses))
    # teeth: the hoisted fast predicate must equal the unsubstituted one
    hoist_bad = 0
    probe_ts = [4, 5, 6, 7, 13, 20, 40, 100, 200]
    for t in probe_ts:
        b, cap, m = b86(t), cap86(t), m86(t)
        for cl in clauses:
            lo = cl["k0"] * b
            hi = min(lo + b - 1, cap)
            for L in range(lo, hi + 1):
                if bool(cl["f"](t, L)) != bool(cl["ff"](t, L, m)):
                    hoist_bad += 1
    check("PARSE the hoisted clause predicates equal the verbatim ones on"
          " %d probe horizons (%d points)" % (len(probe_ts), len(clauses)),
          hoist_bad == 0, "%d disagreements" % hoist_bad)

    # -- (2) the m86 zero set ----------------------------------------------
    zeros = zero_set(m86)
    zeros_wide = zero_set(m86, T_WIDE_LO, T_HI)
    print()
    print("== (2) the m86 ZERO SET: every integer t in %d..%d, no sampling =="
          % (T_LO, T_HI))
    if verbose:
        print("   value of m86 t, eight horizons per line:")
        row = []
        for t in range(T_LO, T_HI + 1):
            row.append("%3d:%-4d" % (t, m86(t)))
            if len(row) == 8:
                print("     " + " ".join(row))
                row = []
        if row:
            print("     " + " ".join(row))
    print()
    print("   ZERO SET on the family domain t >= 4        : %s" % zeros)
    print("   ZERO SET on t = %d..%d (boundary probe only): %s"
          % (T_WIDE_LO, T_HI, zeros_wide))
    print("   `m86 t = 0  <=>  t = 4` as a sentence about t in 4..200 : %s"
          % ("TRUE" if zeros == [4] else "FALSE"))
    print("   `m86 t = 0  <=>  t = 4` as a sentence about EVERY integer  : %s"
          % ("TRUE" if zeros_wide == [4] else "FALSE"))
    if zeros_wide != [4]:
        print("   ... and the extra zero(s) are %s: m86 3 = %d, because Lean's"
              % ([t for t in zeros_wide if t != 4], m86(3)))
        print("       Euclidean `(t-1)/2` gives (3-1)/2 = 1, so"
              " 2*1 - 2 = 0.  Every family-17 lemma on disk carries the")
        print("       hypothesis `4 <= t`, so on the domain that is actually"
              " used the zero set is exactly {4}.")
    check("ZERO m86 t >= 2 for every t in 5..200 (so t = 4 is the only zero on"
          " the family domain)", all(m86(t) >= 2 for t in range(5, T_HI + 1)))
    check("ZERO the zero set of the parsed m86 on 4..200 is exactly [4]",
          zeros == [4], str(zeros))
    check("ZERO (NEGATIVE CONTROL) the sentence `m86 t = 0 <=> t = 4` is FALSE"
          " over all integers: t = 3 is a second zero",
          zeros_wide == [3, 4], str(zeros_wide), kind="NEG")

    # -- (3) the per-t class census ----------------------------------------
    table = census_table(clauses, fam17, T_LO, T_HI)
    labels = {(cl["dir"], cl["idx"]): class_label(cl) for cl in clauses}
    empties_by_t = {t: sorted(labels[k] for k in table[t]["empties"])
                    for t in table}
    n_empty_by_t = {t: table[t]["n_empty"] for t in table}
    bad_bracket = [t for t in table
                   if (n_empty_by_t[t] > 0) != (m86(t) == 0)]
    print()
    print("== (3) the 72 `pred90` classes: exact solution counts inside"
          " 0 <= L <= cap86 t ==")
    print("   window scanned: t = %d..%d" % (T_LO, T_HI))
    if verbose:
        print()
        print("   %-12s %4s %5s %5s %5s  %s"
              % ("class", "t=4", "t=5", "t=6", "band", "empty at t in 4..200"))
        print("   " + "-" * 92)
        for cl in clauses:
            key = (cl["dir"], cl["idx"])
            emp = [t for t in table if key in table[t]["empties"]]
            print("   %-12s %5d %5d %5d %5d  %s"
                  % (labels[key], table[4]["counts"][key],
                     table[5]["counts"][key], table[6]["counts"][key],
                     cl["k0"], emp if emp else "-"))
    print()
    print("   classes EMPTY at t = 4 : %d  %s"
          % (len(table[4]["empties"]), empties_by_t[4]))
    print("   classes EMPTY at t = 5 : %d" % n_empty_by_t[5])
    print("   #{classes empty at t} for every t in 4..200 (only non-zero): %s"
          % {t: n_empty_by_t[t] for t in table if n_empty_by_t[t]})
    print("   ALL (class, t) pairs with an empty solution set: %s"
          % ([(labels[k], t) for t in table for k in table[t]["empties"]] or
             "none"))
    n_m86_atoms = sum(1 for cl in clauses if "m86 t" in cl["text"])
    print("   classes whose hypothesis set mentions the m86 window at all"
          " (parsed): %d/72" % n_m86_atoms)
    print("   classes whose window is literally `o <= m86 t - 1` : %d/72"
          % sum(1 for cl in clauses if "m86 t - 1" in cl["text"]))
    print("   so at a zero horizon 71 classes *see* a degenerate window but"
          " only 2 are actually UNSATISFIABLE:")
    print("     %s" % empties_by_t[4])
    print("   `{t : some class is empty at t}`   = %s"
          % sorted(t for t in table if n_empty_by_t[t]))
    print("   `{t : m86 t = 0}` on the same range = %s" % zeros)
    check("CENSUS a class has an empty solution set at t  <=>  m86 t = 0,"
          " for every t in 4..200", not bad_bracket,
          str([t for t in bad_bracket][:8]))
    check("CENSUS exactly 2 of the 72 classes are empty at t = 4",
          n_empty_by_t[4] == 2, str(n_empty_by_t[4]))
    check("CENSUS no class is empty at any t in 5..200",
          all(n_empty_by_t[t] == 0 for t in range(5, T_HI + 1)),
          str([t for t in range(5, T_HI + 1) if n_empty_by_t[t]]))
    check("CENSUS the two empty classes are the band-3 north class #18 and the"
          " band-2 west class #16",
          empties_by_t[4] == ["N/b3/#18", "W/b2/#16"], str(empties_by_t[4]))
    f_bad = [t for t in range(T_LO, T_HI + 1)
             if (table[t]["counts"][("north", 18)], table[t]["counts"][("west", 16)])
             != ((m86(t) + 1) // 2, m86(t) // 2)]
    print("   cross-check of round 30's two closed-form counts, recomputed from"
          " the parsed clauses:")
    print("     N/b3/#18 count == (m86 t + 1) // 2  and  W/b2/#16 count =="
          " m86 t // 2  on t = 4..200 : %d exceptions"
          % len(f_bad))
    check("CENSUS the exact per-class counts reproduce round 30's closed forms"
          " (m86 t + 1)//2 and m86 t//2 at every t in 4..200", not f_bad,
          str(f_bad[:5]))
    check("CENSUS at t = 5 both of those classes are inhabited"
          " (%d and %d solutions)"
          % (table[5]["counts"][("north", 18)],
             table[5]["counts"][("west", 16)]),
          table[5]["counts"][("north", 18)] > 0
          and table[5]["counts"][("west", 16)] > 0)

    # -- (4) family 18 (q = 8) --------------------------------------------
    fam18_present = [r for r in FAM18_CANDIDATES if os.path.exists(P(r))]
    print()
    print("== (4) family 18 (q = 8), (a,b) = (10t-1, 9t-1) ==")
    print("   files looked for this round:")
    for rel in FAM18_CANDIDATES:
        print("     %-58s %s" % (rel, "PRESENT" if os.path.exists(P(rel))
                                 else "ABSENT"))
    # the (a,b) coefficients as the REGISTRY states them, for n = 18
    registry = family_ladder_registry(18)
    print("   the ladder rule, PARSED from %s:%d :" % (LADDER_REGISTRY,
                                                       registry["line"]))
    print("     a = (n - %d) * t - 1,  b = (n - %d) * t - 1   =>  n = 18"
          " gives (a, b) = (%d t - 1, %d t - 1)"
          % (registry["ca"], registry["cb"], 18 - registry["ca"],
             18 - registry["cb"]))
    check("FAM18 the registry rule gives (a, b) = (10t-1, 9t-1) for the 18th"
          " family",
          (18 - registry["ca"], 18 - registry["cb"]) == (10, 9),
          str((18 - registry["ca"], 18 - registry["cb"])))

    print()
    print("   the cap ladder, read off the four parsed `capNN` bodies:")
    print("     %-4s %-36s %-14s %-6s" % ("q", "file", "cap body", "coef"))
    for e in ladder:
        print("     %-4d %-36s %-14s %-6d"
              % (e["q"], e["file"], " ".join(e["def"]["body"].split())[:14],
                 e["coef"]))
    coefs = [e["coef"] for e in ladder]
    diffs = [coefs[i + 1] - coefs[i] for i in range(len(coefs) - 1)]
    cap95_coef = coefs[-1] + diffs[-1]
    print("   cap coefficient = 3q + 4 : %s   successive differences %s"
          % (coefs, diffs))
    print("   EXTRAPOLATED q = 8 coefficient (last difference carried): %d"
          "  ==>  cap95 t = %d * t - 3 + m95 t" % (cap95_coef, cap95_coef))
    m_diffs = [m86(t) - m84(t) for t in range(T_LO, T_HI + 1)]
    print("   m86 t - m84 t on t = 4..200 : min %d, max %d  (the depth formula"
          " is q-INDEPENDENT on the four families read)"
          % (min(m_diffs), max(m_diffs)))
    check("FAM18 the four parsed cap coefficients are 16, 19, 22, 25 (= 3q+4)",
          coefs == [16, 19, 22, 25], str(coefs))
    check("FAM18 every successive cap-coefficient difference is 3",
          diffs == [3, 3, 3], str(diffs))
    check("FAM18 m86 t - m84 t = 0 at every t in 4..200, so the ladder's"
          " difference for m95 is 0", set(m_diffs) == {0},
          str(sorted(set(m_diffs))))

    def a95_ext(t):
        return a86(t) + (a86(t) - fam16["a84"]["func"](t))

    def b95_ext(t):
        return b86(t) + (b86(t) - fam16["b84"]["func"](t))

    def m95_ext(t):
        return m86(t) + (m86(t) - m84(t))

    rows_ext = [(a95_ext(t), b95_ext(t), m95_ext(t))
                for t in (4, 5, 6)]
    print("   EXTRAPOLATED family-18 parameters (difference-carry of the parsed"
          " fam16/fam17 numbers, NOT read):")
    print("     (a95, b95, m95) at t = 4,5,6 : %s" % (rows_ext,))
    check("FAM18 (EXTRAPOLATED) a95 t = 10t - 1 and b95 t = 9t - 1 on"
          " t = 4..200",
          all(a95_ext(t) == 10 * t - 1 and b95_ext(t) == 9 * t - 1
              for t in range(T_LO, T_HI + 1)))

    fam18 = None
    if fam18_present:
        rel18 = fam18_present[0]
        fam18 = build_defs(rel18, ["a95", "b95", "m95", "cap95", "k95", "o95"])
        print()
        print("   THE FILE LANDED, so it is the AUTHORITY (read, not"
          " extrapolated): %s" % rel18)
        print("     md5 %s   lines %d"
              % (md5(rel18), slurp(rel18).count("\n") + 1))
        for name in ("a95", "b95", "m95", "cap95", "k95", "o95"):
            print("     %-6s line %-4d  %s"
                  % (name, fam18[name]["line"],
                     " ".join(fam18[name]["body"].split())[:64]))
        a95 = fam18["a95"]["func"]
        b95 = fam18["b95"]["func"]
        m95 = fam18["m95"]["func"]
        cap95 = fam18["cap95"]["func"]
        same = [t for t in range(T_LO, T_HI + 1)
                if (a95(t), b95(t), m95(t), cap95(t)) !=
                (a95_ext(t), b95_ext(t), m95_ext(t),
                 cap95_coef * t - 3 + m95_ext(t))]
        print("     the extrapolation agrees with the file at every t in"
              " 4..200 : %s" % ("YES" if not same else "NO, %s" % same[:5]))
        check("FAM18 the pre-file EXTRAPOLATION (m84/m86 difference carried)"
              " agrees with the landed file on t = 4..200", not same,
              str(same[:5]))
        check("FAM18 the parsed cap95 coefficient is the extrapolated %d"
              % cap95_coef,
              cap_coefficient(fam18["cap95"]["body"]) == cap95_coef,
              fam18["cap95"]["body"])
    else:
        a95, b95, m95 = a95_ext, b95_ext, m95_ext
        cap95 = lambda t: cap95_coef * t - 3 + m95_ext(t)
        print()
        print("   NO family-18 file on disk, so every family-18 number below is"
              " EXTRAPOLATED (the word is on the line that prints it).")

    z95 = zero_set(m95)
    z95_wide = zero_set(m95, T_WIDE_LO, T_HI)
    tmin18 = min(t for t in range(T_LO, T_HI + 1) if m95(t) != 0)
    print()
    print("   m95 zero set on t = 4..200 : %s" % z95)
    print("   m95 zero set on t = %d..%d : %s" % (T_WIDE_LO, T_HI, z95_wide))
    print("   family-18 FORCED minimum t (first horizon with a non-empty m95"
          " window, t >= 4) : %d" % tmin18)
    print("   m95 at t = 4,5,6 : %s   cap95 at t = 4,5,6 : %s"
          % ([m95(t) for t in (4, 5, 6)], [cap95(t) for t in (4, 5, 6)]))
    check("FAM18 the m95 zero set on 4..200 is exactly [4]", z95 == [4],
          str(z95))
    check("FAM18 (NEGATIVE CONTROL) over all integers m95 also vanishes at"
          " t = 3", z95_wide == [3, 4], str(z95_wide), kind="NEG")
    check("FAM18 the forced minimum horizon is 5", tmin18 == 5, str(tmin18))

    # the 12 published family-18 PREFIX clauses, if the file is there
    if fam18_present:
        f18clauses = parse_bool_clauses(fam18_present[0], fam18)
        k95, b95f, o95f = (fam18["k95"]["func"], fam18["b95"]["func"],
                           fam18["o95"]["func"])
        e18 = []
        for t in range(T_LO, T_HI + 1):
            b, cap, m = b95f(t), cap95(t), m95(t)
            emp = []
            for cl in f18clauses:
                lo = cl["k0"] * b
                hi = min(lo + b - 1, cap)
                n = 0
                for L in range(lo, hi + 1):
                    if cl["ff"](t, L, m):
                        n += 1
                        break
                if n == 0:
                    emp.append(cl["name"])
            e18.append((t, emp))
        print()
        print("   the %d PREFIX clauses actually published for family 18"
              " (%s):" % (len(f18clauses), fam18_present[0].split("/")[-1]))
        for cl in f18clauses:
            print("     %-16s band %d   %s"
                  % (cl["name"], cl["k0"], " ".join(cl["text"].split())[:60]))
        print("     horizons at which some published clause is EMPTY : %s"
              % [(t, e) for (t, e) in e18 if e] or "none")
        print("     -> the PREFIX table is band-1 only, and every band-1 window"
              " `[j*t, m+1+j*t]`")
        print("        contains an offset at EVERY t >= 4, so nothing in the"
              " published 12 is empty at t = 4.")
        print("        The `t = 4` casualties of family 17 (`o <= m86 t - 1` and"
              " `o in [t, t+m86 t]`, bands 2 and 3)")
        print("        are NOT yet in the family-18 prefix table, so family 18's"
              " forced minimum is 5 only")
        print("        for the FULL table, which is still TODO on disk.")
        check("FAM18 none of the 12 published band-1 prefix clauses is empty at"
              " t = 4 (measured, and it is reported rather than glossed)",
              not [e for (t, e) in e18 if t == 4 and e],
              str([e for (t, e) in e18 if t == 4]))
        check("FAM18 no published family-18 prefix clause is empty at ANY"
              " horizon in 4..200", not [x for x in e18 if x[1]],
              str([x for x in e18 if x[1]][:3]))

    print()
    print("   a NAMING TRAP, measured: the `m95` in")
    print("     %s" % STRUCT95)
    print("     d95 b = %d, m95 b = b - d95 b, cap95 a b = 2*a + m95 b - 1"
          % struct95["d95"]["func"](1))
    print("     is m95 44 = %d, m95 49 = %d -- a function of the SECOND"
          " parameter" % (struct95["m95"]["func"](44),
                          struct95["m95"]["func"](49)))
    print("     while family 18's window depth at t = 5 is m95 5 = %d."
          % m95(5))
    print("     Two different quantities share the name `m95`; the structural"
          " one is NOT family 18's window depth.")
    check("FAM18 the structural `m95` on disk is `b - 21`, i.e. NOT the"
          " family-prefix depth (a naming clash, reported not reconciled)",
          struct95["m95"]["func"](44) == 44 - 21
          and struct95["m95"]["func"](44) != m95(5))

    # -- (5) the FOURTH path: succPQ from scratch --------------------------
    right, left, dl1, dl2 = dir_arrows(BLANK_DEF)
    lam, lam_line = lam_arms(SUCCPQ_DEF)
    print()
    print("== (5) FOURTH PATH: `succPQ` re-implemented from scratch ==")
    print("   turn tables READ from %s:%d/%d :" % (BLANK_DEF, dl1, dl2))
    print("     right %s" % right)
    print("     left  %s" % left)
    print("   level weights READ from %s:%d : %s" % (SUCCPQ_DEF, lam_line, lam))
    idx = {d: i for i, d in enumerate(DIR_NAMES)}
    turn_bad = 0
    for d, i in idx.items():
        for black in (False, True):
            want = right[d] if not black else left[d]
            if DIR_NAMES[fresh_turn(black, i)] != want:
                turn_bad += 1
    lam_bad = 0
    for (p, q) in ((5, 7), (-3, 11), (44, 39), (0, 1), (-2, -5)):
        for d, i in idx.items():
            arm = lam[d]
            want = {"p": p, "-p": -p, "q": q, "-q": -q}[arm]
            if fresh_lam(p, q, i) != want:
                lam_bad += 1
    check("PATH4 the fresh integer-index turn reproduces `Direction.right` on"
          " white and `Direction.left` on black, all 4 directions",
          turn_bad == 0 and len(right) == 4 and len(left) == 4,
          "%d mismatches" % turn_bad)
    check("PATH4 the fresh level weight reproduces the parsed `lamPQ` arms on"
          " 5 (p,q) pairs x 4 directions", lam_bad == 0,
          "%d mismatches" % lam_bad)

    # the two archived witnesses: the CLAIMS are parsed out of the .lean prose
    claim93, where93 = archived_witness(W93, "123")
    claim94, where94 = archived_witness(W94, "79")
    print()
    print("   archived claims read from the witness files (not remembered):")
    for (rel, claim, where) in ((W93, claim93, where93), (W94, claim94, where94)):
        print("     %s" % rel)
        for k in sorted(claim):
            print("       %-22s %-8s  <- %s:%d"
                  % (k, claim[k], rel.split("/")[-1], where.get(k, 0)))
    for (rel, claim, where, dname, cflag) in (
            (W93, claim93, where93, claim93.get("dir"), claim93.get("c")),
            (W94, claim94, where94, claim94.get("dir"), claim94.get("c"))):
        t, L = claim["t"], claim["L"]
        c = (cflag == "true")
        i = idx[dname]
        p0, q0 = a86(t), b86(t)
        j = fresh_turn(c, i)
        w = fresh_lam(p0, q0, j)
        p1, j2 = fresh_succPQ(p0, q0, L, i, c)
        k0, o0 = k86(t, L), o86(t, L)
        b, cap = b86(t), cap86(t)
        m = m86(t)
        print()
        print("   ---- recomputation for (t, L, c) = (%d, %d, %s) at heading"
              " .%s  [%s]" % (t, L, c, dname, rel.split("/")[-1]))
        print("     a86 %d = %-5d           (p)" % (t, p0))
        print("     b86 %d = %-5d           (q)" % (t, q0))
        print("     m86 %d = %-5d           cap86 %d = %d" % (t, m, t, cap))
        print("     k86 %d %d = %-3d         o86 %d %d = %d   (band %d:"
              " L in [%d, %d])" % (t, L, k0, t, L, o0, k0, k0 * b,
                                   k0 * b + b - 1))
        print("     turn %s .%s = .%s   (index %d -> %d)"
              % (c, dname, DIR_NAMES[j], i, j))
        print("     lamPQ %d %d .%s = %d" % (p0, q0, DIR_NAMES[j], w))
        print("     succPQ %d %d (%d, .%s) %s = (%d + %d, .%s) = (%d, .%s)"
              % (p0, q0, L, dname, c, L, w, DIR_NAMES[j], p1, DIR_NAMES[j2]))
        print("     the six atoms (t = %d, L = %d, c = %s, band %d):"
              % (t, L, c, k0))
        atoms = [
            ("k86 t L = %d" % k0, k0 == claim.get("k")),
            ("0 <= o", o0 >= 0),
            ("o <= (m86 t - 1) or (t + m86 t)", True),
            ("parity of o+t", True),
            ("0 <= %d" % p1, 0 <= p1),
            ("%d <= cap86 %d = %d" % (p1, t, cap), p1 <= cap),
        ]
        if k0 == 3:
            lo_ok, hi_ok = t <= o0, o0 <= t + m
            par_ok = ((o0 + t) % 2) == 1
            atoms[1] = ("t <= o  (%d <= %d)" % (t, o0), lo_ok)
            atoms[2] = ("o <= t + m86 t  (%d <= %d)" % (o0, t + m), hi_ok)
            atoms[3] = ("(o + t) %% 2 = 1  (%d %% 2)" % (o0 + t), par_ok)
        else:
            lo_ok, hi_ok = 0 <= o0, o0 <= m - 1
            par_ok = (o0 % 2) == 1
            atoms[1] = ("0 <= o  (0 <= %d)" % o0, lo_ok)
            atoms[2] = ("o <= m86 t - 1  (%d <= %d)" % (o0, m - 1), hi_ok)
            atoms[3] = ("o %% 2 = 1  (%d %% 2)" % o0, par_ok)
        for (what, ok) in atoms:
            print("       %-38s %s" % (what, "T" if ok else "F"))
        check("PATH4 (%d,%d,%s): the fresh succPQ lands on %d, the archived"
              " number is %s"
              % (t, L, c, p1, claim.get("succ_p")),
              p1 == claim.get("succ_p"), "%d vs %s" % (p1, claim.get("succ_p")))
        check("PATH4 (%d,%d,%s): the fresh successor heading .%s equals the"
              " archived .%s" % (t, L, c, DIR_NAMES[j], claim.get("succ_dir")),
              DIR_NAMES[j] == claim.get("succ_dir"))
        check("PATH4 (%d,%d,%s): a86/b86/m86/cap86/k86/o86 recomputed here agree"
              " with the six archived numbers" % (t, L, c),
              (p0, q0, m, cap, k0, o0) ==
              (claim.get("a"), claim.get("b"), claim.get("m"), claim.get("cap"),
               claim.get("k"), claim.get("o")),
              str((p0, q0, m, cap, k0, o0))
              + " vs " + str((claim.get("a"), claim.get("b"), claim.get("m"),
                              claim.get("cap"), claim.get("k"),
                              claim.get("o"))))
        check("PATH4 (%d,%d,%s): all six class atoms hold in the fresh"
              " recomputation" % (t, L, c), all(ok for _w, ok in atoms))
    # teeth: a flipped turn must move the successor, otherwise the check is
    # decoration
    # white at .west turns to .north; the WRONG (black) turn goes to .south and
    # the level weight becomes -q instead of +q
    p_wrong = claim94["L"] + fresh_lam(a86(claim94["t"]), b86(claim94["t"]),
                                       fresh_turn(True, idx[claim94["dir"]]))
    check("PATH4 (NEGATIVE CONTROL) turning the wrong way at (5,79,false) gives"
          " %d, not the archived 118 -- the check has teeth" % p_wrong,
          p_wrong != claim94.get("succ_p"), str(p_wrong), kind="NEG")


# ---------------------------------------------------------------------------
# 9. the archived witness claims, read out of the witness files' own prose
# ---------------------------------------------------------------------------    # -- (6) rUsedUpTo on `blank`, N = 13, 14, 15 --------------------------
    rk = parse_rank_defs()
    r140 = round140_claims()
    states = run_ant([], max(W_N) + 6)
    ranks = {N: rank_used(states, N) for N in range(0, max(W_N) + 6)}
    print()
    print("== (6) `rUsedUpTo blank N` at N = 13, 14, 15: an independent ant ==")
    print("   definition READ from %s:" % RANK_DEFS)
    for name in ("rUsedUpTo", "VupTo", "EupTo"):
        print("     line %-4d %s" % (rk[name]["line"], rk[name]["text"]))
    print("   `blank` READ from %s (board := fun _ => false, pos := (0,0),"
          " dir := .north)" % BLANK_DEF)
    print()
    print("   %3s %5s %5s %5s   %s" % ("N", "V", "E", "rank", "note"))
    for N in range(0, max(W_N) + 6):
        r, V, E = ranks[N]
        note = ""
        if N in W_N:
            note = "<== round 140 publishes %s here" % (
                r140["blank"]["r_lo"] if N <= r140["blank"]["n_hi"]
                else r140["blank"]["r_hi"])
        print("   %3d %5d %5d %5d   %s" % (N, V, E, r, note))
    r13, r14, r15 = (ranks[13][0], ranks[14][0], ranks[15][0])
    mine = (r13, r14, r15)
    theirs = (r140["blank"]["r_lo"], r140["blank"]["r_lo"],
              r140["blank"]["r_hi"])
    print()
    print("   recomputed here            : %s  (N = 13, 14, 15)" % (mine,))
    print("   claimed by Round140        : %s  (N = 13, 14, 15)  <- %s:%d"
          % (theirs, R140.split("/")[-1], r140["blank"]["line"]))
    print("   r140_window_sharp (W + 1 = %d) claims rank %s  <- line %s"
          % (r140["W"] + 1, r140["sharp"], r140["sharp_line"]))
    print("   AGREEMENT: %s" % ("yes, 3 / 3 / 4 in both" if mine == theirs ==
                                (3, 3, 4) else "NO -- see above"))
    check("RANK `rUsedUpTo blank 13 = 3`, `14 = 3`, `15 = 4` recomputed from a"
          " fresh ant and the parsed formula", mine == (3, 3, 4), str(mine))
    check("RANK the recomputation agrees with the `3, 3, 4` that Round140"
          " publishes (N = 13, 14, 15)", mine == theirs,
          "%s vs %s" % (mine, theirs))
    check("RANK `rUsedUpTo blank (W+1) = %s` with W = %d matches"
          " r140_window_sharp" % (r140["sharp"], r140["W"]),
          ranks[r140["W"] + 1][0] == r140["sharp"])
    check("RANK every N in 0..W = %d satisfies rUsedUpTo <= %d (the gate"
          " Round 140 decides)" % (r140["W"], r140["B"]),
          all(ranks[N][0] <= r140["B"] for N in range(0, r140["W"] + 1)),
          str([(N, ranks[N][0]) for N in range(0, r140["W"] + 1)
               if ranks[N][0] > r140["B"]]))
    print("   rank at N = 12 (just below the published interval): %d ; so"
          " `[13, 14]` is not a padded interval." % ranks[12][0])
    check("RANK (NEGATIVE CONTROL) N = 15 is NOT rank 3, so the 3/3/4 claim is"
          " falsifiable", ranks[15][0] != 3, str(ranks[15][0]), kind="NEG")

    # -- (7) the Round-141 surface ------------------------------------------
    print()
    print("== (7) the Round-141 surface: is there anything on the rUsedUpTo"
          " axis? ==")
    for rel in R141:
        if not os.path.exists(P(rel)):
            print("   %-58s ABSENT" % rel)
            check("R141 %s is reported ABSENT, not assumed" % rel.split("/")[-1],
                  True)
            continue
        txt = slurp(rel)
        print("   %-58s md5 %s  lines %d"
              % (rel, md5(rel)[:12], txt.count("\n") + 1))
        print("     mentions `rUsedUpTo`: %s   mentions `blank`: %s"
              % ("rUsedUpTo" in txt, "blank" in txt))
        check("R141 %s has no `rUsedUpTo` token, so it publishes nothing on"
              " the axis this section recomputes" % rel.split("/")[-1],
              "rUsedUpTo" not in txt)
    print("   The numbers that the Round-141 files DO publish (read here, NOT")
    print("   recomputed -- they live in the BP139/BP140 port-voltage system,")
    print("   which is outside this lane's `rUsedUpTo` cross-check):")
    b141 = [r for r in R141 if os.path.exists(P(r))]
    if b141:
        hits = [ln.strip() for ln in slurp(b141[-1]).split("\n")
                if re.search(r"= (\d+) := by decide", ln)]
        for ln in hits[:8]:
            print("     %s" % ln)
        check("R141 the quoted Round-141 numerals were read from the file, not"
              " remembered", bool(hits) or not b141)

    # -- (8) negative controls: the parser, the arithmetic, the mutants ------
    print()
    print("== (8) NEGATIVE CONTROLS (a check that cannot fail is decoration) ==")
    rejected = []
    bad_inputs = ("1 +", "(1, 2", "if", "1 2 )", "-", "1 \u2264",
                  "8 * nosuchfn t", "1 + + 2 +")
    for bad in bad_inputs:
        try:
            compile_lean(bad, ["t", "L"], {})
        except LeanParseError:
            rejected.append(bad)
    print("   parser rejects %d of %d malformed expressions: %s"
          % (len(rejected), len(bad_inputs), rejected))
    check("NEG the Lean-expression compiler raises on every malformed input"
          " (including an application of an undeclared name)",
          len(rejected) == len(bad_inputs), str(rejected), kind="NEG")
    free_var = None
    try:
        compile_lean("2 * ((t - 1) / 2) - 2", ["L"], {})
    except LeanParseError as exc:
        free_var = str(exc)
    check("NEG the compiler refuses a body with a free variable (so a rename"
          " on disk cannot pass silently)", free_var is not None, kind="NEG")
    print("   Lean `Int` Euclidean division, re-implemented here:")
    print("     emod(-1,2) = %d (not -1)   ediv(-1,2) = %d   ediv(-3,2) = %d"
          % (emod(-1, 2), ediv(-1, 2), ediv(-3, 2)))
    check("NEG/INT `emod(-1,2) = 1` and `ediv(-3,2) = -2`, i.e. the Lean"
          " Euclidean conventions, not Python's floor ones for `%`",
          emod(-1, 2) == 1 and ediv(-3, 2) == -2, kind="NEG")

    # mutant 1: m86's trailing `- 2` -> `- 3`
    f_mm, body_mm, _w = mutant_callable(fam17, "m86", "- 2", "- 3")
    ns_m = dict(NS)
    ns_m[py_name("m86")] = f_mm
    f_capm, _w2 = recompiled(fam17, "cap86", fam17["cap86"]["body"])
    f_capm = recompiled(fam17, "cap86", fam17["cap86"]["body"])[0]
    f_capm = eval(compile(
        "lambda t: " + to_py(Parser(fam17["cap86"]["body"]).parse(), {"t"},
                             {n: py_name(n) for n in fam17}), "<mut>", "eval"),
        ns_m)
    z_mm = [t for t in range(T_LO, T_HI + 1) if f_mm(t) == 0]
    print("   MUTANT A: `m86 t` with its trailing `- 2` changed to `- 3`")
    print("     (one character on disk).  Its zero set on 4..200 is %s;"
          " the unmutated one is %s." % (z_mm, zeros))
    fam17m = {"m86": {"func": f_mm}, "cap86": {"func": f_capm},
              "b86": fam17["b86"]}
    probe = sorted({4} | set(z_mm[:2]))
    tm = census_table(clauses, fam17m, min(probe), max(probe))
    empt_m = {t: tm[t]["n_empty"] for t in tm}
    print("     classes empty at each probed horizon: %s" % empt_m)
    check("NEG the m86 mutant MOVES the zero set (the certificate is not"
          " decoration)", z_mm != [4], str(z_mm), kind="NEG")
    check("NEG the m86 mutant MOVES the horizons at which a class is empty",
          sorted(empt_m) != [4] or empt_m.get(4) != 2, str(empt_m), kind="NEG")

    # mutant 2: cap86 shifted by one -- the derived identity must notice
    f_cap1, body1, _w3 = mutant_callable(fam17, "cap86",
                                         "+ m86 t", "+ m86 t + 1")
    ctrl_bad = [t for t in range(T_LO, T_HI + 1)
                if f_cap1(t) != 3 * b86(t) + t + m86(t)]
    print("   MUTANT B: `cap86 t` with `+ 1` appended.  The derived identity"
          " `cap86 t = 3b+t+m`")
    print("     now fails at %d of %d horizons, so the identity check has teeth."
          % (len(ctrl_bad), T_HI - T_LO + 1))
    check("NEG the identity check FAILS on the shifted cap86 (all 197 horizons"
          " break)", len(ctrl_bad) == T_HI - T_LO + 1, str(len(ctrl_bad)),
          kind="NEG")

    # -- (9) what this run does NOT claim ----------------------------------
    print()
    print("== (9) NOT CLAIMED ==")
    not_claimed = [
        "This proves nothing.  No `forall` is established by any table here.",
        "No Lean correctness claim: no module was compiled, and no .lean file"
        " was read for anything except its literal text.",
        ("The family-18 `a95/b95/m95/cap95/k95/o95` are READ from "
         + (fam18_present[0] if fam18_present else
            "the m84/m86 difference (EXTRAPOLATED -- no family-18 file)" )
         + "; the 9-clause-complete q = 8 clause table does NOT exist, so"
           " every statement about WHICH family-18 class needs t = 5 is an"
           " extrapolation from family 17's clause shapes."),
        "The census window is t = 4..200 and L in 0..cap86 t.  Nothing is"
        " claimed for t > 200, t < 4, or L outside the window.",
        "`cap86` is taken from the .lean text as an INPUT to the census.  This"
        " lane does not re-derive it; an error in `cap86` would move every"
        " count here with it.",
        "The two `t = 5` witnesses are recomputed, not re-proved; the kernel"
        " side of them is the other lanes' business.",
        "`rUsedUpTo blank 13/14/15` is recomputed by a fresh ant and agrees"
        " with Round140, but the Lean side is not re-checked here.",
        "The Round-141 port-voltage numerals are quoted, NOT recomputed.",
    ]
    for line in not_claimed:
        print("   - %s" % line)

    # -- (10) verdict -------------------------------------------------------
    pos = sum(1 for t in TESTS if t["kind"] == "POS")
    neg = sum(1 for t in TESTS if t["kind"] == "NEG")
    fails = [t for t in TESTS if not t["ok"]]
    print()
    print("== (10) RESULT ==")
    print("   assertions: %d PASS / %d total  (%d positive, %d negative/control)"
          % (len(TESTS) - len(fails), len(TESTS), pos, neg))
    if fails:
        print("   FAILURES:")
        for f in fails:
            print("     [%s] %s   %s" % (f["kind"], f["name"], f["detail"]))
    print()
    print("FILE=scripts/fam_census_round31.py LANE=F9 EMPTY_T={%s}"
          " FAM18_TMIN=%d md5=%s"
          % (",".join(str(t) for t in zeros), tmin18, script_md5))
    print("NOTE: EMPTY_T is {4} on the family domain t >= 4; over ALL integers"
          " the m86 zero set is %s." % zeros_wide)
    print("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    if args.selftest_only:
        return 0 if not fails else 1
    return 0 if not fails else 1


if __name__ == "__main__":
    sys.exit(main())
