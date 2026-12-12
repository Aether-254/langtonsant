#!/usr/bin/env python3
r"""fam_census_round32.py -- Round 32, lane F9.

TIER: EVIDENCE.  Exact-integer computation outside the Lean kernel.
Nothing produced here is a Lean theorem and nothing here enters the trust base.

WHAT THIS FILE DOES (and why it is not a re-run of round 31)
    This is the Round-32 witness-census extension.  It recomputes, on the
    source bytes as they stand today:

      (1) family 18's m95 zero set, both on the family domain and over Z;
      (2) family 17's m86 zero set;
      (3) the two t=4-empty case classes N/b3/#18 and W/b2/#16, by parsing
          their own clause texts out of CaseI90SeventeenthFamilyExtend.lean;
      (4) A299's two-xor quarter count, by direct enumeration for L=6,8,10,12;
      (5) A296's cut-free counts 48/172/688, by a from-scratch evOd / toBlock /
          MatchAt transport implementation;
      (6) Round141's per-word thresholds T(w), from a from-scratch rUsedUpTo
          AND qUsed simulation of the four reference words.

    No Lean file is imported, compiled, modified or invoked.  No `.olean` is
    read.  The script only opens files for reading and writes nothing.  All
    arithmetic is Python integers; Lean's Euclidean `/` and `%` are implemented
    explicitly for the small expression evaluator used on the source clauses.

USAGE
    python3 scripts/fam_census_round32.py --all
    python3 scripts/fam_census_round32.py --selftest-only

Two consecutive `--all` runs are byte-identical: the script prints only
deterministic data (source md5s, computed tables, and test results).
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys
from itertools import product

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def P(rel):
    return rel if os.path.isabs(rel) else os.path.join(ROOT, rel)


F95 = "scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean"
F86 = "scratch-codex/persist-d/CaseI86SeventeenthFamilyPrefix.lean"
F90 = "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean"
A299 = "scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean"
A296 = "scratch-codex/persist-a-width/A296CutFreeSurvivorType.lean"
A219 = "scratch-codex/persist-a-width/A219Parity.lean"
A234 = "scratch-codex/persist-a-width/A234AllEightN8Survivors.lean"
R141 = "scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean"
R69 = "scratch-codex/persist-c/r69_rank_defs.lean"
LANT = "LangtonsAnt.lean"
F9_R31 = "research/F9_ROUND31.md"

T_LO, T_HI = 4, 200
WIDE_LO, WIDE_HI = -1000, 1000

TESTS = []


# ---------------------------------------------------------------------------
# 0. read-only plumbing
# ---------------------------------------------------------------------------
def slurp(rel):
    with open(P(rel), "r", encoding="utf-8", errors="replace") as fh:
        return fh.read()


def md5(rel):
    h = hashlib.md5()
    with open(P(rel), "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def line_of(rel, needle):
    for i, ln in enumerate(slurp(rel).split("\n"), 1):
        if needle in ln:
            return i
    return None


# ---------------------------------------------------------------------------
# 1. a small, independent Lean expression reader
#    tokenizer -> recursive-descent parser -> AST interpreter
# ---------------------------------------------------------------------------
class LeanParseError(Exception):
    pass


TOKEN_OPS = set("≤≥≠∧∨¬+-*/%<>()=,")
KEYWORDS = {"if", "then", "else"}
NUM_RE = re.compile(r"[0-9]+")
IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")


def tokenize(text):
    toks, i, n = [], 0, len(text)
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
            continue
        if ch in TOKEN_OPS:
            toks.append(ch)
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
        raise LeanParseError("unexpected character %r in %r" % (ch, text[:80]))
    return toks


# binding powers: comparison < additive < multiplicative < application
BIN_PREC = {"≤": 2, "≥": 2, "=": 2, "≠": 2, "<": 2, ">": 2,
            "+": 3, "-": 3, "*": 4, "/": 4, "%": 4}
APP_PREC = 6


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
                                 % (tok, cur, self.text[:80]))
        if cur is None:
            raise LeanParseError("unexpected end of %r" % (self.text[:80],))
        self.i += 1
        return cur

    def parse(self):
        node = self.expr(0)
        if self.peek() is not None:
            raise LeanParseError("trailing token %r in %r"
                                 % (self.peek(), self.text[:80]))
        return node

    def atom_start(self, tok):
        if tok is None or tok in KEYWORDS:
            return False
        return bool(IDENT_RE.fullmatch(tok) or NUM_RE.fullmatch(tok)
                    or tok == "(")

    def expr(self, min_prec):
        node = self.prim()
        while True:
            tok = self.peek()
            if tok in BIN_PREC and BIN_PREC[tok] >= min_prec:
                self.eat()
                prec = BIN_PREC[tok]
                rhs = self.expr(prec + 1)
                node = ("bin", tok, node, rhs)
            elif self.atom_start(tok) and APP_PREC >= min_prec:
                arg = self.prim()
                node = ("app", node, arg)
            else:
                break
        return node

    def prim(self):
        tok = self.peek()
        if tok == "-":
            self.eat()
            return ("neg", self.expr(5))
        if tok == "(":
            self.eat()
            node = self.expr(0)
            self.eat(")")
            return node
        if tok == "if":
            self.eat()
            cond = self.expr(0)
            self.eat("then")
            yes = self.expr(0)
            self.eat("else")
            no = self.expr(0)
            return ("if", cond, yes, no)
        if tok is None:
            raise LeanParseError("unexpected end of %r" % (self.text[:80],))
        if NUM_RE.fullmatch(tok):
            self.eat()
            return ("int", int(tok))
        if IDENT_RE.fullmatch(tok) and tok not in KEYWORDS:
            self.eat()
            return ("var", tok)
        raise LeanParseError("unexpected token %r in %r"
                             % (tok, self.text[:80]))


def emod(a, b):
    """Lean 4 Int Euclidean remainder: always in [0, |b|)."""
    if b == 0:
        raise ZeroDivisionError("Lean Int.emod by 0")
    return a % abs(b)


def ediv(a, b):
    """Lean 4 Int Euclidean division (Python floor matches it for b > 0)."""
    if b == 0:
        raise ZeroDivisionError("Lean Int.ediv by 0")
    return (a - emod(a, b)) // b


def env_eval(node, env, funcs):
    k = node[0]
    if k == "int":
        return node[1]
    if k == "var":
        if node[1] not in env:
            raise LeanParseError("free variable %r" % (node[1],))
        return env[node[1]]
    if k == "neg":
        return -env_eval(node[1], env, funcs)
    if k == "if":
        return (env_eval(node[2], env, funcs) if env_eval(node[1], env, funcs)
                else env_eval(node[3], env, funcs))
    if k == "bin":
        op = node[1]
        a = env_eval(node[2], env, funcs)
        b = env_eval(node[3], env, funcs)
        if op == "/":
            return ediv(a, b)
        if op == "%":
            return emod(a, b)
        return {
            "≤": lambda: a <= b, "≥": lambda: a >= b,
            "=": lambda: a == b, "≠": lambda: a != b,
            "<": lambda: a < b, ">": lambda: a > b,
            "+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b,
        }[op]()
    if k == "app":
        args = []
        head = node
        while head[0] == "app":
            args.append(head[2])
            head = head[1]
        if head[0] != "var":
            raise LeanParseError("application head is not a name: %r" % (head,))
        name = head[1]
        if name not in funcs:
            raise LeanParseError("unknown function %r" % (name,))
        vals = [env_eval(a, env, funcs) for a in reversed(args)]
        return funcs[name](*vals)
    raise LeanParseError("bad AST node %r" % (node,))


def extract_def_body(rel, name):
    """Return (body, 1-based line of `def name`) from a `.lean` file."""
    lines = slurp(rel).split("\n")
    pat = re.compile(r"^\s*def\s+" + re.escape(name) + r"\b")
    hits = [i for i, ln in enumerate(lines) if pat.match(ln)]
    if len(hits) != 1:
        raise LeanParseError("%s: `def %s` found %d times (want 1)"
                             % (rel, name, len(hits)))
    i0 = hits[0]
    head = lines[i0]
    m = re.match(r"^\s*def\s+" + re.escape(name) + r"\s*(.*)$", head)
    rest = m.group(1)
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
        raise LeanParseError("%s: no top-level ':=' in `def %s`" % (rel, name))
    body0 = rest[split_at + 2:]
    body_lines = [body0]
    j = i0 + 1
    while j < len(lines):
        ln = lines[j]
        if not ln.strip() or not ln[:1].isspace():
            break
        body_lines.append(ln)
        j += 1
    return "\n".join(body_lines).strip(), i0 + 1


def build_def(rel, name, params, funcs, ns):
    body, line = extract_def_body(rel, name)
    ast = Parser(body).parse()

    def fn(*args):
        if len(args) != len(params):
            raise TypeError("%s wants %d args, got %d"
                            % (name, len(params), len(args)))
        return env_eval(ast, dict(zip(params, args)), funcs)

    ns[name] = fn
    return {"name": name, "body": body, "line": line, "params": params,
            "func": fn, "rel": rel}


# ---------------------------------------------------------------------------
# 2. source clauses of pred90
# ---------------------------------------------------------------------------
def split_top(text, sep):
    """Split at `sep` only when parenthesis depth is zero."""
    out, start, depth, i = [], 0, 0, 0
    while i < len(text):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            out.append(text[start:i])
            i += len(sep)
            start = i
            continue
        i += 1
    out.append(text[start:])
    return [x.strip() for x in out if x.strip()]


def strip_outer(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        balanced = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    balanced = False
                    break
        if not balanced:
            break
        s = s[1:-1].strip()
    return s


def pred_branches(rel, defname):
    lines = slurp(rel).split("\n")
    hits = [i for i, ln in enumerate(lines)
            if re.match(r"^\s*def\s+" + re.escape(defname) + r"\b", ln)]
    if len(hits) != 1:
        raise LeanParseError("%s: %d `def %s` blocks (want 1)"
                             % (rel, len(hits), defname))
    i0 = hits[0]
    i1 = len(lines)
    for i in range(i0, len(lines)):
        if lines[i].startswith("/-! ## 3"):
            i1 = i
            break
    branches, cur = {}, None
    for ln in lines[i0:i1]:
        s = ln.strip()
        m = re.match(r"^\| \.(\w+) =>\s*(.*)$", s)
        if m:
            cur = m.group(1)
            branches[cur] = [m.group(2)]
        elif cur is not None and s:
            branches[cur].append(s)
    return branches, i0 + 1


def parse_clauses(rel, defname, funcs):
    branches, line = pred_branches(rel, defname)
    clauses = {}
    for direction in ("north", "east", "south", "west"):
        if direction not in branches:
            raise LeanParseError("%s: missing `.%s` branch" % (rel, direction))
        body = " ".join(branches[direction])
        parts = split_top(body, "∨")
        rows = []
        for idx, part in enumerate(parts):
            part = strip_outer(part)
            atoms = split_top(part, "∧")
            asts = [Parser(a).parse() for a in atoms]
            m = re.search(r"k86\s+t\s+L\s*=\s*(\d+)", atoms[0])
            if not m:
                raise LeanParseError("clause %s/%d has no band atom: %r"
                                     % (direction, idx, atoms[0]))
            k0 = int(m.group(1))

            def pred(t, L, _asts=tuple(asts)):
                env = {"t": t, "L": L}
                return all(env_eval(a, env, funcs) for a in _asts)

            rows.append({"dir": direction, "idx": idx, "k0": k0,
                         "text": part, "atoms": atoms, "pred": pred})
        clauses[direction] = rows
    return clauses, line


def clause_solutions(cl, t, cap, b):
    """Exact L-solutions, scanning through the clause's whole band (and cap)."""
    hi = max(cap, 4 * b - 1)
    sols = [L for L in range(0, hi + 1) if cl["pred"](t, L)]
    return sols


def class_label(cl):
    return "%s/b%d/#%d" % ({"north": "N", "east": "E", "south": "S",
                            "west": "W"}[cl["dir"]], cl["k0"], cl["idx"])


# ---------------------------------------------------------------------------
# 3. independent A296 transport
# ---------------------------------------------------------------------------
def ev_od(word):
    """a296_evOd: even-index bits and odd-index bits, in order."""
    ev, od = [], []
    for i, bit in enumerate(word):
        (ev if i % 2 == 0 else od).append(bit)
    return ev, od


def to_block(word):
    """a296_toBlock: interleave ev/od into one row, replicate it four times."""
    ev, od = ev_od(word)
    row = (ev, od)
    return (row, row, row, row)


def match_at(k, rows):
    """A219.MatchAt k (B0,B1,B2,B3) on the four-row block, verbatim."""
    pref = [(ev[:k], od[:k]) for ev, od in rows]
    if any(len(ev) != k or len(od) != k for ev, od in pref):
        return False
    ones = [sum(ev) + sum(od) for ev, od in pref]
    sgn = [sum(od) - sum(ev) for ev, od in pref]
    return (ones[0] == k + sgn[3] and ones[1] == k + sgn[2]
            and ones[2] == k - sgn[0] and ones[3] == k - sgn[1])


def cut_free_below(n, word):
    """a296_cutFreeBelowDec n: no prefix match at 1 <= k < n."""
    rows = to_block(word)
    for k in range(n):
        if k >= 1 and match_at(k, rows):
            return False
    return True


def words_of_length(L):
    return product((False, True), repeat=L)


# ---------------------------------------------------------------------------
# 4. independent ant / rank simulation
# ---------------------------------------------------------------------------
RIGHT = {0: 1, 1: 2, 2: 3, 3: 0}       # north -> east -> south -> west
LEFT = {0: 3, 1: 0, 2: 1, 3: 2}
MOVE = {0: (0, 1), 1: (1, 0), 2: (0, -1), 3: (-1, 0)}


def turn(black, d):
    return LEFT[d] if black else RIGHT[d]


def simulate(board, n_max, reverse_turn=False):
    """Return positions[0..n_max] and arcs[0..n_max-1]."""
    b = dict(board)
    pos, d = (0, 0), 0
    positions, arcs = [pos], []
    for _ in range(n_max):
        c = bool(b.get(pos, False))
        d = (LEFT[d] if (not c) else RIGHT[d]) if reverse_turn else turn(c, d)
        b[pos] = not c
        dx, dy = MOVE[d]
        nxt = (pos[0] + dx, pos[1] + dy)
        arcs.append((pos, nxt))
        pos = nxt
        positions.append(pos)
    return positions, arcs


def same_edge(a, b):
    return a == b or (a[0] == b[1] and a[1] == b[0])


def rank_by_vertices_edges(positions, arcs, N):
    V = len(set(positions[:N + 1]))
    E = len({arcs[i] if arcs[i][0] <= arcs[i][1] else (arcs[i][1], arcs[i][0])
             for i in range(N)})
    return E + 1 - V, V, E


def q_used(positions, arcs, N):
    """qUsed = count of first-edge traversals whose landing cell is not fresh."""
    q = 0
    for t in range(N):
        e = arcs[t]
        first_edge = not any(same_edge(e, arcs[u]) for u in range(t))
        fresh_land = not any(positions[u] == positions[t + 1]
                             for u in range(t + 1))
        if first_edge and not fresh_land:
            q += 1
    return q


REFERENCE_WORDS = {
    "blank": {},
    "singleBlack(0,0)": {(0, 0): True},
    "twoBlack": {(1, 0): True, (2, 0): True},
    "twoBlackDiag": {(0, 0): True, (1, 1): True},
}


# ---------------------------------------------------------------------------
# 5. test harness
# ---------------------------------------------------------------------------
def check(kind, name, ok, detail=""):
    ok = bool(ok)
    TESTS.append({"kind": kind, "name": name, "ok": ok, "detail": str(detail)})
    if not ok:
        print("   FAIL [%s] %s   %s" % (kind, name, detail))
    return ok


def compute():
    data = {}
    ns = {}

    # files and hashes
    data["files"] = {}
    for rel in (F95, F86, F90, A299, A296, A219, A234, R141, R69, LANT, F9_R31):
        data["files"][rel] = {"md5": md5(rel), "lines": len(slurp(rel).split("\n"))}

    # m86 / k86 / b86 / cap86, parsed from CaseI86
    d_m86 = build_def(F86, "m86", ["t"], ns, ns)
    d_b86 = build_def(F86, "b86", ["t"], ns, ns)
    d_k86 = build_def(F86, "k86", ["t", "L"], ns, ns)
    d_cap86 = build_def(F86, "cap86", ["t"], ns, ns)
    data["m86"] = d_m86
    data["b86"] = d_b86
    data["k86"] = d_k86
    data["cap86"] = d_cap86
    m86, b86, cap86 = d_m86["func"], d_b86["func"], d_cap86["func"]

    # m95, parsed from CaseI95
    ns95 = {}
    d_m95 = build_def(F95, "m95", ["t"], ns95, ns95)
    data["m95"] = d_m95
    m95 = d_m95["func"]

    # zero sets
    data["m95_zero_domain"] = [t for t in range(T_LO, T_HI + 1)
                               if m95(t) == 0]
    data["m95_zero_wide"] = [t for t in range(WIDE_LO, WIDE_HI + 1)
                             if m95(t) == 0]
    data["m86_zero_domain"] = [t for t in range(T_LO, T_HI + 1)
                               if m86(t) == 0]
    data["m86_zero_wide"] = [t for t in range(WIDE_LO, WIDE_HI + 1)
                             if m86(t) == 0]
    data["m86_values"] = [m86(t) for t in range(T_LO, T_HI + 1)]
    data["m95_values"] = [m95(t) for t in range(T_LO, T_HI + 1)]

    # source clauses
    clauses, pred_line = parse_clauses(F90, "pred90", ns)
    data["clauses"] = clauses
    data["pred_line"] = pred_line
    data["class_N"] = clauses["north"][18]
    data["class_W"] = clauses["west"][16]

    # class emptiness at t=4 and t=5
    data["class_rows"] = []
    for cl in (data["class_N"], data["class_W"]):
        row = {"label": class_label(cl), "cl": cl, "t": {}}
        for t in (4, 5):
            sols = clause_solutions(cl, t, cap86(t), b86(t))
            row["t"][t] = {"sols": sols, "count": len(sols),
                           "cap": cap86(t), "m": m86(t), "b": b86(t)}
        data["class_rows"].append(row)

    # A299 two-xor counts
    def two_xor(word):
        return (len(word) >= 4 and word[0] != word[2]
                and word[1] != word[3])

    data["xor"] = {}
    for L in (4, 6, 8, 10, 12):
        data["xor"][L] = {
            "count": sum(1 for w in words_of_length(L) if two_xor(w)),
            "expected": 2 ** (L - 2),
            "total": 2 ** L,
        }

    # cut-free counts
    data["cutfree"] = {}
    for L in (6, 8, 10):
        data["cutfree"][L] = sum(1 for w in words_of_length(L)
                                 if cut_free_below(5, w))

    # thresholds and rank=qUsed
    data["thresholds"] = {}
    data["rank_tables"] = {}
    for name, board in REFERENCE_WORDS.items():
        pos, arcs = simulate(board, 24)
        ranks = [rank_by_vertices_edges(pos, arcs, N)[0]
                 for N in range(25)]
        qs = [q_used(pos, arcs, N) for N in range(25)]
        T = next(N for N in range(25) if ranks[N] == 4)
        data["thresholds"][name] = T
        data["rank_tables"][name] = {"ranks": ranks, "q": qs,
                                     "T": T,
                                     "rank_Tm1": ranks[T - 1],
                                     "rank_T": ranks[T]}
    return data


# ---------------------------------------------------------------------------
# 6. the report
# ---------------------------------------------------------------------------
def print_report(data):
    print("ROUND 32 / LANE F9 -- family witness census and independent numeric re-checks")
    print("TIER: EVIDENCE -- exact Python integer computation outside the Lean kernel")
    print()

    print("== 0. files read (read-only; md5 is a change detector, not authenticity) ==")
    for rel, f in data["files"].items():
        print("  %-62s md5 %s  lines %d" % (rel, f["md5"], f["lines"]))
    print()

    print("== 1. m95 (family 18) from CaseI95EighteenthFamilyPrefix.lean ==")
    print("  def m95 line %d : %s" % (data["m95"]["line"],
                                      " ".join(data["m95"]["body"].split())))
    print("  parsed m95 t = 2 * ((t - 1) / 2) - 2, Lean Euclidean division")
    print("  {t in 4..200 : m95 t = 0} = %s" % data["m95_zero_domain"])
    print("  over ALL integers, exactly: m95 t = 0 <=> t in [3, 4]")
    print("    reason: m95 t = 0  <=>  ediv(t-1,2) = 1  <=>  t-1 in [2,4)  <=>  t in {3,4}")
    print("  wide scan -1000..1000 : %s" % data["m95_zero_wide"])
    print("  F9_ROUND31 reports family domain [4] and all-integer [3, 4]")
    print("  agreement with F9_ROUND31: %s"
          % ("YES" if data["m95_zero_domain"] == [4]
             and data["m95_zero_wide"] == [3, 4] else "*** DISAGREEMENT ***"))
    print("  m95 at t=4,5,6: %s" % [data["m95"]["func"](t) for t in (4, 5, 6)])
    print()

    print("== 2. m86 (family 17) from CaseI86SeventeenthFamilyPrefix.lean ==")
    print("  def m86 line %d : %s" % (data["m86"]["line"],
                                      " ".join(data["m86"]["body"].split())))
    print("  {t in 4..200 : m86 t = 0} = %s" % data["m86_zero_domain"])
    print("  over ALL integers, exactly: m86 t = 0 <=> t in [3, 4]")
    print("  wide scan -1000..1000 : %s" % data["m86_zero_wide"])
    print("  m86 at t=3,4,5: %s" % [data["m86"]["func"](t) for t in (3, 4, 5)])
    print()

    print("== 3. two census classes, parsed from pred90 (CaseI90 line %d) ==" % data["pred_line"])
    for row in data["class_rows"]:
        print("  class %s" % row["label"])
        print("    source clause: %s" % row["cl"]["text"])
        for t in (4, 5):
            r = row["t"][t]
            print("    t=%d  cap86=%d  m86=%d  solutions=%d  %s"
                  % (t, r["cap"], r["m"], r["count"], r["sols"]))
        print("    verdict: t=4 EMPTY=%s ; t=5 EMPTY=%s"
              % (row["t"][4]["count"] == 0, row["t"][5]["count"] == 0))
    n4 = data["class_rows"][0]["t"][4]["count"]
    w4 = data["class_rows"][1]["t"][4]["count"]
    n5 = data["class_rows"][0]["t"][5]["count"]
    w5 = data["class_rows"][1]["t"][5]["count"]
    if n4 == 0 and w4 == 0 and n5 > 0 and w5 > 0:
        print("  both classes are empty exactly at t=4 and non-empty at t=5")
        print("  agreement with F9_ROUND29/30/31: YES")
    else:
        print("  *** DISAGREEMENT with F9_ROUND29/30/31: t=4 counts (%d,%d), t=5 counts (%d,%d) ***"
              % (n4, w4, n5, w5))
    print()

    print("== 4. A299 two-xor quarter, direct enumeration ==")
    print("  predicate: b0 != b2 and b1 != b3")
    for L in (4, 6, 8, 10, 12):
        r = data["xor"][L]
        print("    L=%2d  count=%4d  total=%4d  2^(L-2)=%4d  %s"
              % (L, r["count"], r["total"], r["expected"],
                 "MATCH" if r["count"] == r["expected"] else "*** MISMATCH ***"))
    print()

    print("== 5. A296 cut-free counts, from-scratch evOd/toBlock/MatchAt transport ==")
    expected = {6: 48, 8: 172, 10: 688}
    for L in (6, 8, 10):
        c = data["cutfree"][L]
        print("    L=%2d  cut-free count=%4d  expected=%4d  %s"
              % (L, c, expected[L],
                 "MATCH" if c == expected[L] else "*** MISMATCH ***"))
    print()

    print("== 6. Round141 per-word thresholds, from-scratch rUsedUpTo and qUsed ==")
    claimed = {"blank": 15, "singleBlack(0,0)": 16,
               "twoBlack": 23, "twoBlackDiag": 16}
    for name, T in data["thresholds"].items():
        tab = data["rank_tables"][name]
        print("    %-17s T=%2d  r(T-1)=%d  r(T)=%d  claimed=%2d  %s"
              % (name, T, tab["rank_Tm1"], tab["rank_T"], claimed[name],
                 "MATCH" if T == claimed[name] else "*** MISMATCH ***"))
        print("      ranks N=0..24: %s" % tab["ranks"])
        same = all(a == b for a, b in zip(tab["ranks"], tab["q"]))
        print("      rUsedUpTo == qUsed on N=0..24: %s" % same)
    print()


def run_tests(data):
    m86 = data["m86"]["func"]
    m95 = data["m95"]["func"]
    cap86 = data["cap86"]["func"]
    b86 = data["b86"]["func"]
    clauses = data["clauses"]

    # ---------------- positive controls ----------------
    check("POS", "m95 source formula agrees with 2*ediv(t-1,2)-2 on 4..200",
          all(m95(t) == 2 * ediv(t - 1, 2) - 2 for t in range(T_LO, T_HI + 1)))
    check("POS", "m95 zero set on family domain is {4}",
          data["m95_zero_domain"] == [4], data["m95_zero_domain"])
    check("POS", "m95 zero set over all integers is {3,4}",
          data["m95_zero_wide"] == [3, 4], data["m95_zero_wide"])
    check("POS", "m86 zero set on family domain is {4}",
          data["m86_zero_domain"] == [4], data["m86_zero_domain"])
    check("POS", "m86 zero set over all integers is {3,4}",
          data["m86_zero_wide"] == [3, 4], data["m86_zero_wide"])

    rN = data["class_rows"][0]
    rW = data["class_rows"][1]
    check("POS", "N/b3/#18 is EMPTY at t=4", rN["t"][4]["count"] == 0,
          rN["t"][4]["sols"])
    check("POS", "N/b3/#18 is NON-EMPTY at t=5", rN["t"][5]["count"] > 0,
          rN["t"][5]["sols"])
    check("POS", "W/b2/#16 is EMPTY at t=4", rW["t"][4]["count"] == 0,
          rW["t"][4]["sols"])
    check("POS", "W/b2/#16 is NON-EMPTY at t=5", rW["t"][5]["count"] > 0,
          rW["t"][5]["sols"])
    check("POS", "N/b3/#18 t=5 has the single solution L=123",
          rN["t"][5]["sols"] == [123], rN["t"][5]["sols"])
    check("POS", "W/b2/#16 t=5 has the single solution L=79",
          rW["t"][5]["sols"] == [79], rW["t"][5]["sols"])

    check("POS", "A299 two-xor count = 2^(L-2) for L=6,8,10,12",
          all(data["xor"][L]["count"] == data["xor"][L]["expected"]
              for L in (6, 8, 10, 12)),
          {L: data["xor"][L]["count"] for L in (6, 8, 10, 12)})
    check("POS", "A296 cut-free count at L=6 is 48", data["cutfree"][6] == 48,
          data["cutfree"][6])
    check("POS", "A296 cut-free count at L=8 is 172", data["cutfree"][8] == 172,
          data["cutfree"][8])
    check("POS", "A296 cut-free count at L=10 is 688", data["cutfree"][10] == 688,
          data["cutfree"][10])

    claimed = {"blank": 15, "singleBlack(0,0)": 16,
               "twoBlack": 23, "twoBlackDiag": 16}
    for name, want in claimed.items():
        check("POS", "Round141 threshold T(%s)=%d" % (name, want),
              data["thresholds"][name] == want,
              data["thresholds"][name])
    check("POS", "rUsedUpTo == qUsed on all four words, N=0..24",
          all(all(a == b for a, b in zip(tab["ranks"], tab["q"]))
              for tab in data["rank_tables"].values()))

    # ---------------- negative controls ----------------
    mut95 = lambda t: 2 * ediv(t - 1, 2) - 3
    mut86 = lambda t: 2 * ediv(t - 1, 2) - 1
    check("NEG", "mutant m95 (trailing -3) does not keep zero set {4}",
          [t for t in range(T_LO, T_HI + 1) if mut95(t) == 0] != [4],
          [t for t in range(T_LO, T_HI + 1) if mut95(t) == 0])
    check("NEG", "mutant m86 (trailing -1) does not keep zero set {4}",
          [t for t in range(T_LO, T_HI + 1) if mut86(t) == 0] != [4],
          [t for t in range(T_LO, T_HI + 1) if mut86(t) == 0])
    check("NEG", "adjacent north class #17 is NOT empty at t=4 (selection matters)",
          len(clause_solutions(clauses["north"][17], 4, cap86(4), b86(4))) > 0)
    check("NEG", "adjacent west class #15 is NOT empty at t=4 (selection matters)",
          len(clause_solutions(clauses["west"][15], 4, cap86(4), b86(4))) > 0)
    wrong_xor_L8 = sum(1 for w in words_of_length(8)
                       if len(w) >= 4 and w[0] != w[2])
    check("NEG", "dropping b1 != b3 changes the A299 L=8 count",
          wrong_xor_L8 != data["xor"][8]["expected"], wrong_xor_L8)
    n4_count = sum(1 for w in words_of_length(8) if cut_free_below(4, w))
    check("NEG", "cut-free with n=4 does not reproduce 172 at L=8",
          n4_count != 172, n4_count)

    wrong_T = {}
    for name, board in REFERENCE_WORDS.items():
        pos, arcs = simulate(board, 24, reverse_turn=True)
        vals = [rank_by_vertices_edges(pos, arcs, N)[0] for N in range(25)]
        wrong_T[name] = next((N for N in range(25) if vals[N] == 4), None)
    check("NEG", "reversed-turn mutant does not reproduce the threshold tuple",
          tuple(wrong_T.values()) != tuple(claimed.values()), wrong_T)
    check("NEG", "the all-integer zero-set check is not blind to t=3",
          [t for t in range(-20, 201) if m95(t) == 0] == [3, 4])
    wrong_rank = all(data["rank_tables"][name]["ranks"][15] == 4
                     for name in data["rank_tables"])
    check("NEG", "rank 4 is not universal at N=15 (twoBlack/twoBlackDiag differ)",
          not wrong_rank)

    bad = ["1 +", "if", "(1, 2", "1 + + 2", "1 2 )"]
    rejected = 0
    for s in bad:
        try:
            Parser(s).parse()
        except LeanParseError:
            rejected += 1
    check("NEG", "parser rejects malformed expressions", rejected == len(bad),
          "%d/%d" % (rejected, len(bad)))

    # ---------------- summary ----------------
    pos = [t for t in TESTS if t["kind"] == "POS"]
    neg = [t for t in TESTS if t["kind"] == "NEG"]
    passed = sum(1 for t in TESTS if t["ok"])
    pos_pass = sum(1 for t in pos if t["ok"])
    neg_pass = sum(1 for t in neg if t["ok"])
    print("assertions: %d PASS / %d total  (positive %d/%d, negative controls %d/%d)"
          % (passed, len(TESTS), pos_pass, len(pos), neg_pass, len(neg)))
    print("SELFTEST_PASS=%d/%d" % (passed, len(TESTS)))
    print("TIER: EVIDENCE.  Nothing here enters the Lean trust base.")
    return passed == len(TESTS)


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--all", action="store_true", help="full report + self-tests")
    ap.add_argument("--selftest-only", action="store_true",
                    help="run the checks and print only the summary")
    args = ap.parse_args(argv)
    if not args.all and not args.selftest_only:
        ap.print_help()
        return 2

    data = compute()
    if args.all:
        print_report(data)
    ok = run_tests(data)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
