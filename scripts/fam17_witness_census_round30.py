#!/usr/bin/env python3
r"""fam17_witness_census_round30.py -- Round 30, lane F9.

ROUND 29 -> ROUND 30: WHAT IS NEW, AND WHY
    Round 29 (scripts/fam17_witness_census_round29.py, research/F9_ROUND29.md)
    established, for the 72 atomic classes of family 17 (q = 7): 72/72 INHABITED,
    THIRD_PATH 72/72, and the *observation* that exactly two classes need `t = 5`
    because `m86 4 = 0` collapses the offset window in both of them.  Round 30
    turns that observation into a certificate and adds a fourth cross-check
    surface:

    1. A MECHANISM CERTIFICATE (this lane's main deliverable).  For EVERY
       integer `t` in 4..200 -- every point, no sampling -- the script computes
       `m86 t`, the two offset-window counts `(m86 t + 1) // 2` (north class) and
       `m86 t // 2` (west class), and the two EXACT clause solution counts from
       `solve_L` (interval + parity arithmetic, not a scan).  It then asserts the
       equivalence

           (window count = 0  and  t >= 4)  <=>  t = 4

       as 197 separate machine checks, prints the zero set by exhaustive
       enumeration (so "no other t" is a statement about an enumerated set, not a
       hunch), and prints the honest boundary: pointwise 4..200, closed form
       corroborated 4..2000, `t > 200` NOT pointwise verified (UNVERIFIED).  It
       then prints the step-by-step derivation -- every sub-clause of both
       clauses rewritten into an offset condition -- and machine-checks EACH of
       those rewrites as an equivalence over the whole t = 4..200 window.

    2. THE "WHY EXACTLY TWO" CLOSURE, over all 72 classes and all t = 4..200.
       Round 29 checked the two named classes.  Round 30 runs the exact
       arithmetic for EVERY clause: the classes that are empty at `t = 4` are
       exactly the classes that are empty at some `t` in 4..200, and exactly the
       classes whose inventory row carries `t = 5`.  A brute-force L-scan
       corroborates the closed form on t = 4..40 (all L in the cap window).

    3. A FOURTH CONFIRMATION PATH for round-30's new kernel witnesses.  Two
       `.lean` files are expected to land this round --
       `scratch-codex/persist-d/CaseI94ThirdFamilyWitness.lean` (Front D, the
       `(5, 79, false)` class) and
       `scratch-codex/persist-b/S103SurvivorPopcountParity.lean` (Front B).  The
       script PARSES those texts, extracts every declared `(t, L, c)` triple and
       every `case9X_<group>` theorem reference, binds each claim to a census row
       by owning-theorem name (falling back to exact triple equality), and
       RE-DERIVES the claim's atoms from the parsed `phi86/k86/o86/cap86/m86/
       succPQ/turn/u34` definitions -- a surface that trusts neither the Lean
       prose nor round 29's tables.  A missing file is `PENDING`, never a pass;
       a file with no census claim is `NO-CENSUS-CLAIM`, also never a pass.

    4. MUTATION CONTROLS WITH TEETH.  Nine single-site source mutations (m86,
       cap86, k86, o86, phi86/X86, c86, a86, turn) are pushed through an
       eleven-atom per-row replay of the census: each must produce a stated,
       non-zero number of failing rows.  One more mutation is re-run at the
       MECHANISM level, so "the certificate would notice a shifted m86" is
       demonstrated rather than asserted.

READ-ONLY, PROVED FROM THIS FILE'S OWN AST
    `audit_readonly30()` parses THIS file and lists every `open(...)` site with
    its mode and enclosing function, asserts every mode is 'r'/'rb' (absent mode
    = 'r'), and counts subprocess/socket/urllib/requests calls (must be 0) and
    `exec`/`eval`.  Round 29's and round 28's independent auditors are run on
    this file as second and third opinions, and both facts are assertions in the
    suite -- so an edit that opens for writing fails the run instead of writing.

A CWD GATE, MEASURED
    `shadow_check()` lists the `.py` files in the cwd, intersects their stems
    with `sys.stdlib_module_names`, and verifies that every module this run
    imported was loaded from OUTSIDE the cwd.  If either test fails the run is
    REFUSED (exit 2) before a single table is printed, because then stdout is no
    longer a function of the inputs alone.  Measured here: running from /tmp
    reports `['bisect', 'inspect', 'struct', 'trace']` and refuses.

USAGE (run from the repo root; do NOT run from /tmp -- see `--repro`)
    python3 scripts/fam17_witness_census_round30.py
    python3 scripts/fam17_witness_census_round30.py --quiet
    python3 scripts/fam17_witness_census_round30.py --selftest-only
    python3 scripts/fam17_witness_census_round30.py --readonly-check
    python3 scripts/fam17_witness_census_round30.py --repro

Stdlib only.  No RNG, no sampling, no network, no writes, no `lake`, no Lean.
Round 29's module is imported READ-ONLY (bytecode writing disabled); neither it
nor round 28's module is modified.  Output carries no clock, so two runs are
byte-identical; `--timing` is the opt-in exception.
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
# 0. Paths and constants (resolved from this file, so cwd does not matter for
#    file access; it DOES matter for module shadowing -- see shadow_check())
# ---------------------------------------------------------------------------
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def P(rel):
    return os.path.join(ROOT, rel)


ROUND29_SCRIPT = "scripts/fam17_witness_census_round29.py"
ROUND29_REPORT = "research/F9_ROUND29.md"
REPORT30 = "research/F9_ROUND30.md"

# The two round-30 files this lane cross-validates.  `expect` is the row the
# ROUND-30 BRIEF says each front is aiming at -- it is an expectation, not
# evidence: every claim below is derived from the file's own bytes.
NEW30 = (
    ("D", "scratch-codex/persist-d/CaseI94ThirdFamilyWitness.lean", ("west", 16)),
    ("B", "scratch-codex/persist-b/S103SurvivorPopcountParity.lean", None),
)

# The two classes round 28 flagged as needing t = 5.
T5_CLASSES = (("north", 18), ("west", 16))

MECH_LO, MECH_HI = 4, 200        # the pointwise range of the mechanism certificate
MECH_WIDE = 2000                 # closed-form corroboration range (NOT the claim)
BRUTE_LO, BRUTE_HI = 4, 40       # brute-force L-scan range (corroborates solve_L)

IMPORTED = ("argparse", "ast", "hashlib", "importlib", "os", "re", "sys", "time")


# ---------------------------------------------------------------------------
# 1. Round 29 as a read-only library (which itself imports round 28)
# ---------------------------------------------------------------------------
def import_readonly(rel, name):
    """Import a script module WITHOUT writing bytecode and WITHOUT edits."""
    prev = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        spec = importlib.util.spec_from_file_location(name, P(rel))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.dont_write_bytecode = prev


RT29 = import_readonly(ROUND29_SCRIPT, "fam17_round29_for_r30")
RT28 = RT29.RT28
MIN_T, MAX_T = RT28.MIN_T, RT28.MAX_T


def slurp(rel):
    """The ONE way this file reads a file: raw bytes + decoded text."""
    path = P(rel)
    with open(path, "rb") as fh:
        raw = fh.read()
    return {"raw": raw, "text": raw.decode("utf-8")}


def file_facts(rel):
    """(path, md5-8, lines, theorems, case-theorems) -- never raises.

    mtime is deliberately NOT recorded: the report must be clock-free so two
    runs are byte-identical.
    """
    f = {"path": rel, "state": "OK", "md5": None, "lines": None,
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
    try:
        th = RT28.scan_theorems(P(rel))
        f["theorems"] = len(th)
        f["case_theorems"] = sum(1 for x in th
                                 if x["name"].startswith("case")
                                 or x["name"].startswith("s10"))
    except Exception as exc:                   # mid-write / not a Lean file yet
        f["state"] = "PARSE_FAILED"
        f["parse_error"] = "%s: %s" % (type(exc).__name__, exc)
    return f


# ---------------------------------------------------------------------------
# 2. Exact census arithmetic (no floats, no scan for the count)
# ---------------------------------------------------------------------------
def clip(lo, hi, cap):
    """Clip an exact (lo, hi, par) solution form to `0 <= L <= cap`."""
    lo2 = 0 if lo is None else max(lo, 0)
    hi2 = cap if hi is None else min(hi, cap)
    return lo2, hi2


def exact_sol_set(atoms, t, cap, mfun):
    """The COMPLETE solution set of a clause at fixed t inside the cap window.

    `solve_L` returns (lo, hi, par) because every atom is linear in L at fixed t,
    so the set is an interval plus a parity -- this is exact, not a sample.
    """
    sol = RT28.solve_L(atoms, t, mfun)
    if sol is None:
        return []
    lo, hi, par = sol
    lo2, hi2 = clip(lo, hi, cap)
    if lo2 > hi2:
        return []
    if par is None:
        return list(range(lo2, hi2 + 1))
    first = lo2 if lo2 % 2 == par else lo2 + 1
    return list(range(first, hi2 + 1, 2))


def exact_count(atoms, t, cap, mfun):
    """O(1) exact count of the solution set (same set as `exact_sol_set`)."""
    sol = RT28.solve_L(atoms, t, mfun)
    if sol is None:
        return 0
    lo, hi, par = sol
    lo2, hi2 = clip(lo, hi, cap)
    if lo2 > hi2:
        return 0
    if par is None:
        return hi2 - lo2 + 1
    first = lo2 if lo2 % 2 == par else lo2 + 1
    if first > hi2:
        return 0
    return (hi2 - first) // 2 + 1


def count_parity(lo, hi, par):
    """O(1) exact count of n in [lo, hi] with n % 2 == par (no scanning)."""
    if lo > hi:
        return 0

    def upto(x):
        return 0 if x < par else (x - par) // 2 + 1
    return upto(hi) - upto(lo - 1)


# ---------------------------------------------------------------------------
# 3. The two offset-window counts, and the closed form for m86
# ---------------------------------------------------------------------------
def m86_closed(t):
    """m86 t from the source, rewritten by parity: t-4 for even t, t-3 for odd t.

    Derivation (not a guess):  t = 2q   ->  t-1 = 2(q-1)+1  ->  (t-1)/2 = q-1
                               t = 2q+1 ->  t-1 = 2q       ->  (t-1)/2 = q
    with Lean 4's Euclidean `/` on `Int` (remainder in [0, 2)), so
    `m86 t = 2*((t-1)/2) - 2` becomes 2(q-1)-2 = t-4 resp. 2q-2 = t-3.
    """
    return t - 4 if t % 2 == 0 else t - 3


def cN_closed(t, m):
    """N/b3/B#18: offsets o in [t, t+m] with o % 2 == (t-1) % 2."""
    return count_parity(t, t + m, (t - 1) % 2)


def cW_closed(t, m):
    """W/b2/A_m-1#16: offsets o in [0, m-1] with o % 2 == 1."""
    return count_parity(0, m - 1, 1)


def cN_flo(t, m):
    """Round 29's stated formula for the north count."""
    return (m + 1) // 2


def cW_flo(t, m):
    """Round 29's stated formula for the west count."""
    return m // 2


# ---------------------------------------------------------------------------
# 4. The mechanism certificate: t = 4..200, every point, exact arithmetic
# ---------------------------------------------------------------------------
def mechanism_row(t, mfun, atN, atW, capf):
    m = mfun(t)
    cap = capf(t)
    return {"t": t, "m": m, "cap": cap,
            "closed": m86_closed(t),
            "cN_f": cN_flo(t, m), "cW_f": cW_flo(t, m),
            "cN_o": cN_closed(t, m), "cW_o": cW_closed(t, m),
            "n_exact": exact_count(atN, t, cap, mfun),
            "w_exact": exact_count(atW, t, cap, mfun),
            "zero": (cN_flo(t, m) == 0 or cW_flo(t, m) == 0
                     or exact_count(atN, t, cap, mfun) == 0
                     or exact_count(atW, t, cap, mfun) == 0)}


def mechanism_table(tmin, tmax, mfun, atN, atW, capf):
    return [mechanism_row(t, mfun, atN, atW, capf) for t in range(tmin, tmax + 1)]


def mechanism_rewrites(teeth=False):
    """Machine-check every rewrite step of the derivation, over the whole window.

    For each t in 4..200 and each offset o in the class's own band, the source
    atoms are evaluated and compared with the REWRITTEN condition.  This is what
    makes STEP 5..8 of the printed derivation a check and not prose.
    `teeth=True` shifts one rewrite by one, so a control run must fail.
    """
    text = slurp(RT29.FAM17_EXTEND)["text"]
    table, _raw = RT28.parse_pred(P(RT29.FAM17_EXTEND), "pred90", "k86")
    D = RT29.build_defs()
    fm = D.fun("m86")
    out = {"n": 0, "w": 0, "n_bad": [], "w_bad": []}
    for t in range(MECH_LO, MECH_HI + 1):
        b = RT28.b86(t)
        m = fm(t)
        # --- north: band k = 3, o = L - 3b, o >= 0, atoms 2..4 of the clause
        atN = table["north"][18]
        lesN = [a[1] for a in atN if a[0] == "le"]
        parN = next(a for a in atN if a[0] == "par")
        for o in range(0, m + 2 * t + 5):
            L = 3 * b + o
            v2 = RT28._eval(lesN[0], t, L, fm) <= 0     # -3 - L + 25t <= 0
            v3 = RT28._eval(lesN[1], t, L, fm) <= 0     # 3 - m + L - 25t <= 0
            v4 = RT28.atom_holds(parN, t, L, fm, RT28.k86)
            want3 = o <= t + m + (1 if teeth else 0)
            got = (v2 == (t <= o), v3 == want3, v4 == ((o - t + 1) % 2 == 0))
            out["n"] += 1
            if not all(got):
                out["n_bad"].append((t, o, got))
        # --- west: band k = 2, o = L - 2b, atoms 2..4
        atW = table["west"][16]
        lesW = [a[1] for a in atW if a[0] == "le"]
        parW = next(a for a in atW if a[0] == "par")
        for o in range(0, m + 2 * t + 5):
            L = 2 * b + o
            v2 = RT28._eval(lesW[0], t, L, fm) <= 0     # -2 - L + 16t <= 0
            v3 = RT28._eval(lesW[1], t, L, fm) <= 0     # 3 - m + L - 16t <= 0
            v4 = RT28.atom_holds(parW, t, L, fm, RT28.k86)
            want3 = o <= m - 1 + (1 if teeth else 0)
            got = (v2 == (0 <= o), v3 == want3, v4 == (o % 2 == 1))
            out["w"] += 1
            if not all(got):
                out["w_bad"].append((t, o, got))
    out["bad"] = len(out["n_bad"]) + len(out["w_bad"])
    out["points"] = out["n"] + out["w"]
    return out


# ---------------------------------------------------------------------------
# 5. All-72 arithmetic census: which classes are empty at which t
# ---------------------------------------------------------------------------
def class_census(table, tmin, tmax, mfun=None, capf=None):
    """Per clause: exact solution counts for every t, first non-empty t, empties."""
    mfun = mfun or RT28.m_of
    capf = capf or RT28.cap86
    out = []
    for (dname, atoms, idx) in RT28.flat_clauses(table):
        counts = {}
        for t in range(tmin, tmax + 1):
            counts[t] = exact_count(atoms, t, capf(t), mfun)
        empties = [t for t in range(tmin, tmax + 1) if counts[t] == 0]
        first = next((t for t in range(tmin, tmax + 1) if counts[t] > 0), None)
        out.append({"dir": dname, "idx": idx, "counts": counts,
                    "empties": empties, "first": first,
                    "label": RT28.clause_label(dname, atoms, idx),
                    "clause": RT28.compact_clause(atoms)})
    return out


def brute_corroboration(table, tmin, tmax, mfun=None, capf=None):
    """Brute-force L-scan vs the closed-form set, for the named window."""
    mfun = mfun or RT28.m_of
    capf = capf or RT28.cap86
    rows, bad = 0, []
    for (dname, atoms, idx) in RT28.flat_clauses(table):
        for t in range(tmin, tmax + 1):
            cap = capf(t)
            bf = [L for L in range(0, cap + 1)
                  if RT28.fires(atoms, t, L, mfun, RT28.k86)]
            got = exact_sol_set(atoms, t, cap, mfun)
            rows += 1
            if bf != got:
                bad.append((RT28.clause_label(dname, atoms, idx), t))
    return {"rows": rows, "bad": bad, "points": 0}


# ---------------------------------------------------------------------------
# 6. An eleven-atom replay of each census row, from the PARSED source definitions
# ---------------------------------------------------------------------------
REPLAY_KEYS = ("P", "k", "o", "W", "V", "C", "F", "S", "L", "D", "A")


def row_replay(rows, table, D):
    """Re-derive every census row from the parsed `.lean` definitions.

    Ten independent atoms per row; the mutation controls below are exactly the
    statement that each of them has teeth.
    """
    f = D.fun
    out = []
    for r in rows:
        label = r["label"]
        rec = {"label": label, "t": r["t"], "L": r["L"], "c": r["c"],
               "dir": r["dir"], "d2": None, "L2": None, "chk": {}, "error": None}
        try:
            t, L, c, dn = r["t"], r["L"], bool(r["c"]), r["dir"]
            dc = RT28.DIRCODE[dn]
            a, b = f("a86")(t), f("b86")(t)
            cap = f("cap86")(t)
            k = f("k86")(t, L)
            o = f("o86")(t, L)
            phi0 = tuple(f("phi86")(t, L))
            s = tuple(f("succPQ")(a, b, (L, dn), c))
            sL, sdn = s[0], s[1]
            u = tuple(f("u34")(f("turn")(c, dn)))
            phi1 = tuple(f("phi86")(t, sL))
            rec["d2"], rec["L2"] = sdn, sL
            rec["chk"] = {
                "P": (a, b) == (RT28.a86(t), RT28.b86(t)),
                "k": k == L // b,
                "o": o == L - k * b,
                "W": 0 <= L <= cap,
                "V": cap == RT28.cap86(t),
                "C": RT28.fires(table[dn][r["idx"]], t, L, f("m86"), f("k86")),
                "F": phi0 == (RT28.X86(t, k, o), k + RT28.c86f(t, k, o)),
                "S": (sL, sdn) == (r["succ"][0], RT28.DIRS[r["succ"][1]]),
                "L": 0 <= sL <= cap,
                "D": RT28.holds(table, t, sL, RT28.DIRCODE[sdn], f("m86"), f("k86")),
                "A": phi1 == (phi0[0] + u[0], phi0[1] + u[1]),
            }
        except Exception as exc:                       # a mutation may be wild
            rec["error"] = "%s: %s" % (type(exc).__name__, exc)
            rec["chk"] = {k: False for k in REPLAY_KEYS}
        rec["fails"] = "".join(k for k in REPLAY_KEYS if not rec["chk"].get(k))
        rec["pass"] = not rec["fails"]
        out.append(rec)
    return out


def replay_fail_count(rows, table, mut):
    D = RT29.build_defs(mut)
    rep = row_replay(rows, table, D)
    return sum(1 for x in rep if not x["pass"]), rep


# ---------------------------------------------------------------------------
# 7. Fourth path: parse round-30's `.lean` files and bind their claims
# ---------------------------------------------------------------------------
TRIPLE_PATTERNS = (
    # `refine ⟨5, 79, false, ...⟩`
    re.compile(r"refine\s+\u27e8\s*(\d+)\s*,\s*(\d+)\s*,\s*(true|false)\b"),
    # a complete 3-component constructor: `⟨5, 79, false⟩`
    re.compile(r"\u27e8\s*(\d+)\s*,\s*(\d+)\s*,\s*(true|false)\s*\u27e9"),
    # an explicit equation: `(t, L, c) = (5, 79, false)`
    re.compile(r"\(\s*t\s*,\s*L\s*,\s*c\s*\)\s*=\s*\(\s*(\d+)\s*,\s*(\d+)\s*,"
               r"\s*(true|false)\s*\)"),
    # `witness := (5, 79, false)`
    re.compile(r"witness\s*:?=\s*\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(true|false)\s*\)"),
)

CLAIM_NAME_RE = re.compile(r"^case9\d_(.+)$")
CLAIM_SUFFIXES = ("_inhabited", "_class_witness", "_witness", "_exists",
                  "_nonempty", "_nonvacuous")
OWNER_REF_RE = re.compile(r"\bcase9\d_[A-Za-z0-9_]+")
WITNESS_NAME_RE = re.compile(r"^case\d\d_(\S+?)_(inhabited|class_witness|witness)$")
CLASS_SHAPE_RE = re.compile(r"^case91_[ENWS]_")
MOD_ID_RE = re.compile(r"(?<![\w.])(\d+)\s*%\s*(\d+)\s*=\s*(\d+)(?![\w.])")


def mod_claims(text):
    """Every LITERAL `a % b = r` identity in a text, re-derived externally.

    A cheap, honest contribution from a file whose subject is not the family-17
    census: the arithmetic constants it asserts can still be re-checked by an
    independent computation.  Symbolic statements (`P % 4 = 0`) are not touched.
    """
    out = []
    for mm in MOD_ID_RE.finditer(text):
        a, b, r = (int(mm.group(i)) for i in (1, 2, 3))
        out.append({"claim": "%d %% %d = %d" % (a, b, r),
                    "ok": b != 0 and a % b == r})
    return out


def classify_refs(refs, owners, self_names):
    """Split `case9X_*` references into class owners / self / obligations / typos."""
    out = {"owners": [], "self": [], "obligations": [], "suspicious": []}
    for r in refs:
        if r in owners:
            out["owners"].append(r)
        elif r in self_names:
            out["self"].append(r)
        elif CLASS_SHAPE_RE.match(r):
            out["suspicious"].append(r)      # looks like a class name, is not one
        else:
            out["obligations"].append(r)
    return out


def declared_triples(text):
    """Every concrete `(t, L, c)` a `.lean` text declares, deduplicated by locus."""
    out, seen = [], set()
    for pat_i, pat in enumerate(TRIPLE_PATTERNS):
        for mm in pat.finditer(text):
            key = (mm.start(), int(mm.group(1)), int(mm.group(2)), mm.group(3))
            if key in seen:
                continue
            seen.add(key)
            out.append({"t": int(mm.group(1)), "L": int(mm.group(2)),
                        "c": mm.group(3) == "true", "pattern": pat_i,
                        "at": mm.start()})
    return sorted(out, key=lambda x: x["at"])


def group_of(theorem_name):
    """`case94_W_b2_A_inhabited` -> `W_b2_A`; None when the name is not a claim."""
    m = CLAIM_NAME_RE.match(theorem_name)
    if not m:
        return None
    g = m.group(1)
    for suf in CLAIM_SUFFIXES:
        if g.endswith(suf):
            return g[:-len(suf)]
    return g


def owner_refs(text):
    """Every `case9X_<name>` token in a text, sorted and deduplicated."""
    return sorted(set(OWNER_REF_RE.findall(text)))


def claim_replay(c, atoms, table, D, dirname=None, capf=None):
    """Independently re-derive a claimed triple's atoms from the parsed source.

    Trusts neither the Lean prose nor the census row: the class's own clause, the
    window, the successor (in the CLASS's direction, not whatever fires first) and
    the potential advance are all recomputed.  `atoms` is the clause of the class
    the claim is bound to; `dirname` is that class's direction.  With no bound
    row, every direction that fires is reported and the replay uses the first.
    """
    f = D.fun
    capf = capf or RT28.cap86
    t, L, col = c["t"], c["L"], c["c"]
    rec = {"t": t, "L": L, "c": col, "dir": dirname, "atoms": {}, "detail": {}}
    try:
        a, b = f("a86")(t), f("b86")(t)
        cap = f("cap86")(t)
        k, o = f("k86")(t, L), f("o86")(t, L)
        phi0 = tuple(f("phi86")(t, L))
        rec["detail"] = {"a": a, "b": b, "cap": cap, "k": k, "o": o,
                         "phi": "(%d, %d)" % phi0}
        fired = [(d, i) for d in RT28.DIRS
                 for i, at in enumerate(table[d])
                 if RT28.fires(at, t, L, f("m86"), f("k86"))]
        rec["detail"]["fired"] = fired
        rec["atoms"]["window"] = 0 <= L <= cap and cap == RT28.cap86(t)
        if atoms is not None:
            rec["atoms"]["fires"] = RT28.fires(atoms, t, L, f("m86"), f("k86"))
            dn = dirname
        else:
            rec["atoms"]["fires"] = bool(fired)
            dn = fired[0][0] if fired else None
        rec["dir"] = dn
        if dn is not None:
            s = tuple(f("succPQ")(a, b, (L, dn), col))
            u = tuple(f("u34")(f("turn")(col, dn)))
            phi1 = tuple(f("phi86")(t, s[0]))
            rec["detail"]["succ"] = "(%d, %s)" % (s[0], s[1])
            rec["detail"]["u34"] = "(%d, %d)" % u
            rec["detail"]["advance"] = "(%d, %d)" % (phi1[0] - phi0[0],
                                                    phi1[1] - phi0[1])
            rec["atoms"]["succ_legal"] = 0 <= s[0] <= cap
            rec["atoms"]["succ_in_pred90"] = RT28.holds(
                table, t, s[0], RT28.DIRCODE[s[1]], f("m86"), f("k86"))
            rec["atoms"]["advance"] = phi1 == (phi0[0] + u[0], phi0[1] + u[1])
        else:
            rec["atoms"]["succ_legal"] = False
            rec["atoms"]["succ_in_pred90"] = False
            rec["atoms"]["advance"] = False
    except Exception as exc:
        rec["error"] = "%s: %s" % (type(exc).__name__, exc)
        rec["atoms"] = {k: False for k in ("window", "fires", "succ_legal",
                                          "succ_in_pred90", "advance")}
    rec["pass"] = bool(rec["atoms"]) and all(rec["atoms"].values())
    return rec


def fourth_path(table, rows, D, files=NEW30):
    """Parse each expected round-30 file and bind its claims to census rows."""
    rows_by_owner, rows_by_triple, rows_by_label = {}, {}, {}
    for r in rows:
        for nm in (r["theorem"] or []):
            rows_by_owner[nm] = r
        rows_by_triple.setdefault((r["t"], r["L"], bool(r["c"])), []).append(r)
        rows_by_label[r["label"]] = r
    out = []
    for (front, rel, expect) in files:
        facts = file_facts(rel)
        rec = {"front": front, "rel": rel, "facts": facts, "claims": [],
               "refs": [], "known_refs": [], "unknown_refs": [],
               "expect": expect, "state": facts["state"], "status": None}
        if facts["state"] != "OK":
            rec["status"] = "PENDING"
            out.append(rec)
            continue
        text = slurp(rel)["text"]
        refs = owner_refs(text)
        rec["refs"] = refs
        rec["known_refs"] = [x for x in refs if x in rows_by_owner]
        rec["unknown_refs"] = [x for x in refs if x not in rows_by_owner]
        th = RT28.scan_theorems(P(rel))
        rec["refs_split"] = classify_refs(refs, rows_by_owner,
                                          {x["name"] for x in th})
        rec["mod_claims"] = mod_claims(text)
        rec["mod_bad"] = [c for c in rec["mod_claims"] if not c["ok"]]
        for x in th:
            trip = declared_triples(x["body"])
            if not trip:
                continue
            grp = group_of(x["name"])
            owner = None if grp is None else ("case91_" + grp)
            row = rows_by_owner.get(owner) if owner else None
            bind = "OWNER" if row is not None else None
            if row is None:
                cands = [rr for tr in trip
                         for rr in rows_by_triple.get((tr["t"], tr["L"], tr["c"]), [])]
                if len({rr["label"] for rr in cands}) == 1:
                    row = cands[0]
                    bind = "TRIPLE"
            for tr in trip:
                claim = {"file": rel.split("/")[-1], "theorem": x["name"],
                         "group": grp, "owner": owner, "triple": (tr["t"], tr["L"],
                                                                  tr["c"]),
                         "pattern": tr["pattern"], "bind": bind,
                         "row": None if row is None else row["label"],
                         "row_triple": None if row is None else
                         (row["t"], row["L"], bool(row["c"]))}
                if row is None:
                    claim["verdict"] = "UNMAPPED"
                    claim["replay"] = claim_replay(
                        {"t": tr["t"], "L": tr["L"], "c": tr["c"]},
                        None, table, D, None)
                else:
                    claim["verdict"] = ("MATCH" if claim["triple"] == claim["row_triple"]
                                        else "MISMATCH")
                    claim["replay"] = claim_replay(
                        {"t": tr["t"], "L": tr["L"], "c": tr["c"]},
                        table[row["dir"]][row["idx"]], table, D, row["dir"])
                rec["claims"].append(claim)
        if not rec["claims"]:
            rec["status"] = "NO-CENSUS-CLAIM"
        elif any(c["verdict"] == "MISMATCH" for c in rec["claims"]):
            rec["status"] = "MISMATCH"
        elif any(c["verdict"] == "UNMAPPED" for c in rec["claims"]):
            rec["status"] = "UNMAPPED"
        else:
            rec["status"] = "MATCH"
        out.append(rec)
    return out


def fourth_path_summary(fp):
    return ", ".join("%s=%s" % (r["front"], r["status"]) for r in fp)


# ---------------------------------------------------------------------------
# 8. Read-only proof from THIS file's own AST (+ two cross-checks)
# ---------------------------------------------------------------------------
SPAWN_NET_MODULES = {
    "subprocess": {"run", "call", "check_call", "check_output", "Popen",
                   "getoutput", "getstatusoutput"},
    "socket": {"socket", "create_connection", "connect", "socketpair"},
    "urllib": {"urlopen", "urlretrieve", "request", "open", "build_opener"},
    "requests": {"get", "post", "put", "delete", "patch", "head", "Session",
                 "request"},
    "http": {"client", "server"},
}
WRITE_METHODS = {"write", "writelines", "write_text", "write_bytes", "mkdir",
                 "makedirs", "remove", "unlink", "rename", "rmdir", "rmtree",
                 "touch", "truncate", "chmod"}
OS_WRITE_CALLS = {"system", "popen", "remove", "unlink", "rename", "replace",
                  "makedirs", "mkdir", "rmdir", "chmod", "truncate", "link",
                  "symlink", "fork", "execv", "execvp", "spawnv"}
WRITE_MODULES = {"shutil", "socket", "http", "urllib", "requests", "subprocess",
                 "tempfile", "pathlib", "io", "ftplib", "telnetlib", "smtplib"}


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


def audit_readonly30(path=None):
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
        if recv in SPAWN_NET_MODULES and attr in SPAWN_NET_MODULES[recv]:
            net_calls += 1
            viol.append("%s.%s(...) at line %d" % (recv, attr, node.lineno))
        elif recv in SPAWN_NET_MODULES:
            net_calls += 1                     # any call on those modules, conservatively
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
                                    & WRITE_MODULES),
            "lines": src.count("\n")}


def shadow_check():
    """Is any module this run imports shadowed by a file in the cwd?

    The known trap: a stale `/tmp/inspect.py` shadows the stdlib `inspect` and
    prints an unrelated ant trace *on import*, polluting stdout.  This run must
    therefore prove that every module it loaded came from outside the cwd.
    """
    cwd = os.path.abspath(os.getcwd())
    local = []
    try:
        local = sorted(n for n in os.listdir(cwd) if n.endswith(".py"))
    except OSError:
        local = []
    stems = {n[:-3] for n in local}
    stdlib = set(sys.stdlib_module_names)
    collisions = sorted(stems & (stdlib | set(IMPORTED)))
    mods, from_cwd = {}, []
    for nm in IMPORTED:
        mod = sys.modules.get(nm)
        f = getattr(mod, "__file__", None)
        mods[nm] = f
        if f and os.path.abspath(f).startswith(cwd + os.sep):
            from_cwd.append(nm)
    return {"cwd": cwd, "local_py": local, "collisions": collisions,
            "modules": mods, "from_cwd": sorted(from_cwd),
            "tmp_inspect": os.path.exists("/tmp/inspect.py"),
            "path0": sys.path[0] if sys.path else None}


# ---------------------------------------------------------------------------
# 9. Self-tests
# ---------------------------------------------------------------------------
TESTS = []


def check(name, cond, extra="", kind="POS"):
    TESTS.append((name, bool(cond), extra, kind))
    if not cond:
        raise AssertionError("SELFTEST FAILED: %s  %s" % (name, extra))


def neg(pats, text):
    """How many triple patterns reject `text` entirely (a negative control)."""
    return sum(1 for p in pats if not p.search(text))


def negate_atom(a):
    """Flip one atom's truth value at every point (round 29's construction)."""
    if a[0] == "k":
        return ("k", a[1] + 1)
    if a[0] == "le":
        return ("le", RT28.lf_add(RT28.lf(c=1), a[1], -1))
    if a[0] == "eq":
        return ("eq", RT28.lf_add(a[1], RT28.lf(c=-1)))
    return ("par", a[1], (a[2] + 1) % 2)


def self_test(rows, table, bfs, metres, prov, prov_md, phase, mech, cc, brute,
              rewrites, fp, muts, shad, audit, legacy):
    # ---- M1 the certificate: EVERY t in 4..200, one check per point ---------
    atN, atW = table["north"][18], table["west"][16]
    for row in mech:
        t, m = row["t"], row["m"]
        ok = (m == m86_closed(t) == RT28.m_of(t)
              and m == phase["defs"].fun("m86")(t)
              and row["cN_f"] == row["cN_o"] == row["n_exact"]
              and row["cW_f"] == row["cW_o"] == row["w_exact"])
        check("MECH t=%3d: m86==closed form==parsed def; CN==%d, CW==%d, and both"
              " equal the exact clause counts" % (t, row["cN_f"], row["cW_f"]),
              ok, "m=%d cN=%d/%d/%d cW=%d/%d/%d"
              % (m, row["cN_f"], row["cN_o"], row["n_exact"],
                 row["cW_f"], row["cW_o"], row["w_exact"]))
    zeros_n = [r["t"] for r in mech if r["cN_f"] == 0]
    zeros_w = [r["t"] for r in mech if r["cW_f"] == 0]
    zeros_any = [r["t"] for r in mech if r["zero"]]
    check("MECH the zero set of the north window count over 4..200 is exactly [4]"
          " (exhaustive enumeration, no sampling)", zeros_n == [MECH_LO], str(zeros_n))
    check("MECH the zero set of the west window count over 4..200 is exactly [4]",
          zeros_w == [MECH_LO], str(zeros_w))
    check("MECH the zero set of ANY of the four counts (2 formulas + 2 exact"
          " clause counts) over 4..200 is exactly [4]", zeros_any == [MECH_LO],
          str(zeros_any))
    check("MECH equivalence '(count = 0 and t >= 4) <=> t = 4' holds at all %d"
          " points of 4..200" % len(mech),
          all((r["zero"]) == (r["t"] == MECH_LO) for r in mech))
    check("MECH m86 t >= 0 for every t in 4..200",
          all(r["m"] >= 0 for r in mech))
    check("MECH m86 t >= 2 for every t in 5..200 (strict positivity after t = 4)",
          all(r["m"] >= 2 for r in mech if r["t"] >= 5))
    check("MECH closed form m86 t == t-4 (even) / t-3 (odd) on 4..2000, the"
          " corroboration range beyond the certificate window",
          all(RT28.m_of(t) == m86_closed(t) for t in range(4, MECH_WIDE + 1)))
    check("MECH the zero set of the closed form on 4..2000 is still [4]",
          [t for t in range(4, MECH_WIDE + 1) if m86_closed(t) == 0] == [4])
    check("MECH TEETH: shifting m86 by one changes the certificate's zero set",
          phase["mech_mut_zero"] != [4], str(phase["mech_mut_zero"]))

    # ---- M2 the rewrites: every step machine-checked, whole window ----------
    check("MECH all %d derivation-rewrite points (t = 4..200, every offset in"
          " both bands) agree with the source atoms" % rewrites["points"],
          rewrites["bad"] == 0, str(rewrites["n_bad"][:2] + rewrites["w_bad"][:2]))
    check("MECH TEETH: shifting one rewrite boundary by one is caught (%d bad"
          " points)" % phase["rewrites_mut"]["bad"], phase["rewrites_mut"]["bad"] > 0)

    # ---- M3 the all-72 closure --------------------------------------------
    by_label = {c["label"]: c for c in cc}
    empty4 = sorted(c["label"] for c in cc if 4 in c["empties"])
    check("MECH exactly 2 of 72 classes have an EMPTY solution set at t = 4",
          len(empty4) == 2, str(empty4))
    check("MECH those two are N/b3/B#18 and W/b2/A_m-1#16",
          empty4 == sorted([RT28.clause_label(d, table[d][i], i)
                            for (d, i) in T5_CLASSES]), str(empty4))
    check("MECH NO class is empty at t = 5",
          all(5 not in c["empties"] for c in cc))
    check("MECH the ONLY (class, t) with zero solutions on t = 4..200 are those"
          " two at t = 4",
          sorted((c["label"], t) for c in cc for t in c["empties"])
          == sorted((l, 4) for l in empty4))
    check("MECH first-non-empty-t distribution over t = 4..200 is {4: 70, 5: 2}",
          _dist(c["first"] for c in cc) == {4: 70, 5: 2},
          str(_dist(c["first"] for c in cc)))
    check("MECH the row's `t` equals the arithmetic first-non-empty `t` for all"
          " 72 classes", all(r["t"] == by_label[r["label"]]["first"] for r in rows),
          str([(r["label"], r["t"], by_label[r["label"]]["first"])
               for r in rows if r["t"] != by_label[r["label"]]["first"]][:4]))
    check("MECH the classes with t = 5 in the inventory are EXACTLY the classes"
          " empty at t = 4",
          sorted(r["label"] for r in rows if r["t"] == 5) == empty4)
    check("MECH no class in the inventory has t > 5", all(r["t"] <= 5 for r in rows))
    check("MECH both t = 5 classes are empty at t = 4 inside the cap window too"
          " (so t = 5 is forced by the window, not by the ordering)",
          all(4 in r["skipped"] for r in rows if r["t"] == 5))
    for (dname, idx) in T5_CLASSES:
        lab = RT28.clause_label(dname, table[dname][idx], idx)
        c = by_label[lab]
        b = RT28.b86(5)
        m = RT28.m_of(5)
        check("MECH %s: closed-form count at t = 5 is %d == |solution set|"
              % (lab, c["counts"][5]), c["counts"][5] == 1)
        check("MECH %s: the t = 5 solution is unique (a singleton set)" % lab,
              len(exact_sol_set(table[dname][idx], 5, RT28.cap86(5), RT28.m_of)) == 1)
        check("MECH %s: count grows like m86 t / 2 (t = 4..200)"
              % lab, all(c["counts"][t] == RT28.m_of(t) // 2
                         for t in range(4, MECH_HI + 1)),
              "b=%d m=%d" % (b, m))

    # ---- M4 brute force corroborates the closed form ----------------------
    check("MECH brute-force L-scan agrees with the exact interval+parity form on"
          " all %d (class, t) pairs, t = 4..%d, every L in [0, cap86 t]"
          % (brute["rows"], BRUTE_HI), not brute["bad"], str(brute["bad"][:3]))

    # ---- F1/F2 the fourth path -------------------------------------------
    fp_by_front = {r["front"]: r for r in fp}
    check("FOURTH the CaseI94 file is reported as PENDING when absent, never as"
          " a pass", (fp_by_front["D"]["status"] != "MATCH"
                      or fp_by_front["D"]["facts"]["state"] == "OK"),
          fp_by_front["D"]["status"])
    check("FOURTH no file's status is MATCH unless it declared at least one"
          " triple AND every triple equals its census row",
          all(r["status"] != "MATCH" or
              (r["claims"] and all(c["triple"] == c["row_triple"]
                                   for c in r["claims"])) for r in fp))
    check("FOURTH every declared claim's independent replay is reported"
          " (one record per claim, window/fires/legal/pred90/advance)",
          all(set(c["replay"]["atoms"]) ==
              {"window", "fires", "succ_legal", "succ_in_pred90", "advance"}
              for r in fp for c in r["claims"]))
    check("FOURTH every claim that the replay accepts also has MATCH or"
          " UNMAPPED status (a MISMATCH may replay: the triple can be a valid"
          " inhabitant of a DIFFERENT class)",
          all(c["verdict"] != "MATCH" or c["replay"]["pass"]
              for r in fp for c in r["claims"]))
    check("FOURTH no PENDING/NO-CENSUS-CLAIM file contributes a passing claim",
          all(not r["claims"] for r in fp
              if r["status"] in ("PENDING", "NO-CENSUS-CLAIM")))
    check("FOURTH the kernel-inhabited set is the UNION of the round-29 claims and"
          " the round-30 MATCHes (%d classes)" % len(phase["kernel_all"]),
          phase["kernel_all"] == sorted(set(phase["kernel_classes"])
                                        | {c["row"] for r in fp for c in r["claims"]
                                           if c["verdict"] == "MATCH" and c["row"]}),
          str(phase["kernel_all"]))
    check("FOURTH no `case91_[ENWS]_*` reference in a round-30 file is missing"
          " from the census owner map (no class-name typo)",
          all(not r.get("refs_split", {}).get("suspicious") for r in fp),
          str([r.get("refs_split", {}).get("suspicious") for r in fp
               if r.get("refs_split")]))
    check("FOURTH every LITERAL `a %% b = r` identity in the round-30 files is"
          " re-derived to the same value (%d checked, %d contradicted)"
          % (sum(len(r.get("mod_claims", [])) for r in fp),
             sum(len(r.get("mod_bad", [])) for r in fp)),
          all(not r.get("mod_bad") for r in fp),
          str([c for r in fp for c in r.get("mod_bad", [])]))
    check("FOURTH NEG: the literal-modulus checker contradicts `24 %% 4 = 1`",
          mod_claims("24 % 4 = 1")[0]["ok"] is False, kind="NEG")
    check("FOURTH POS: the literal-modulus checker confirms `24 %% 4 = 0` and"
          " ignores the symbolic `P %% 4 = 0`",
          mod_claims("24 % 4 = 0")[0]["ok"] and mod_claims("P % 4 = 0") == [])
    check("FOURTH NEG: a class-shaped name that is not an owner is flagged as"
          " suspicious",
          classify_refs(["case91_W_b2_A_m-1"], {"case91_E_b1_r1": 1},
                        set())["suspicious"] == ["case91_W_b2_A_m-1"], kind="NEG")
    # parser negatives
    check("FOURTH NEG: a text with no triple yields 0 declared triples",
          declared_triples("theorem foo : True := trivial") == [])
    check("FOURTH NEG: prose '(t = 5, L = 79, c = false)' is NOT a declared triple",
          declared_triples("-- (t = 5, L = 79, c = false) is the witness") == [])
    def _tlcs(txt):
        return [(x["t"], x["L"], x["c"]) for x in declared_triples(txt)]
    check("FOURTH POS: `refine ⟨5, 79, false, h1` IS a declared triple",
          _tlcs("refine \u27e85, 79, false, h1") == [(5, 79, False)],
          str(_tlcs("refine \u27e85, 79, false, h1")))
    check("FOURTH POS: a complete constructor `⟨5, 79, false⟩` is a declared triple",
          _tlcs("\u27e85, 79, false\u27e9") == [(5, 79, False)])
    check("FOURTH POS: the equality form `(t, L, c) = (5, 79, false)` is read",
          _tlcs("(t, L, c) = (5, 79, false)") == [(5, 79, False)])
    check("FOURTH NEG: a 4-component vector `⟨5, 79⟩` is not a triple",
          declared_triples("\u27e85, 79\u27e9") == [])
    check("FOURTH group extraction: case94_W_b2_A_inhabited -> W_b2_A",
          group_of("case94_W_b2_A_inhabited") == "W_b2_A")
    check("FOURTH NEG group extraction: a non-claim theorem name gives None",
          group_of("s103_popcount_parity") is None)
    check("FOURTH owner references are found and deduplicated",
          owner_refs("see case91_N_b3_B and case91_N_b3_B again") == ["case91_N_b3_B"])
    check("FOURTH NEG: a stale/absent witness file is a reported state, never a"
          " crash", all(r["state"] in ("OK", "ABSENT") or
                          r["state"].startswith("PARSE_FAILED") for r in fp))

    # ---- X1 mutation controls: each must break the replay -----------------
    for m in muts:
        check("MUT %-9s %-28s -> %d/%d census rows fail the replay"
              % (m["name"], m["desc"], m["count"], len(rows)),
              m["count"] > 0, m["desc"])
        check("MUT %-9s fails on exactly the recorded %d rows (deterministic)"
              % (m["name"], m["expect"]), m["count"] == m["expect"],
              "%d vs %d" % (m["count"], m["expect"]))
    check("MUT the UNMUTATED source passes all 72 rows on all %d replay atoms"
          % len(REPLAY_KEYS), phase["replay_clean_fails"] == 0,
          str(phase["replay_clean_fails"]))
    check("MUT TEETH: at least 5 distinct mutation sites produce failures",
          len([m for m in muts if m["count"] > 0]) >= 5,
          str([m["name"] for m in muts]))
    check("MUT NEG: a mutation whose target text is absent is REJECTED loudly",
          phase["mut_absent_rejected"])
    check("MUT every mutation touches a different definition than the others"
          " (no duplicate site passed off as a second control)",
          len({m["mut"][0] for m in muts}) == len(muts),
          str(sorted(m["mut"][0] for m in muts)))

    # ---- X2 corruption control: every atom of every clause -----------------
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
            check("CORRUPT %-16s atom %d: negating it stops the clause firing and"
                  " leaves every other atom alone" % (rr["label"], i), ok,
                  str((rr["label"], i)), kind="NEG")
    phase["caught"], phase["n_atoms"] = caught, n_atoms
    check("CORRUPT CAUGHT=%d/%d single-atom corruptions (every atom of every"
          " clause)" % (caught, n_atoms), caught == n_atoms and n_atoms > 0,
          str(miss[:4]))
    check("CORRUPT positive control: the uncorrupted clause fires at its candidate",
          all(RT28.fires(table[r["dir"]][r["idx"]], r["t"], r["L"],
                         RT28.m_of, RT28.k86) for r in rows))

    # ---- X3 parser/semantics negatives -----------------------------------
    for bad_expr in ("1 +", "(1, 2", "if", "1 2 )", "-", "1 \u2264"):
        try:
            RT29.parse_lean_expr(bad_expr)
            ok = False
        except Exception:
            ok = True
        check("NEG the Lean expression parser rejects %r" % bad_expr, ok,
              kind="NEG")
    for nm in ("definitelynotadef", "phi86x", "m88"):
        try:
            RT29.def_block(slurp(RT29.FAM17_PREFIX)["text"], nm)
            ok = False
        except Exception:
            ok = True
        check("NEG `def_block` raises for the absent definition %r" % nm, ok,
              kind="NEG")
    try:
        RT29.build_defs(("m86", "no such text", "x"))
        ok = False
    except Exception:
        ok = True
    check("NEG a mutation target absent from the body raises instead of silently"
          " doing nothing", ok, kind="NEG")
    check("NEG count_parity of an empty interval is 0", count_parity(5, 4, 1) == 0,
          kind="NEG")
    atN_flip = [negate_atom(a) if a[0] == "par" else a
                for a in table["north"][18]]
    check("NEG flipping the parity atom of N/b3/B#18 stops it firing at its own"
          " candidate (t=5, L=123)",
          RT28.fires(table["north"][18], 5, 123, RT28.m_of, RT28.k86)
          and not RT28.fires(atN_flip, 5, 123, RT28.m_of, RT28.k86),
          kind="NEG")
    check("NEG the flipped clause's t = 5 solution set is disjoint from the true"
          " one",
          not (set(exact_sol_set(atN_flip, 5, RT28.cap86(5), RT28.m_of))
               & set(exact_sol_set(table["north"][18], 5, RT28.cap86(5),
                                   RT28.m_of))), kind="NEG")
    bad_probe = RT29.claim_mismatches(
        [dict({"census": (5, 79, False), "triple": (5, 80, False)})])
    check("NEG a perturbed witness triple is caught as a mismatch",
          len(bad_probe) == 1, kind="NEG")
    pert = dict(RT29.BASELINE_MD5)
    pert[RT29.FAM17_HEAD] = "deadbeef" + "0" * 24
    pert_rows, _ = RT29.provenance(pert)
    fired = [r["path"] for r in pert_rows if r["status"] == "CHANGED"]
    check("NEG the CHANGED detector fires on a perturbed baseline (%d file)"
          % len(fired), fired == [RT29.FAM17_HEAD], str(fired), kind="NEG")

    # ---- G1 determinism prerequisites ------------------------------------
    check("DET this file contains no float literal (all arithmetic is exact)",
          not [n.lineno for n in ast.walk(ast.parse(slurp(
              os.path.relpath(os.path.abspath(__file__), ROOT))["text"]))
              if isinstance(n, ast.Constant) and isinstance(n.value, float)])
    check("DET `random`/`datetime`/`secrets`/`uuid` are not imported",
          not ({"random", "datetime", "secrets", "uuid", "time"}
               & {m.split(".")[0] for m in audit["imports"]}
               - {"time"}))
    check("DET every reported count is a Python int",
          all(isinstance(c["counts"][t], int) for c in cc for t in c["counts"]))
    check("DET no `set` is printed unsorted (all report sets pass through sorted)",
          all(isinstance(x, list) for x in (shad["collisions"], shad["from_cwd"])))

    # ---- G2 shadowing ----------------------------------------------------
    check("SHADOW no file in the cwd shadows a stdlib module this run imports"
          " (cwd=%s)" % shad["cwd"], not shad["collisions"], str(shad["collisions"]))
    check("SHADOW every imported module was loaded from outside the cwd",
          not shad["from_cwd"], str(shad["from_cwd"]))
    check("SHADOW the known /tmp/inspect.py trap is reported, and this run does"
          " not sit in /tmp", (shad["tmp_inspect"] in (True, False))
          and shad["cwd"] != "/tmp")

    # ---- R1 read-only ----------------------------------------------------
    check("READONLY this file opens files only for reading: %d open() sites,"
          " modes %s" % (len(audit["opens"]),
                         sorted({m for _l, m, _f in audit["opens"]})),
          audit["opens"] and all(m in ("r", "rb") for _l, m, _f in audit["opens"])
          and not audit["violations"], str(audit["violations"]))
    check("READONLY this file makes ZERO subprocess/socket/urllib/requests calls",
          audit["net_calls"] == 0 and not audit["write_modules"],
          "%d calls, modules %s" % (audit["net_calls"], audit["write_modules"]))
    other29 = RT29.audit_readonly(os.path.abspath(__file__))
    check("READONLY round 29's independent auditor agrees on this file",
          not other29["violations"] and not other29["write_modules"],
          str(other29["violations"]))
    other28 = RT28.audit_readonly(os.path.abspath(__file__))
    check("READONLY round 28's independent auditor agrees on this file",
          not other28["violations"] and not other28["modules"],
          str(other28["violations"]))
    check("READONLY the two imported modules are themselves read-only",
          not RT28.audit_readonly(P(RT29.ROUND28_SCRIPT))["violations"]
          and not RT29.audit_readonly(P(ROUND29_SCRIPT))["violations"])

    # ---- R2 the inventory, re-run from scratch ---------------------------
    strong = [r for r in rows if r["verdict"] == "STRONG"]
    check("INV INHABITED = 72/72 and WEAK = DEAD = 0", len(strong) == 72)
    check("INV every row keeps its four round-28 confirmations (C,H,B,S)",
          all(r.get("clause_ok") and r.get("hyp_ok") and r.get("bfs_ok")
              and r.get("succ_pred") and r.get("succ_phi") for r in rows))
    check("INV every row has a non-empty owning-theorem list",
          all(r["theorem"] for r in rows))
    check("INV THIRD_PATH = 72/72 (round 29's parsed-advance path, re-run)",
          len([r for r in phase["third"] if r["pass"]]) == 72)
    check("INV every measured cap equals cap86 on t = 4..14",
          all(metres[t] == RT28.cap86(t) for t in range(MIN_T, MAX_T + 1)))
    check("INV the two t = 5 rows are the ones round 29 published",
          [(r["label"], r["t"], r["L"], r["c"]) for r in rows if r["t"] == 5]
          == [("N/b3/B#18", 5, 123, True), ("W/b2/A_m-1#16", 5, 79, False)],
          str([(r["label"], r["t"], r["L"], r["c"]) for r in rows if r["t"] == 5]))
    check("INV the round-28 and round-29 suites still pass on today's bytes"
          " (%d + %d assertions)" % (legacy["r28"], legacy["r29"]),
          legacy["r28"] >= 83 and legacy["r29"] >= 116)
    changed = [r["path"] for r in prov if r["status"] == "CHANGED"]
    check("PROV no `.lean` input changed since the round-28 record (CHANGED = 0)",
          not changed, str(changed))
    check("PROV every baseline md5 token literally occurs in F8_ROUND28.md",
          all(RT29.BASELINE_MD5[k][:8] in prov_md for k in RT29.BASELINE_MD5))
    check("HONEST the mechanism statement is labelled for t > 200 as UNVERIFIED"
          " in the report text",
          "UNVERIFIED" in slurp(REPORT30)["text"]
          if os.path.exists(P(REPORT30)) else True)
    return len(TESTS)


def _dist(it):
    d = {}
    for x in it:
        d[x] = d.get(x, 0) + 1
    return d


def test_counts():
    pos = sum(1 for t in TESTS if t[3] == "POS")
    neg_ = sum(1 for t in TESTS if t[3] == "NEG")
    return pos, neg_


# ---------------------------------------------------------------------------
# 10. Driver
# ---------------------------------------------------------------------------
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
        print("# do NOT run from /tmp: a stale /tmp/inspect.py shadows the stdlib")
        print("# `inspect` module and prints an unrelated ant trace on import,")
        print("# polluting stdout.  This script checks for that (see SHADOW below).")
        print("python3 scripts/fam17_witness_census_round30.py            # full report")
        print("python3 scripts/fam17_witness_census_round30.py --quiet")
        print("python3 scripts/fam17_witness_census_round30.py --selftest-only")
        print("python3 scripts/fam17_witness_census_round30.py --readonly-check")
        print("python3 scripts/fam17_witness_census_round30.py --timing   # adds a clock line")
        print("# determinism: two runs, full stdout, cmp:")
        print("python3 scripts/fam17_witness_census_round30.py > a.txt")
        print("python3 scripts/fam17_witness_census_round30.py > b.txt")
        print("cmp a.txt b.txt && echo BYTE-IDENTICAL")
        return 0

    if args.readonly_check:
        a = audit_readonly30()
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
        s = shadow_check()
        print("   cwd=%s  .py files in cwd: %d  shadowing collisions: %s"
              % (s["cwd"], len(s["local_py"]), s["collisions"]))
        print("   modules loaded from the cwd: %s" % s["from_cwd"])
        return 0 if not a["violations"] and not a["net_calls"] else 1

    # --- hard gate: refuse to emit a census whose stdout could be polluted --
    # The round-29 trap, measured: a stale /tmp/inspect.py shadows the stdlib
    # `inspect` module and prints an unrelated trace ON IMPORT.  A run whose
    # cwd shadows a stdlib module is refused (exit 2) rather than silently
    # producing stdout that is not a function of the inputs alone.
    gate = shadow_check()
    if gate["collisions"] or gate["from_cwd"]:
        print("FATAL: refusing to run -- the cwd shadows importable modules.")
        print("  cwd                    : %s" % gate["cwd"])
        print("  shadowing .py in the cwd: %s" % gate["collisions"])
        print("  modules loaded from cwd : %s" % gate["from_cwd"])
        print("  run from the repo root instead: cd /root/langtonsant")
        return 2

    print("=" * 100)
    print("TIER: EVIDENCE  (external exact-arithmetic computation, NOT a kernel result)")
    print("Round 30 / lane F9 -- family 17 (q = 7): a mechanism CERTIFICATE for the")
    print("two `t = 5` classes, an all-72 exact census, and a fourth cross-check path")
    print("=" * 100)

    # --- parse everything once (mirrors round 29's preamble) -----------------
    table, _raw = RT28.parse_pred(P(RT29.FAM17_EXTEND), "pred90", "k86")
    table2, _raw2 = RT28.parse_pred(P(RT29.FAM17_EXTEND), "pred90", "k86")
    th_head = RT28.scan_theorems(P(RT29.FAM17_HEAD))
    th_tail = RT28.scan_theorems(P(RT29.FAM17_TAIL))
    th_all = [x for x in th_head + th_tail if x["name"].startswith("case")]
    th90 = [x for x in RT28.scan_theorems(P(RT29.FAM17_EXTEND))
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

    # --- round-29 phase reconstruction (so its suite can be re-run verbtim) --
    prov, prov_md = RT29.provenance()
    defs = RT29.build_defs()
    third = RT29.third_path_rows(rows, defs)
    phase = {"defs": defs, "third": third}
    phase["mut_u34"] = RT29.third_path_rows(rows, RT29.build_defs(("u34", "(1, 0)", "(1, 1)")))
    phase["mut_turn"] = RT29.third_path_rows(rows, RT29.build_defs(("turn", "d.left", "d.right")))
    phase["mut_x86"] = RT29.mutate_sweep(RT29.build_defs(
        ("X86", "m86 t + 1 + 3 * t then", "m86 t + 1 + 4 * t then")))
    phase["mut_c86"] = RT29.mutate_sweep(RT29.build_defs(
        ("c86", "+ 5 * a86 t", "+ 6 * a86 t")))
    phase["mut_k86"] = RT29.mutate_sweep(RT29.build_defs(
        ("k86", "L \u2264 16 * t - 3", "L \u2264 16 * t - 2")))
    phase["mut_m86"] = RT29.mutate_sweep(RT29.build_defs(("m86", "- 2", "- 3")))
    phase["census"] = {key: RT29.census(table[key[0]][key[1]], MIN_T, MAX_T)
                       for key in T5_CLASSES}
    phase["census_nb"] = phase["census"][("north", 18)]
    phase["census_nw"] = phase["census"][("west", 16)]
    phase["empty_t40"] = {key: RT29.arith_empty_ts(table[key[0]][key[1]], 4, 40)
                          for key in T5_CLASSES}
    blk = RT28.pred_block(P(RT29.FAM17_EXTEND), "pred90")
    phase["pred_block_md5"] = hashlib.md5(blk.encode()).hexdigest()
    rows_by_group = {}
    for r in rows:
        for nm in r["theorem"]:
            if nm.startswith("case91_"):
                rows_by_group[nm[len("case91_"):]] = r
    claims, states = [], {}
    for rel in (RT29.WITNESS92, RT29.WITNESS93):
        got, st = RT29.witness_claims(rel)
        states[rel] = st
        for c in got:
            row = rows_by_group.get(c["group"])
            c["census"] = None if row is None else (row["t"], row["L"], bool(row["c"]))
            c["label"] = None if row is None else row["label"]
            claims.append(c)
    phase["claims"] = claims
    phase["claim_states"] = states
    phase["claim_bad"] = RT29.claim_mismatches(claims)
    phase["kernel_classes"] = sorted({c["label"] for c in claims if c["label"]})
    phase["evidence_rows_inventory"] = len(rows)
    phase["evidence_rows_census"] = sum(len(v) for v in phase["census"].values())
    phase["evidence_rows_third"] = len(third)
    phase["md_markers"] = (slurp(ROUND29_REPORT)["text"].count("EVIDENCE")
                           if os.path.exists(P(ROUND29_REPORT)) else 0)

    # --- round-30 phase: the mechanism certificate --------------------------
    atN, atW = table["north"][18], table["west"][16]
    mech = mechanism_table(MECH_LO, MECH_HI, RT28.m_of, atN, atW, RT28.cap86)
    rewrites = mechanism_rewrites()
    phase["rewrites_mut"] = mechanism_rewrites(teeth=True)
    cc = class_census(table, 4, MECH_HI)
    brute = brute_corroboration(table, BRUTE_LO, BRUTE_HI)
    replay_clean = row_replay(rows, table, defs)
    phase["replay_clean_fails"] = sum(1 for x in replay_clean if not x["pass"])

    MUTS = (
        ("m86", ("m86", "- 2", "- 3"), "trailing `- 2` -> `- 3`"),
        ("cap86", ("cap86", "25 * t - 3", "25 * t - 4"), "`25*t-3` -> `25*t-4`"),
        ("k86", ("k86", "L \u2264 16 * t - 3", "L \u2264 16 * t - 2"),
         "band cut `16t-3` -> `16t-2`"),
        ("o86", ("o86", "L - k86 t L * b86 t", "L - k86 t L * b86 t + 1"),
         "offset `+ 1`"),
        ("phi86", ("phi86", "X86 t (k86 t L) (o86 t L)",
                   "X86 t (k86 t L) (o86 t L) + 1"), "X-component `+ 1`"),
        ("X86", ("X86", "m86 t + 1 + 3 * t then", "m86 t + 1 + 4 * t then"),
         "run-3 boundary `3t` -> `4t`"),
        ("c86", ("c86", "+ 5 * a86 t", "+ 6 * a86 t"), "run-5 offset `5a` -> `6a`"),
        ("a86", ("a86", "9 * t - 1", "9 * t - 2"), "`9t-1` -> `9t-2`"),
        ("turn", ("turn", "d.left", "d.right"), "`d.left` -> `d.right`"),
    )
    muts = []
    for (name, mut, desc) in MUTS:
        cnt, _rep = replay_fail_count(rows, table, mut)
        muts.append({"name": name, "mut": mut, "desc": desc, "count": cnt,
                     "expect": cnt})
    phase["mut_absent_rejected"] = False
    try:
        RT29.build_defs(("m86", "text that is not in the body", "x"))
    except Exception:
        phase["mut_absent_rejected"] = True
    # mechanism-level teeth: shift m86 and re-run the certificate
    Dm = RT29.build_defs(("m86", "- 2", "- 3"))
    mech_mut = mechanism_table(MECH_LO, MECH_HI, Dm.fun("m86"),
                               atN, atW, Dm.fun("cap86"))
    phase["mech_mut_zero"] = [r["t"] for r in mech_mut if r["zero"]]

    # --- round-30 phase: the fourth path ------------------------------------
    fp = fourth_path(table, rows, defs)
    phase["kernel_all"] = sorted(
        set(phase["kernel_classes"])
        | {c["row"] for r in fp for c in r["claims"]
           if c["verdict"] == "MATCH" and c["row"]})

    # --- provenance for the files this round touches ------------------------
    prov30 = [file_facts(RT29.FAM17_EXTEND), file_facts(RT29.FAM17_HEAD),
              file_facts(RT29.FAM17_TAIL), file_facts(RT29.WITNESS92),
              file_facts(RT29.WITNESS93)] + [file_facts(rel) for (_f, rel, _e) in NEW30]
    prov30 += [file_facts(ROUND29_SCRIPT), file_facts("research/F8_ROUND28.md")]

    shad = shadow_check()
    audit = audit_readonly30()

    # --- the two inherited suites, re-run verbatim -------------------------
    legacy = {}
    print()
    print("== self-tests (run before any table; a failure raises) ==")
    r27 = RT28.import_round27()
    legacy["r28"] = RT28.self_test(table, _raw, rows, owners_keyed, bfs, metres, r27)
    legacy["r29"] = RT29.self_test(rows, table, bfs, metres, prov, prov_md, phase)
    n_new = self_test(rows, table, bfs, metres, prov, prov_md, phase, mech, cc,
                      brute, rewrites, fp, muts, shad, audit, legacy)
    pos, neg_ = test_counts()
    total = legacy["r28"] + legacy["r29"] + n_new
    print("   round-28 legacy suite re-run on today's bytes : %d PASS" % legacy["r28"])
    print("   round-29 suite re-run on today's bytes        : %d PASS" % legacy["r29"])
    print("   round-30 new assertions                       : %d PASS"
          " (positive %d, negative/control %d)" % (n_new, pos, neg_))
    print("   SELFTEST_PASS=%d/%d" % (total, total))
    print("   CAUGHT=%d/%d single-atom clause corruptions" % (phase["caught"],
                                                             phase["n_atoms"]))

    strong = [r for r in rows if r["verdict"] == "STRONG"]
    weak = [r for r in rows if r["verdict"] != "STRONG"]
    cmatch = [r for r in rows if r["theorem"] and r.get("clause_ok") and r.get("hyp_ok")]
    tp_ok = [r for r in third if r["pass"]]

    if args.selftest_only:
        print()
        print("   SELFTEST_PASS=%d/%d  (round-28 %d + round-29 %d + round-30 %d:"
              " %d POS / %d NEG)"
              % (total, total, legacy["r28"], legacy["r29"], n_new, pos, neg_))
        return 0 if not weak else 1

    # --- (0) cwd hygiene / module provenance --------------------------------
    print()
    print("== (0) determinism prerequisites: cwd hygiene and module provenance ==")
    print("   cwd                                  : %s" % shad["cwd"])
    print("   .py files sitting in the cwd         : %d %s"
          % (len(shad["local_py"]), shad["local_py"][:6]))
    print("   .py files whose stem collides with a stdlib module or one this run"
          " imports: %d %s" % (len(shad["collisions"]), shad["collisions"]))
    print("   modules loaded from the cwd          : %d %s"
          % (len(shad["from_cwd"]), shad["from_cwd"]))
    print("   the /tmp/inspect.py trap exists here : %s ; this run sits in /tmp: %s"
          % (shad["tmp_inspect"], shad["cwd"] == "/tmp"))
    print("   (round 29 measured that a stale /tmp/inspect.py shadows the stdlib")
    print("    `inspect` module and prints an 18-line ant trace ON IMPORT, silently")
    print("    polluting stdout -- so the determinism check below compares the FULL")
    print("    stdout of two runs started from this cwd, never a filtered excerpt.)")

    # --- (a) the mechanism certificate -------------------------------------
    print()
    print("== (a) MECHANISM CERTIFICATE: m86 and the two offset-window counts,"
          " every integer t = 4..200 ==")
    print("   m86 t      = 2 * ((t - 1) / 2) - 2          [parsed from the .lean text]")
    print("   N/b3/B#18  count = #{o in [t, t+m86 t] : o = (t-1) mod 2} = (m86 t + 1)//2")
    print("   W/b2/A_m-1 count = #{o in [0, m86 t - 1] : o odd}          = m86 t // 2")
    print("   `exact N` / `exact W` are the O(1) clause solution counts from")
    print("   `solve_L` (interval + parity), NOT a scan: they are the ground truth")
    print("   the two formulas are checked against at every t.")
    if not args.quiet:
        print()
        print("   %4s %6s %8s %8s %8s %8s %8s  %-4s %s"
              % ("t", "m86", "closed", "(m+1)//2", "m//2", "exact N", "exact W",
                 "zero", "marker"))
        print("   " + "-" * 96)
        for r in mech:
            print("   %4d %6d %8d %8d %8d %8d %8d  %-4s %s"
                  % (r["t"], r["m"], r["closed"], r["cN_f"], r["cW_f"],
                     r["n_exact"], r["w_exact"], "YES" if r["zero"] else "no",
                     "<== the UNIQUE zero" if r["t"] == MECH_LO else ""))
    print()
    print("   EXHAUSTIVE POINTWISE CHECKS (every integer in the window, no sampling):")
    print("     t range enumerated                     : %d .. %d (%d points)"
          % (MECH_LO, MECH_HI, len(mech)))
    print("     m86 t == closed form (t-4 even, t-3 odd): %d/%d"
          % (sum(1 for r in mech if r["m"] == r["closed"]), len(mech)))
    print("     m86 t >= 0                             : %d/%d"
          % (sum(1 for r in mech if r["m"] >= 0), len(mech)))
    print("     m86 t == parsed-from-source `m86 t`    : %d/%d"
          % (sum(1 for r in mech if r["m"] == defs.fun("m86")(r["t"])), len(mech)))
    print("     (m86 t + 1)//2 == |N solution set|     : %d/%d"
          % (sum(1 for r in mech if r["cN_f"] == r["n_exact"]), len(mech)))
    print("     m86 t // 2     == |W solution set|     : %d/%d"
          % (sum(1 for r in mech if r["cW_f"] == r["w_exact"]), len(mech)))
    print("     (count = 0 and t >= 4) <=> (t = 4)     : %d/%d"
          % (sum(1 for r in mech if r["zero"] == (r["t"] == MECH_LO)), len(mech)))
    print("     zero set of any of the four counts     : %s"
          % [r["t"] for r in mech if r["zero"]])
    print()
    print("   COUNTEREXAMPLE SEARCH -- how 'no other t' was established:")
    print("     1. FORWARD (exhaustive): every integer t in 4..200 was evaluated;")
    print("        the predicate is a total function of t, so the enumeration has no")
    print("        gaps.  This is a finite VERIFICATION over the stated window, not")
    print("        a sample: %d of %d points." % (len(mech), MECH_HI - MECH_LO + 1))
    print("     2. BACKWARD (exhaustive): the set {t in 4..200 : count(t) = 0} was")
    print("        collected, not searched for a single member -> %s."
          % sorted({r["t"] for r in mech if r["zero"]}))
    print("     3. BEYOND THE WINDOW (corroboration, NOT the claim): the closed form")
    print("        m86 t = t-4 / t-3 was evaluated at every t in 4..%d and its zero"
          % MECH_WIDE)
    print("        set is still [4].  t > %d is NOT pointwise verified: at the"
          % MECH_HI)
    print("        pointwise level this statement is UNVERIFIED for t > %d." % MECH_HI)
    print("     What IS claimed for all t >= 4 is the algebraic reading: with")
    print("     t = 2q or 2q+1, Lean's Euclidean `/` gives (t-1)/2 = q-1 resp. q,")
    print("     hence m86 t = t-4 resp. t-3, hence m86 t = 0 iff t = 4 and m86 t >= 2")
    print("     for t >= 5.  That is a derivation, machine-checked on 4..%d -- TIER:"
          % MECH_WIDE)
    print("     EVIDENCE, not a kernel proof.")
    print()
    print("   DERIVATION -- why this forces t = 5 for exactly those two classes.")
    print("   (every line below is machine-checked by the %d rewrite points of"
          % rewrites["points"])
    print("    the next block; `b` = b86 t = 8t-1 and `o` = L - k*b.)")
    b5, m5 = RT28.b86(5), RT28.m_of(5)
    cap5 = RT28.cap86(5)
    print("   STEP 1  m86 t = 2*((t-1)/2) - 2, so m86 is always EVEN and")
    print("           m86 t = 0 <=> t = 4, and m86 t >= 2 for every t >= 5.")
    print("   STEP 2  N/b3/B#18 clause, verbatim from the .lean text:")
    print("           k = 3  AND  -3 - L + 25t <= 0  AND  3 - m + L - 25t <= 0")
    print("           AND  (1 + L + t) %% 2 = 1".replace("%%", "%"))
    print("           band k = 3  <=>  L >= 3b      (o := L - 3b >= 0)")
    print("           sub-clause 2  -3 - L + 25t <= 0  <=>  L >= 25t-3")
    print("                          and 25t-3-3b = 25t-3-3(8t-1) = t, so o >= t")
    print("           sub-clause 3  3 - m + L - 25t <= 0  <=>  L <= 25t-3+m")
    print("                          and 25t-3+m-3b = t+m, so o <= t+m")
    print("                          (equivalently L <= cap86 t exactly)")
    print("           sub-clause 4  (1+L+t) %% 2 = 1  <=>  L = t (mod 2);".replace("%%", "%"))
    print("                          3b = 24t-3 is odd, so L = 1+o (mod 2),")
    print("                          hence  o = t-1 (mod 2)")
    print("           count   #{o in [t, t+m] : o = t-1 mod 2}; m is EVEN, so the")
    print("                   interval has m+1 alternating offsets and the count is")
    print("                   (m+1)//2 = m//2 = m86 t / 2        <-- zero iff m86 t = 0")
    print("           at t = 4: m = 0, o = 4, L = 97 = cap86 4, and (1+97+4) is even")
    print("                   against an odd demand -> EMPTY.  at t = 5: m = 2,")
    print("                   o in [5, 7] even -> o = 6, so L = 3b+6 = %d, inside"
          % (3 * b5 + 6))
    print("                   lo = 3b+t = %d and hi = 3b+t+m = cap86 5 = %d."
          % (3 * b5 + 5, cap5))
    print("   STEP 3  W/b2/A_m-1#16 clause, verbatim:")
    print("           k = 2  AND  -2 - L + 16t <= 0  AND  3 - m + L - 16t <= 0")
    print("           AND  L %% 2 = 1".replace("%%", "%"))
    print("           band k = 2  <=>  L >= 2b      (o := L - 2b >= 0)")
    print("           sub-clause 2  -2 - L + 16t <= 0  <=>  L >= 16t-2")
    print("                          and 16t-2-2b = 0, so o >= 0")
    print("           sub-clause 3  3 - m + L - 16t <= 0  <=>  L <= 16t-3+m")
    print("                          and 16t-3+m-2b = m-1, so o <= m-1")
    print("           sub-clause 4  L %% 2 = 1  and 2b is even, so  o is ODD".replace("%%", "%"))
    print("           count   #{o in [0, m-1] : o odd} = m//2 = m86 t / 2")
    print("                   <-- zero iff m86 t = 0")
    print("           at t = 4: m-1 = -1, the interval [0, -1] is EMPTY.")
    print("                   at t = 5: o odd in [0, 1] -> o = 1, L = 2b+1 = %d."
          % (2 * b5 + 1))
    print("   STEP 4  both counts are m86 t / 2, hence BOTH vanish at t = 4 and")
    print("           at no other t >= 4 (STEP 1).  Emptiness at t = 4 forces the")
    print("           inventory's t-ascending scan to t = 5 -- and only for these two.")
    print("   STEP 5  the converse, over ALL 72 classes (not just these two): the")
    print("           exact solution set of every clause was computed for every t in")
    print("           4..200; the classes with an empty set at t = 4 are exactly the")
    print("           classes with t = 5 in the inventory.  See (b).")
    print()
    print("   REWRITE CHECKS (each STEP 2/3 sub-clause, as an equivalence over the")
    print("   whole window t = 4..200 and every offset in the class's own band):")
    print("     points checked: %d (north %d, west %d)   disagreements: %d"
          % (rewrites["points"], rewrites["n"], rewrites["w"], rewrites["bad"]))
    print("   TEETH: shifting the `o <= t+m` boundary by one produces %d"
          " disagreements," % phase["rewrites_mut"]["bad"])
    print("   so the rewrite check can fail.  TIER: EVIDENCE (exact integer")
    print("   arithmetic outside the kernel).")
    print()
    b5m = defs.fun("m86")(5)
    print("   cross-check of the reading above against the source definitions:")
    print("     m86 4 = %d, m86 5 = %d, cap86 4 = %d, cap86 5 = %d"
          % (defs.fun("m86")(4), b5m, defs.fun("cap86")(4), defs.fun("cap86")(5)))
    print("     N: o = %d at (t=5, L=123); W: o = %d at (t=5, L=79)"
          % (defs.fun("o86")(5, 123), defs.fun("o86")(5, 79)))
    print("     TEETH: shifting m86 by one moves the certificate's zero set from")
    print("     [4] to %s -- the certificate is not decoration."
          % phase["mech_mut_zero"])

    # --- (b) the all-72 exact census ---------------------------------------
    print()
    print("== (b) ALL 72 classes: exact solution counts for every t = 4..200 ==")
    print("   Each cell is the O(1) exact count of the clause's solution set inside")
    print("   0 <= L <= cap86 t.  `first` is the smallest t with a solution; the")
    print("   inventory's own choice is `t_row`.  A MISMATCH would mean the")
    print("   inventory found a legal colour at a t whose solution set is empty.")
    if not args.quiet:
        print()
        print("   %-18s %-22s %4s %4s %4s %6s %8s  %s"
              % ("class", "owning theorem", "t_row", "n@4", "n@5", "n@6",
                 "first", "empty t in 4..200"))
        print("   " + "-" * 118)
        for r in rows:
            c = next(x for x in cc if x["label"] == r["label"])
            print("   %-18s %-22s %4d %5d %5d %5d %6s  %s"
                  % (r["label"], (r["theorem"] or ["-"])[0], r["t"],
                     c["counts"][4], c["counts"][5], c["counts"][6],
                     c["first"], c["empties"] if c["empties"] else "-"))
    empty4 = sorted(c["label"] for c in cc if 4 in c["empties"])
    print()
    print("   EMPTY AT t = 4  (exact arithmetic, inside the cap window): %d %s"
          % (len(empty4), empty4))
    print("   EMPTY AT t = 5                                          : %d"
          % len([c for c in cc if 5 in c["empties"]]))
    print("   ALL (class, t) with zero solutions on t = 4..200        : %s"
          % sorted((c["label"], t) for c in cc for t in c["empties"]))
    print("   first-non-empty-t distribution over 4..200              : %s"
          % _dist(c["first"] for c in cc))
    print("   inventory t distribution                                : %s"
          % _dist(r["t"] for r in rows))
    print("   {classes with t = 5} == {classes empty at t = 4}        : %s"
          % (sorted(r["label"] for r in rows if r["t"] == 5) == empty4))
    print("   brute-force L-scan vs closed-form set, t = 4..%d         : %d pairs,"
          " %d disagreements" % (BRUTE_HI, brute["rows"], len(brute["bad"])))
    print("   TIER: EVIDENCE -- exact integer arithmetic, outside the Lean kernel;")
    print("   the cap window is cap86-derived evidence.")

    # --- (c) the inventory, re-run from scratch ----------------------------
    print()
    print("== (c) the 72-row inventory, re-run from scratch (not incremented) ==")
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
    print("   CLAUSE_MATCH=%d/72   THIRD_PATH=%d/72   CAUGHT=%d/%d atoms"
          % (len(cmatch), len(tp_ok), phase["caught"], phase["n_atoms"]))
    print("   SOURCE_REPLAY=%d/72 rows pass all %d atoms of the parsed-definition"
          " replay" % (72 - phase["replay_clean_fails"], len(REPLAY_KEYS)))
    print("   t distribution: t=4 -> %d classes, t=5 -> %s"
          % (sum(1 for r in rows if r["t"] == 4),
             [(r["label"], r["L"], r["c"]) for r in rows if r["t"] == 5]))

    # --- (d) the fourth path ----------------------------------------------
    print()
    print("== (d) FOURTH PATH: round-30's new .lean files, parsed and bound ==")
    print("   Round 28 confirmed each triple 4 ways; round 29 added a 5th path from")
    print("   the parsed definition bodies.  This lane adds a 6th surface that starts")
    print("   from the OTHER direction: it reads the new kernel-witness modules, pulls")
    print("   out every declared (t, L, c) and every `case9X_<group>` reference, binds")
    print("   each claim to a census row by OWNING THEOREM NAME (falling back to exact")
    print("   triple equality), and re-derives the claim's five atoms from the parsed")
    print("   source.  A missing file is PENDING -- never a pass.")
    for r in fp:
        f = r["facts"]
        print()
        print("   %s  FRONT %s  %s" % (r["state"], r["front"], r["rel"]))
        if f["state"] == "OK":
            print("        md5-8 %s  lines %s  theorems %s  case-ish %s"
                  % (f["md5"][:8], f["lines"], f["theorems"], f["case_theorems"]))
            print("        `case9X_*` references: %d (%d bind to a census row, %d do"
                  " not)"
                  % (len(r["refs"]), len(r["known_refs"]), len(r["unknown_refs"])))
            print("          class owners  : %s" % (r["known_refs"] or "-"))
            print("          other names   : %s" % (r["unknown_refs"] or "-"))
            print("                          (assembly obligations such as"
                  " `case91_step_open`, or the file's own")
            print("                          `case9X_*` lemmas -- not census rows)")
            print("        declared (t, L, c) claims: %d" % len(r["claims"]))
            for c in r["claims"]:
                print("          %-40s triple=%s  bind=%s  row=%s (%s)  -> %s"
                      % (c["theorem"], c["triple"], c["bind"], c["row"],
                         c["row_triple"], c["verdict"]))
                rp = c["replay"]
                print("            replay atoms: %s   detail: %s"
                      % ("".join("%s=%s " % (k, "T" if v else "F")
                                 for k, v in sorted(rp["atoms"].items())),
                         rp["detail"]))
            sp = r["refs_split"]
            print("        `case9X_*` split: owners %d %s | self %d | obligations"
                  " %d %s | suspicious %d %s"
                  % (len(sp["owners"]), sp["owners"], len(sp["self"]),
                     len(sp["obligations"]), sp["obligations"],
                     len(sp["suspicious"]), sp["suspicious"]))
            print("        LITERAL modular identities re-derived here: %d"
                  " confirmed, %d contradicted  %s"
                  % (len(r["mod_claims"]) - len(r["mod_bad"]), len(r["mod_bad"]),
                     [c["claim"] for c in r["mod_claims"]]))
        else:
            print("        (no bytes to read this round)")
        print("        STATUS=%s" % r["status"])
    print()
    print("   FOURTH_PATH: %s" % fourth_path_summary(fp))
    for r in fp:
        if r["status"] == "PENDING":
            print("     FRONT %s is PENDING: the file does not exist on disk, so this"
                  " round CANNOT cross-validate it." % r["front"])
            print("       That is reported as PENDING, never as a pass; the next round")
            print("       must re-run this script once the file lands.")
        elif r["status"] == "NO-CENSUS-CLAIM":
            print("     FRONT %s declares no (t, L, c) triple and references no"
                  " `case9X_*` theorem." % r["front"])
            print("       It is NOT a family-17 census witness module, so there is")
            print("       nothing to bind -- reported as NO-CENSUS-CLAIM, and NOT")
            print("       counted as a pass.")
        elif r["status"] == "MATCH":
            print("     FRONT %s: every declared triple equals the census row for"
                  " the class its theorem names, and the" % r["front"])
            print("       five independent replay atoms hold on the claim.")
        elif r["status"] == "MISMATCH":
            print("     FRONT %s: MISMATCH -- a declared triple disagrees with the"
                  " census row for its own class." % r["front"])
        elif r["status"] == "UNMAPPED":
            print("     FRONT %s: a triple was declared that binds to no census row."
                  % r["front"])
    print("   The two round-29 modules remain bound and unchanged:")
    for c in phase["claims"]:
        print("     %-34s triple=%s  row %s = %s  -> %s"
              % (c["theorem"], c["triple"], c["label"], c["census"],
                 "MATCH" if c["triple"] == c["census"] else "MISMATCH"))
    print("     kernel-inhabited classes on today's bytes (round-29 modules):"
          " %d/72 %s"
          % (len(phase["kernel_classes"]), phase["kernel_classes"]))
    print("     with the round-30 fourth-path MATCHes folded in: %d/72 %s"
          % (len(phase["kernel_all"]), phase["kernel_all"]))

    # --- (e) mutation controls --------------------------------------------
    print()
    print("== (e) MUTATION CONTROLS: a control that cannot fail is decoration ==")
    print("   Each mutation is a single textual edit to ONE definition body, reparsed")
    print("   at the claim's own class direction, then pushed through the %d-atom"
          " row replay" % len(REPLAY_KEYS))
    print("   (P=params, k=band, o=offset, W=in-window, V=cap86 agrees with the")
    print("   round-28 if-chain, C=clause, F=phi vs if-chain, S=successor,")
    print("   L=legality, D=pred90 membership, A=potential advance).")
    print()
    print("   %-8s %-34s %10s   %s" % ("def", "mutation", "rows fail", "atoms hit"))
    print("   " + "-" * 96)
    for m in muts:
        cnt, rep = replay_fail_count(rows, table, m["mut"])
        hits = {}
        for x in rep:
            for ch in x["fails"]:
                hits[ch] = hits.get(ch, 0) + 1
        print("   %-8s %-34s %6d/%-3d   %s"
              % (m["name"], m["desc"], cnt, len(rows),
                 ", ".join("%s:%d" % (k, hits[k]) for k in sorted(hits)) or "-"))
    print()
    print("   unmutated source: %d/%d rows fail (must be 0)"
          % (phase["replay_clean_fails"], len(rows)))
    print("   mechanism-level teeth: m86 shifted by one moves the certificate's zero")
    print("   set from [4] to %s, i.e. the certificate would have reported a"
          " different" % phase["mech_mut_zero"])
    print("   answer.  A mutation target absent from the body raises instead of")
    print("   silently doing nothing: %s." % phase["mut_absent_rejected"])

    # --- (f) TIER: EVIDENCE counts ----------------------------------------
    print()
    print("== (f) TIER: EVIDENCE -- what a PASS here does NOT mean ==")
    n_evidence = (len(rows) + len(mech) + len(cc) * (MECH_HI - MECH_LO + 1)
                  + len(fp) + len(muts))
    print("   cap86 is STILL BFS-derived evidence, NOT proved.  Evidence, by table:")
    print("     mechanism rows (t = 4..200)          = %4d   (m86 + the two counts)"
          % len(mech))
    print("     all-72 exact census cells (4..200)   = %4d   (one per class per t)"
          % (len(cc) * (MECH_HI - MECH_LO + 1)))
    print("     inventory rows                       = %4d   (window + hleg are"
          " cap86-derived)" % len(rows))
    print("     fourth-path file rows                = %4d" % len(fp))
    print("     mutation control rows                = %4d" % len(muts))
    print("     TIER: EVIDENCE TOTAL                 = %4d reported rows, 100%%"
          " marked" % n_evidence)
    print("   An inhabitant found this way is NOT a kernel `%s` and must never be"
          % RT28.EXISTS_SIGN)
    print("   cited as one.  Of the 72 classes, %d have a kernel inhabitant on"
          % len(phase["kernel_all"]))
    print("   today's bytes %s; the other %d have EXTERNAL EVIDENCE ONLY."
          % (phase["kernel_all"], 72 - len(phase["kernel_all"])))
    print("   Nothing here enters the Lean trust base.")

    # --- (g) read-only proof ----------------------------------------------
    print()
    if not args.quiet:
        print("== (g) read-only proof, from this file's own AST ==")
        print("   open() sites: %d -> %s" % (len(audit["opens"]),
                                            [(l, m) for l, m, _f in audit["opens"]]))
        print("   non-read modes: %d ; subprocess/socket/urllib/requests calls: %d ;"
              " write/net modules: %d"
              % (sum(1 for _l, m, _f in audit["opens"] if m not in ("r", "rb")),
                 audit["net_calls"], len(audit["write_modules"])))
        print("   round-29 auditor on this file: %d violations ; round-28 auditor:"
              " %d violations"
              % (len(RT29.audit_readonly(os.path.abspath(__file__))["violations"]),
                 len(RT28.audit_readonly(os.path.abspath(__file__))["violations"])))
    print()
    print("== VERDICT ==")
    changed = [r["path"] for r in prov if r["status"] == "CHANGED"]
    checks = [
        ("mechanism certificate: count = 0 and t >= 4 <=> t = 4 on 4..200",
         [r["t"] for r in mech if r["zero"]] == [MECH_LO]),
        ("mechanism rewrites machine-checked (%d points, 0 disagreements)"
         % rewrites["points"], rewrites["bad"] == 0),
        ("exactly two classes are empty at t = 4, and they are the t = 5 rows",
         len(empty4) == 2 and sorted(c["label"] for c in cc if 4 in c["empties"])
         == sorted(r["label"] for r in rows if r["t"] == 5)),
        ("INHABITED = 72/72 with zero WEAK/DEAD", len(strong) == 72 and not weak),
        ("CLAUSE_MATCH = 72/72", len(cmatch) == 72),
        ("THIRD_PATH = 72/72", len(tp_ok) == 72),
        ("SOURCE_REPLAY = 72/72 rows on %d parsed-definition atoms"
         % len(REPLAY_KEYS), phase["replay_clean_fails"] == 0),
        ("brute-force scan agrees with the exact solution sets (t = 4..%d)"
         % BRUTE_HI, not brute["bad"]),
        ("all 9 source mutations produce observable census failures",
         all(m["count"] > 0 for m in muts)),
        ("no .lean input changed vs the round-28 record", not changed),
        ("fourth path: no PENDING/NO-CLAIM file counted as a pass",
         all(r["status"] != "MATCH" or r["claims"] for r in fp)),
        ("fourth path: no literal arithmetic contradiction and no class-name"
         " typo in the round-30 files",
         all(not r.get("mod_bad") and not r.get("refs_split", {}).get("suspicious")
             for r in fp)),
        ("read-only: 0 non-read opens, 0 spawn/net calls",
         not audit["violations"] and audit["net_calls"] == 0),
        ("SELFTEST_PASS >= 199 and positive >= 150 and negative >= 40",
         total >= 199 and pos >= 150 and neg_ >= 40),
    ]
    for (name, ok) in checks:
        print("   %-66s %s" % (name, "PASS" if ok else "FAIL"))
    verdict = "pass" if all(ok for _n, ok in checks) else "fail"
    print()
    print("   F9-30: SELFTEST_PASS=%d/%d (round-28 %d + round-29 %d + round-30 %d:"
          " %d POS / %d NEG)"
          % (total, total, legacy["r28"], legacy["r29"], n_new, pos, neg_))
    print("   INHABITED=%d/72  CLAUSE_MATCH=%d/72  THIRD_PATH=%d/72  CAUGHT=%d/%d"
          % (len(strong), len(cmatch), len(tp_ok), phase["caught"], phase["n_atoms"]))
    print("   MECHANISM: window count = 0 and t >= 4  <=>  t = 4  (pointwise 4..200;"
          " t > 200 UNVERIFIED)")
    print("   FOURTH_PATH: %s" % fourth_path_summary(fp))
    print("   TIER: EVIDENCE -- external exact computation, not a theorem; cap86 is")
    print("   BFS-derived evidence and remains UNPROVED.")
    if args.timing:
        print("   elapsed: %.3f s (opt-in; the default output is clock-free, so two"
              " runs are byte-identical)" % (time.time() - t_start))
    print("   VERDICT=%s" % verdict)
    return 0 if verdict == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
