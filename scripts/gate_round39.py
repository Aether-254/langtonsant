#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round39.py -- round-39 lane F8 ("audit tool").  Successor of
`scripts/gate_round38.py` (which stays BYTE-UNCHANGED: md5
faec9b9c67b4fbf1a9b5237747a5aa53, 2295 lines, 111919 bytes; pinned and
re-hashed on every run).

TIER: EVIDENCE.  Every line this tool prints is a measurement of bytes on disk
(a compile log, a `.lean` source, an archive directory listing).  `PASS` is a
statement about the consistency of a gate RECORD.  Nothing here is a theorem,
nothing here upgrades evidence to a theorem, and **no file is compiled,
imported or invoked**: this file contains zero process-spawning calls, and its
own AST is audited in every mode (`AST_AUDIT ... subprocess=0 eval=0`).

--------------------------------------------------------------------------
WHAT ROUND 39 IS FOR: the row metric, not the row count
--------------------------------------------------------------------------
Round 38's corrigendum D5 found that `Round148`'s "18 axiom-free rows" is not
18 axiom-free THEOREMS: three of the 26 printed names are `def` declarations,
and `#print axioms <def>` answers "does not depend on any axioms" for exactly
the same reason an axiom-free theorem does -- a `def` has no axioms because it
has no proof.  The campaign enforced "a `def : Prop` is not a theorem" by
reading the source for 38 rounds; the `zero-axiom` column was never checked
against it.

Round 39 makes that metric a first-class, per-module, printed object:

    DEFROW prints= theorem-rows= def-rows= def-Prop-rows-printed=
           def-other-rows= unmatched= abbrev-rows= duplicate-rows=
    DEFROW_ZERO_AXIOM zero-axiom-rows= zero-axiom-theorems=
           def-Prop-rows-in-zero= def-other-rows-in-zero= excluded=
    DEFROW_NAMES (the printed def rows, named, split Prop / other)

and the rule is enforced, not asserted:

    DEFROW_RULE  a printed `def` row is NEVER added to `zero-axiom-theorems`,
                 whether it is `def : Prop` (an unproved OBLIGATION) or
                 `def : Nat` (a computable DEFINITION).  Both print the same
                 string as an axiom-free theorem; neither is one.

Measured on the real round-37 archive (this tool, `--selftest`, cases
`pos_r148_defrow_metric` / `pos_r148_defrow_names`):

    Round148  26 printed rows = 23 theorem rows + 3 def rows
              18 zero-axiom ROWS = 15 zero-axiom THEOREMS + 3 def rows
              def rows: r148_blank_dominates (def : Prop, refuted),
                        r148_cross_word_global_open (def : Prop, open),
                        r148_threshold_def (def : Nat, computable)

The round-38 corrigendum wrote "16 zero-axiom theorems / 18 rows (2 of them
`def : Prop`)".  That line subtracts only the two `def : Prop` rows and leaves
`r148_threshold_def` in the theorem column.  **16 is not measured; 15 is.**
The third def row is not a `def : Prop`, so it does not inflate the *obligation*
count -- but it does inflate the *zero-axiom* count, which is the column D5 was
about.  This file prints both numbers on separate lines so the two defects
cannot be confused again, and F8's round-39 note reports the discrepancy as a
defect in the brief it was given, not as a silent adjustment.

--------------------------------------------------------------------------
INHERITED RULES, KEPT AND RE-MEASURED (not re-typed from memory)
--------------------------------------------------------------------------
  (1) FOUR-NAME AGGREGATE.  The run-level word is COMPUTED from the partition
      printed beside it: `ALL_PASS` / `PARTIAL_PRESENT` / `REJECTED_PRESENT` /
      `FAIL`, severity `FAIL > REJECTED_PRESENT > PARTIAL_PRESENT > ALL_PASS`,
      with `MISSING` a separate counter that is **not** `FAIL` (round 30's
      fix; a missing record is not evidence).  `AGGREGATE_PARTITION` and
      `GATE_VERDICT` are printed from the same counters, so the word can never
      disagree with the table.

  (2) DE-COMMENTED `sorry`/`admit` SCAN.  `strip_comments` blanks line
      comments, nested block comments, string literals and char literals at
      offset-preserving positions; the token scan runs on the BLANKED code and
      the raw hits are counted separately.  A docstring that says "no `sorry`
      anywhere" is therefore not a hit, and a code-level `sorry` hidden after a
      `--` on the same line still is.  Pinned by `pos_decomment_*` (a fixture
      whose comments contain both words and whose code contains neither) and by
      `neg_comment_sorry_is_not_code`.

  (3) PARAMETERISED `def ... : Prop`.  The result type is sliced structurally:
      the declaration head is cut at the LAST depth-0 `:`, so every binder
      group (`(m P : Nat)`, `(w : Nat -> Bool)`, `[DecidableEq α]`) lies to the
      left of the slice and cannot be mistaken for the result type.  The
      surviving head must be exactly `Prop` -- not `Prop -> Prop`, not
      `List Prop`, not `PropX`.  The two round-30 regressions are re-measured
      from the REAL bytes on every run: `S102BotOccupiedArcWordDecision.lean`'s
      `def s102_decides (m P : Nat) (w : Nat -> Bool) : Prop` and
      `S98BotOccupiedWordCharacterization.lean`'s
      `def BotFluxOccupied (m P : Nat) (w : Nat -> Bool) : Prop`.  The naive
      round-29 ruler `^def \\w+ *: *Prop` is printed beside them and MISSES
      both (`pos_naive_ruler_misses_both`).

  (4) `sorryAx` FROM THE LOG ONLY.  A source-level `sorry` is a REJECT (the
      declaration is unauditable); `sorryAx` in a compile log is a FAIL (Lean
      synthesised the axiom during error recovery, usually because the SOURCE
      has no `sorry` at all).  The two are counted on different axes and never
      merged.  Pinned by `pos_log_sorryax_with_clean_source` (source clean, log
      dirty: FAIL) and `neg_clean_log_is_not_fail`.

  (5) `--fix-move` IS A RENAME, NEVER A DELETE, AND IS IDEMPOTENT.  It moves a
      stray record to the archive's conforming name, byte-compares before and
      after, and refuses any file younger than `--min-age` seconds (default 60)
      so it cannot race a compile that is still writing.  Second identical run:
      `moved=0`.  Pinned by `pos_fixmove_first_run` /
      `neg_fixmove_second_run_moves_nothing` / `pos_fixmove_bytes_preserved`.

  (6) THE ROUND-30 FORMAT DEFECT.  Round 30 (and the two rounds after it) could
      print `SELFTEST_PASS=50/44` -- the numerator is `pos_pass`, the
      denominator is `P+N`, and the two totals were printed on adjacent lines
      and concatenated by a reader.  This file prints

          SELFTEST_PASS=<pass>/<P+N>
          positive=<pos_pass>/<P>
          negative=<neg_pass>/<N>
          SELFTEST_ROUND30_SHAPE=<pos_pass>/<P+N>   (the WRONG shape, labelled)

      with `P != N` **by construction**, so the wrong shape and the right shape
      are different strings and a reader can tell them apart.  The denominator
      is computed from `len(cases over each kind)` and cross-checked against
      `P+N` on its own line (`SELFTEST_DENOM_IS_P_PLUS_N=yes`).

  (7) `SELFTEST_ENCODES_ARTIFACT=0`.  Every expectation in the self-test is a
      literal string written into this file by hand from bytes read before the
      case was written.  No expectation is obtained by calling the function
      under test for its own answer -- with ONE named exemption, the mutation
      probe (`neg_artifact_mutation_detected`), whose expectation is the
      UNMUTATED audit of the same record and which PASSES only when the
      mutation MOVES the measured number.  It is counted in the denominator
      like every other control.

--------------------------------------------------------------------------
WHAT THIS TOOL DOES NOT DO
--------------------------------------------------------------------------
* It does not decide mathematics and does not re-grade any theorem.
* It cannot tell whether a `theorem`'s PROOF is correct: it reads the log row
  Lean printed.  A correct-looking row for a file that was never compiled is
  reproducible by writing the row by hand -- the archive's provenance is a
  separate claim (`LEAD` / `LANE` labels) that no byte measurement can settle,
  which is exactly round-38's D1 defect.  This tool prints `PROVENANCE=` only
  when a README declares it, and otherwise prints `UNDECLARED`.
* It cannot see a `sorry` that Lean accepted through a macro or an `#eval`
  generated declaration, and it cannot see a `def : Prop` that lives in an
  imported module: the def-row metric is a statement about the SOURCE FILE of
  the gated module, not about its dependency cone.
* It cannot distinguish `def : Prop` from `abbrev : Prop` on the axiom axis
  (both are unproved), but it counts them on separate lines so a reader is
  never told the number of `def`s when the number of obligations is meant.
* It does not repair an archive: `--fix-move` relocates a record between two
  paths; it never edits a byte of a log or a source.

Modes
-----
  python3 scripts/gate_round39.py --selftest
  python3 scripts/gate_round39.py --quiet
  python3 scripts/gate_round39.py --modules <M1,M2,...> --archive DIR
  python3 scripts/gate_round39.py --modules <M1> --archive DIR --rows
  python3 scripts/gate_round39.py --log-audit PATH        (any log, any name)
  python3 scripts/gate_round39.py --scan PATH/File.lean
  python3 scripts/gate_round39.py --defrows PATH/File.lean
  python3 scripts/gate_round39.py --ast-crosscheck
  python3 scripts/gate_round39.py --modules <...> --archive DIR --fix-move [--dry-run] [--min-age N]

Exit codes: `--selftest` exits 0 iff `SELFTEST=OK`; `--quiet` / `--modules`
exit 0 iff `GATE_VERDICT == ALL_PASS` and the AST audit is clean and the
predecessor pin holds; `--log-audit` exits 0 iff that single record is `PASS`.
A wrong measurement must never exit 0.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

TIER_LINE = ("TIER: EVIDENCE -- every line above/below measures bytes on disk "
             "(compile log, declaration record, .lean source). It is never a "
             "theorem and no measurement here upgrades evidence to a theorem.")
TIER_TOOL = ("TIER: TOOLING -- an audit tool for gate RECORDS; it derives no "
             "mathematical theorem.")

SELF_REL = "scripts/gate_round39.py"
ROUND = "39"

# --------------------------------------------------------------------------- #
# 0. the predecessor: hashed, never imported, never executed
# --------------------------------------------------------------------------- #
PRED_REL = "scripts/gate_round38.py"
PRED_MD5 = "faec9b9c67b4fbf1a9b5237747a5aa53"
PRED_LINES = 2295
PRED_BYTES = 111919

# Real round-39 records (Lead-gated, round-39 archive).
MANIFEST = (
    ("Round149RankOneCorridorTenRepair",
     "scratch-codex/persist-c/Round149RankOneCorridorTenRepair.lean"),
    ("CaseI105Family18Q8ClauseTable",
     "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean"),
)
DEFAULT_ARCHIVE = "research/gate-logs-2026-12-10-round39"

SOURCE_DIRS = ("scratch-codex/persist-a-width",
               "scratch-codex/persist-b",
               "scratch-codex/persist-bprime",
               "scratch-codex/persist-c",
               "scratch-codex/persist-d",
               ".",
               "scripts")

# The real bytes every regression control is measured against.  All of these
# are read-only; a missing one makes its control SKIPPED and NAMED (never
# silently passed and never silently counted).
REG = {
    "r148_log": "research/gate-logs-2026-12-10-round37/"
                "gate_Round148RankUsedCrossWordThresholds.log",
    "r148_src": "scratch-codex/persist-c/Round148RankUsedCrossWordThresholds.lean",
    "casei103_log": "research/gate-logs-2026-12-10-round37/"
                    "gate_CaseI103Family19Band0PerClause.log",
    "a310_log": "research/gate-logs-2026-12-10-round37/"
                "gate_A310CutFreeEightTwelveRepair.log",
    "a310_src": "scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean",
    "s102_src": "scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean",
    "s98_src": "scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean",
}


# --------------------------------------------------------------------------- #
# 1. byte helpers -- no process, no network, no interpreter
# --------------------------------------------------------------------------- #
def md5_bytes(b):
    return hashlib.md5(b).hexdigest()


def md5_file(path):
    with open(path, "rb") as f:
        return md5_bytes(f.read())


def read_bytes(path):
    with open(path, "rb") as f:
        return f.read()


def read_text(path):
    return read_bytes(path).decode("utf-8", errors="replace")


def rel(path):
    p = os.path.abspath(path)
    if p.startswith(REPO + os.sep):
        return os.path.relpath(p, REPO)
    return p


def abspath(p):
    if os.path.isabs(p):
        return p
    return os.path.join(REPO, p)


def n_lines(blob):
    """`wc -l`'s ruler, computed from bytes: the number of newline bytes.

    Round 38 spent its one sanctioned `subprocess.run(["wc","-l",...])` here.
    Round 39 spends none: this tool starts zero processes, and the number is
    reproducible from the byte count printed beside it.
    """
    return blob.count(b"\n")


def snapshot_md5(paths):
    parts = []
    for p in sorted(paths):
        if not os.path.exists(p):
            parts.append("%s ABSENT" % os.path.basename(p))
            continue
        parts.append("%s %d %s" % (os.path.basename(p),
                                   os.path.getsize(p), md5_file(p)))
    return md5_bytes("\n".join(parts).encode("utf-8"))


# --------------------------------------------------------------------------- #
# 2. source scanning: comments blanked at offset-preserving positions
# --------------------------------------------------------------------------- #
def strip_comments(raw):
    """Blank comments, strings and char literals; keep every offset.

    Nested `/- ... -/` is handled; `--` comments run to end of line; strings
    and char literals are blanked so a `sorry` inside a literal is not a code
    token.  Identifiers ending in `'` (h₁', foo') are preserved: a `'` is only
    treated as a char literal when it closes as `'x'` or an escape sequence.
    """
    out = list(raw)
    n = len(raw)
    i = 0
    depth = 0
    while i < n:
        c = raw[i]
        if depth > 0:
            if raw.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
                continue
            if raw.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
                continue
            if c != "\n":
                out[i] = " "
            i += 1
            continue
        if raw.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
            continue
        if raw.startswith("--", i):
            while i < n and raw[i] != "\n":
                out[i] = " "
                i += 1
            continue
        if c == '"':
            out[i] = " "
            i += 1
            while i < n and raw[i] not in '"\n':
                if raw[i] == "\\" and i + 1 < n:
                    out[i] = out[i + 1] = " "
                    i += 2
                    continue
                out[i] = " "
                i += 1
            if i < n and raw[i] == '"':
                out[i] = " "
                i += 1
            continue
        if c == "'":
            if i + 2 < n and raw[i + 1] != "\n" and raw[i + 2] == "'":
                out[i] = out[i + 1] = out[i + 2] = " "
                i += 3
                continue
            if i + 2 < n and raw[i + 1] == "\\":
                j = raw.find("'", i + 2)
                if 0 < j <= i + 12:
                    for k in range(i, j + 1):
                        out[k] = " "
                    i = j + 1
                    continue
            i += 1
            continue
        i += 1
    return "".join(out)


MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe",
             "scoped", "local")
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*\n?[ \t]*)*"
    r"(?:(?:%s)[ \t]+)*"
    r"(def|theorem|lemma|abbrev|instance|opaque|axiom)[ \t]+"
    r"([A-Za-z_\u2080-\u209c][A-Za-z0-9_'!?.\u2080-\u209c]*)"
    % "|".join(MODIFIERS))
PRINT_RE = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+"
                      r"(?:LangtonsAnt\.)?[A-Za-z0-9_.]*?"
                      r"([A-Za-z0-9_\u2080-\u209c]+)[ \t]*$")


def decls(code):
    """Every `def`/`theorem`/`lemma`/`abbrev`/... with its own extent."""
    out = []
    for m in DECL_RE.finditer(code):
        out.append(dict(kind=m.group(1), name=m.group(2),
                        start=m.start(), name_end=m.end(),
                        line=code.count("\n", 0, m.start()) + 1))
    for k, d in enumerate(out):
        d["end"] = out[k + 1]["start"] if k + 1 < len(out) else len(code)
    return out


def _depth0_assign(start, end, code):
    depth = 0
    i = start
    while i < end:
        c = code[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            if depth > 0:
                depth -= 1
        elif depth == 0 and code.startswith(":=", i):
            return i
        i += 1
    return -1


def _last_depth0_colon(start, end, code):
    depth = 0
    last = -1
    i = start
    while i < end:
        c = code[i]
        if c in "({[":
            depth += 1
        elif c in ")}]":
            if depth > 0:
                depth -= 1
        elif depth == 0:
            if code.startswith(":=", i):
                break
            if c == ":":
                last = i
        i += 1
    return last


def _strip_binders(t):
    """Drop `(x : T)`, `{x : T}`, `[T]`, `∀ x ...,` prefixes from a type."""
    pairs = {"(": ")", "{": "}", "[": "]"}
    t = t.strip()
    for _ in range(24):
        if not t:
            return t
        if t.startswith("\u2200") or t.startswith("forall"):
            depth, cut = 0, -1
            for i, c in enumerate(t):
                if c in "([{":
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                elif c == "," and depth == 0:
                    cut = i
                    break
            if cut < 0:
                return t
            t = t[cut + 1:].strip()
            continue
        if t[0] in pairs:
            depth, cut = 0, -1
            for i, c in enumerate(t):
                if c in "([{":
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                    if depth == 0:
                        cut = i
                        break
            if cut < 0:
                return t
            rest = t[cut + 1:].strip()
            if rest.startswith("\u2192"):
                t = rest[1:].strip()
                continue
            if rest.startswith("->"):
                t = rest[2:].strip()
                continue
            return t
        return t
    return t


def is_prop_type(type_text):
    """Exactly `Prop` after all binders, never `Prop -> Prop` / `List Prop`."""
    head = _strip_binders(type_text).strip()
    while head.startswith("(") and head.endswith(")"):
        head = _strip_binders(head[1:-1]).strip()
    if head != "Prop":
        return False
    return True


def decl_type_and_body(code, d):
    assign = _depth0_assign(d["name_end"], d["end"], code)
    colon = _last_depth0_colon(d["name_end"],
                               assign if assign >= 0 else d["end"], code)
    type_text = code[colon + 1: assign if assign >= 0 else d["end"]] \
        if colon >= 0 else ""
    body = code[assign + 2: d["end"]].strip() if assign >= 0 else ""
    return type_text, body


CODE_SORRY_RE = re.compile(r"\bsorry\b")
CODE_ADMIT_RE = re.compile(r"\badmit\b")
CODE_SORRYAX_RE = re.compile(r"\bsorryAx\b")
FORBIDDEN_CODE = (
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("implemented_by", re.compile(r"@\[implemented_by")),
    ("sorryAx", CODE_SORRYAX_RE),
)


def scan_source(path):
    """Everything the tool asserts about a `.lean` file, measured here."""
    blob = read_bytes(path)
    raw = blob.decode("utf-8", errors="replace").lstrip("\ufeff")
    raw = raw.replace("\r", " ")          # offset preserving, CRLF -> LF
    code = strip_comments(raw)
    ds = decls(code)
    def_props, def_others, fake, abbrev_props = [], [], [], []
    for d in ds:
        if d["kind"] not in ("def", "abbrev"):
            continue
        type_text, body = decl_type_and_body(code, d)
        if not is_prop_type(type_text):
            if d["kind"] == "def":
                def_others.append(d["name"])
            continue
        item = dict(name=d["name"], kind=d["kind"], line=d["line"],
                    body=" ".join(body.split())[:60])
        (def_props if d["kind"] == "def" else abbrev_props).append(item)
        if body.strip() == "True":
            fake.append(d["name"])
    theorems = [d["name"] for d in ds if d["kind"] in ("theorem", "lemma")]
    return dict(
        path=path, md5=md5_bytes(blob), n_bytes=len(blob), lines=n_lines(blob),
        code=code, raw=raw, decls=ds,
        theorems=theorems,
        defs=[d["name"] for d in ds if d["kind"] == "def"],
        abbrevs=[d["name"] for d in ds if d["kind"] == "abbrev"],
        def_props=def_props, def_others=def_others, abbrev_props=abbrev_props,
        fake_obligations=fake,
        print_targets=[m.group(1) for m in PRINT_RE.finditer(code)],
        sorry_in_code=len(CODE_SORRY_RE.findall(code)),
        admit_in_code=len(CODE_ADMIT_RE.findall(code)),
        sorry_in_raw=len(CODE_SORRY_RE.findall(raw)),
        admit_in_raw=len(CODE_ADMIT_RE.findall(raw)),
        forbidden_code={k: len(r.findall(code)) for (k, r) in FORBIDDEN_CODE},
        axiom_decls=len(re.findall(r"(?m)^[ \t]*axiom[ \t]", code)),
        opaque_decls=len(re.findall(r"(?m)^[ \t]*opaque[ \t]", code)),
        private_decls=len(re.findall(r"(?m)^[ \t]*private[ \t]", code)),
        namespaces=sorted(set(re.findall(r"(?m)^[ \t]*namespace[ \t]+(\S+)",
                                         code))),
    )


# --------------------------------------------------------------------------- #
# 3. log parsing: strict ruler, both row shapes, `sorryAx` from LOG bytes only
# --------------------------------------------------------------------------- #
ROW_RE = re.compile(
    r"^[ \t]*'([^']+)'[ \t]+"
    r"(?:depends on axioms:[ \t]*\[([^\]]*)\]"
    r"|does not depend on any axioms)[ \t]*$")
SHAPE_WORDS = ("depends on axioms", "does not depend on any axioms")
MEMCAP_RE = re.compile(r"\(kernel\) excessive memory consumption detected")
ERROR_RE = re.compile(r"(?m)^[^\n]*\berror:[^\n]*$")
MAXERR_RE = re.compile(r"maximum number of errors")
NUMERAL_RE = re.compile(r"^[ \t]*[0-9]+[ \t]*$")


def parse_log(text):
    rows, non_row, prose = [], [], []
    lines = text.split("\n")
    for k, ln in enumerate(lines, 1):
        if not ln.strip():
            continue
        m = ROW_RE.match(ln)
        if m:
            axioms = [] if m.group(2) is None else \
                [a.strip() for a in m.group(2).split(",") if a.strip()]
            rows.append(dict(name=m.group(1), short=m.group(1).split(".")[-1],
                             axioms=axioms, line=k,
                             shape=("zero" if m.group(2) is None else "list")))
            continue
        if any(w in ln for w in SHAPE_WORDS):
            prose.append(dict(line=k, text=ln.strip()[:120]))
            continue
        non_row.append(dict(line=k, text=ln.strip()[:120],
                            numeral=bool(NUMERAL_RE.match(ln))))
    memcap = [(k, ln.strip()[:120]) for k, ln in enumerate(lines, 1)
              if MEMCAP_RE.search(ln)]
    errors = [(k, ln.strip()[:160]) for k, ln in enumerate(lines, 1)
              if ERROR_RE.search(ln) and not MEMCAP_RE.search(ln)
              and not MAXERR_RE.search(ln)]
    names = [r["short"] for r in rows]
    return dict(
        rows=rows, non_row=non_row, prose=prose,
        printed=len(rows),
        zero_rows=[r for r in rows if r["shape"] == "zero"]
        or [r for r in rows if r["shape"] == "list" and not r["axioms"]],
        list_rows=[r for r in rows if r["shape"] == "list" and r["axioms"]],
        sorryax_rows=[r for r in rows
                      if any("sorryAx" in a for a in r["axioms"])],
        sorryax_word_hits=len(re.findall(r"sorryAx", text)),
        choice_rows=[r for r in rows
                     if any("Classical.choice" in a for a in r["axioms"])],
        memcap=memcap, errors=errors,
        duplicates=len(names) - len(set(names)),
        distinct=len(set(names)),
        lines=n_lines(text.encode("utf-8")),
    )


# --------------------------------------------------------------------------- #
# 4. the round-39 metric: a printed `def` is not an axiom-free theorem
# --------------------------------------------------------------------------- #
KIND_THEOREM = "theorem"
KIND_DEF_PROP = "def-Prop"
KIND_DEF_OTHER = "def-other"
KIND_ABBREV = "abbrev"
KIND_UNMATCHED = "unmatched"
KIND_AMBIGUOUS = "ambiguous"


def defrow_metric(log, src):
    """Classify every printed name against the SOURCE's declarations.

    `log` is a parsed log (see `parse_log`), `src` a scanned source (see
    `scan_source`).  `None` for `src` means the metric is UNMEASURED and every
    downstream total that would need it is printed as `—`, never as 0.
    """
    if src is None:
        return dict(measured=False)
    kinds = {}
    for t in src["theorems"]:
        kinds.setdefault(t, set()).add(KIND_THEOREM)
    for d in src["defs"]:
        kinds.setdefault(d, set()).add("def")
    for a in src["abbrevs"]:
        kinds.setdefault(a, set()).add(KIND_ABBREV)
    prop_names = {d["name"] for d in src["def_props"]}
    if src["abbrev_props"]:
        prop_names |= {d["name"] for d in src["abbrev_props"]}
    rows_by_kind = {KIND_THEOREM: [], KIND_DEF_PROP: [], KIND_DEF_OTHER: [],
                    KIND_ABBREV: [], KIND_UNMATCHED: [], KIND_AMBIGUOUS: []}
    zero_by_kind = {k: [] for k in rows_by_kind}
    for r in log["rows"]:
        ks = kinds.get(r["short"])
        if ks is None:
            kind = KIND_UNMATCHED
        elif len(ks) > 1:
            kind = KIND_AMBIGUOUS
        else:
            only = next(iter(ks))
            if only == KIND_THEOREM:
                kind = KIND_THEOREM
            elif only == KIND_ABBREV:
                kind = KIND_ABBREV
            else:
                kind = KIND_DEF_PROP if r["short"] in prop_names \
                    else KIND_DEF_OTHER
        rows_by_kind[kind].append(r["short"])
        if r in log["zero_rows"]:
            zero_by_kind[kind].append(r["short"])
    def_rows = rows_by_kind[KIND_DEF_PROP] + rows_by_kind[KIND_DEF_OTHER]
    return dict(
        measured=True,
        rows_by_kind={k: sorted(v) for k, v in rows_by_kind.items()},
        zero_by_kind={k: sorted(v) for k, v in zero_by_kind.items()},
        prints=len(log["rows"]),
        distinct=log["distinct"],
        theorem_rows=len(rows_by_kind[KIND_THEOREM]),
        def_rows=len(def_rows),
        def_prop_rows=len(rows_by_kind[KIND_DEF_PROP]),
        def_other_rows=len(rows_by_kind[KIND_DEF_OTHER]),
        abbrev_rows=len(rows_by_kind[KIND_ABBREV]),
        unmatched=len(rows_by_kind[KIND_UNMATCHED]),
        ambiguous=len(rows_by_kind[KIND_AMBIGUOUS]),
        zero_total=len(log["zero_rows"]),
        # THE RULE: only theorem declarations may enter this number.
        zero_theorems=len(zero_by_kind[KIND_THEOREM]),
        zero_def_prop=len(zero_by_kind[KIND_DEF_PROP]),
        zero_def_other=len(zero_by_kind[KIND_DEF_OTHER]),
        zero_abbrev=len(zero_by_kind[KIND_ABBREV]),
        zero_unmatched=len(zero_by_kind[KIND_UNMATCHED]),
        fake_printed=sorted(set(src["fake_obligations"]) & set(def_rows)),
        def_prop_printed=len(rows_by_kind[KIND_DEF_PROP]),
    )


def docstring_break_audit(src):
    """Compare a `BREAKS at `L = k`` docstring with the theorem name's `Lk`'`.

    Measured, not asserted.  `delta == 1` means the docstring names the last
    `L` at which the law still HOLDS and the name names the first at which it
    BREAKS -- consistent but quotable in two different ways, which is the
    A310 hazard.  `delta != 1` is a real contradiction between the prose and
    the name.  No docstring or no name -> `NOT_FOUND`, printed, never guessed.
    """
    raw = src["raw"]
    pairs = []
    for m in re.finditer(r"/--(.{0,400}?)-/", raw, re.S):
        doc = m.group(1)
        mb = re.search(r"BREAKS at[ \t]*`L[ \t]*=[ \t]*(\d+)`", doc)
        if not mb:
            continue
        after = raw[m.end():]
        mn = re.search(r"theorem[ \t]+([A-Za-z0-9_.]*)breaks_at_L(\d+)", after)
        if not mn:
            continue
        doc_l, name_l = int(mb.group(1)), int(mn.group(2))
        pairs.append(dict(doc_L=doc_l, name_L=name_l, name=mn.group(1),
                          delta=name_l - doc_l))
    if not pairs:
        return dict(state="NOT_FOUND", pairs=[])
    bad = [p for p in pairs if p["delta"] != 1]
    return dict(state=("CONTRADICTION" if bad else "CONFUSABLE"),
                pairs=pairs)


# --------------------------------------------------------------------------- #
# 5. one module: log + source -> a record with a verdict
# --------------------------------------------------------------------------- #
def log_stem(fname):
    """`gate_Round149.log` -> `Round149`; `lead_gate_S114.log` -> `S114`."""
    base = fname[:-4] if fname.endswith(".log") else fname
    for pre in ("lead_gate_", "gate_"):
        if base.startswith(pre):
            return base[len(pre):]
    return base


def find_log(archive, module):
    """Exact name, then a UNIQUE stem prefix, then a unique substring.

    The round-39 archive holds `gate_Round149.log` for
    `Round149RankOneCorridorTenRepair`; the README says so.  A prefix match is
    accepted only when exactly ONE record matches on it, and the lookup mode
    is printed (`EXACT` / `PREFIX` / `FUZZY` / `AMBIGUOUS` / `ABSENT`) so the
    reader can see how the record was found and argue with it.
    """
    cands = [os.path.join(archive, "gate_%s.log" % module),
             os.path.join(archive, "lead_gate_%s.log" % module)]
    for c in cands:
        if os.path.exists(c):
            return c, "EXACT"
    if not os.path.isdir(archive):
        return None, "NO_ARCHIVE"
    logs = sorted(f for f in os.listdir(archive) if f.endswith(".log"))
    pref = [f for f in logs if len(log_stem(f)) >= 4
            and module.startswith(log_stem(f))]
    if len(pref) == 1:
        return os.path.join(archive, pref[0]), "PREFIX"
    hits = [f for f in logs if module in f]
    if len(hits) == 1:
        return os.path.join(archive, hits[0]), "FUZZY"
    many = pref or hits
    return (None, "AMBIGUOUS" if many else "ABSENT")


def readme_provenance(archive, module, log_path):
    """What the ARCHIVE'S OWN README says about this record, quoted.

    A provenance label is a CLAIM in a text file, not a byte measurement: no
    log byte can tell a Lead compile from a lane compile.  The tool therefore
    quotes the README line that names this log and prints the label word it
    found there (`LEAD` / `LANE` / `AMBIGUOUS`), or `UNDECLARED` when the
    README does not name it.  It never infers one.
    """
    if not log_path:
        return dict(state="NO_RECORD", line=None, text="", label="UNDECLARED")
    readme = os.path.join(archive, "README.md")
    if not os.path.exists(readme):
        return dict(state="NO_README", line=None, text="",
                    label="UNDECLARED")
    base = os.path.basename(log_path)
    lines = read_text(readme).split("\n")
    for k, ln in enumerate(lines, 1):
        if base in ln:
            label = "UNDECLARED"
            for w in ("LEAD", "LANE", "AMBIGUOUS"):
                if w in ln:
                    label = w
                    break
            head = next(((j, l) for j, l in enumerate(lines, 1)
                         if l.startswith("#") and
                         any(w in l for w in ("LEAD", "LANE", "AMBIGUOUS"))),
                        None)
            return dict(state="DECLARED", line=k, text=ln.strip()[:160],
                        label=label,
                        heading=("%s@L%d" % (next(w for w in
                                                  ("LEAD", "LANE", "AMBIGUOUS")
                                                  if w in head[1]), head[0])
                                 if head else "none"))
    return dict(state="NOT_NAMED", line=None, text="", label="UNDECLARED",
                heading="none")


def find_source(module, src_hint=None, src_dirs=SOURCE_DIRS):
    if src_hint and os.path.exists(abspath(src_hint)):
        return abspath(src_hint)
    for d in src_dirs:
        p = os.path.join(abspath(d), module + ".lean")
        if os.path.exists(p):
            return p
    return None


def audit_module(module, archive, src_hint=None, src_dirs=SOURCE_DIRS):
    """One module: a record is (log bytes, source bytes, this module's name).

    Verdict ladder, in order:
      MISSING                  no record: not a FAIL and not evidence
      REJECTED_BY_MEMORY       the kernel refused to check (memcap)
      REJECTED_COMPILE_ERROR   a real `error:` line
      FAIL                     `sorryAx` in the log, or no printed row
      REJECTED_SOURCE_SORRY    `sorry`/`admit` in CODE (comments blanked)
      REJECTED_FORBIDDEN_CODE  native_decide / ofReduceBool / implemented_by
      REJECTED_AXIOM_DECL      a custom `axiom` / `opaque` at column 0
      PASS_PARTIAL             compiled and auditable, but a metric is
                               incomplete (unprinted def-Prop, duplicate
                               rows, unmatched name, target skew, no source)
      PASS                     none of the above

    A printed `def : Prop` row is a FLAG and does NOT change the verdict; it
    only removes itself from `zero-axiom-theorems` (the round-39 rule).  An
    UNPRINTED `def : Prop` is a PARTIAL: that is the round-29 wart, and it is
    the one direction the record must never smooth over.
    """
    log_path, log_state = find_log(archive, module)
    src_path = find_source(module, src_hint, src_dirs)
    rec = dict(module=module, archive=archive, log_path=log_path,
               log_state=log_state, src_path=src_path, log=None, src=None,
               verdict="MISSING", reasons=[], soft=[], flags=[], metric=None)
    if log_path is None:
        rec["reasons"].append("LOG_%s" % log_state)
        rec["src"] = scan_source(src_path) if src_path else None
        rec["metric"] = dict(measured=False)
        return rec
    log_text = read_text(log_path)
    rec["log_md5"] = md5_bytes(log_text.encode("utf-8"))
    rec["log_bytes"] = os.path.getsize(log_path)
    log = parse_log(log_text)
    src = scan_source(src_path) if src_path else None
    rec["log"], rec["src"] = log, src
    rec["metric"] = defrow_metric(log, src)
    rec["provenance"] = readme_provenance(archive, module, log_path)

    if log["memcap"]:
        rec["verdict"] = "REJECTED_BY_MEMORY"
        rec["reasons"].append(
            "MEMCAP markers=%d (the kernel refused to check: a resource "
            "excursion, not a failed proof and not a zero to sum)"
            % len(log["memcap"]))
    elif log["errors"]:
        rec["verdict"] = "REJECTED_COMPILE_ERROR"
        rec["reasons"].append("LOG_ERROR lines=%d first=%r"
                              % (len(log["errors"]), log["errors"][0][1]))
    if log["sorryax_rows"] or log["sorryax_word_hits"]:
        rec["verdict"] = "FAIL"
        rec["reasons"].append("SORRYAX_IN_LOG rows=%d word_hits=%d "
                              "(measured on LOG bytes only)"
                              % (len(log["sorryax_rows"]),
                                 log["sorryax_word_hits"]))
    if log["printed"] == 0 and not log["memcap"]:
        rec["verdict"] = "FAIL"
        rec["reasons"].append("NO_PRINTED_ROWS (0 rows measures nothing and "
                              "is not a zero to sum)")
    if log["duplicates"]:
        rec["soft"].append("DUPLICATE_PRINT_ROWS=%d (a distinct-name ruler "
                           "prints %d)"
                           % (log["duplicates"], log["distinct"]))
    if log["non_row"]:
        rec["flags"].append("NON_ROW_LINES=%d %s (neither row shape: counted "
                            "by no total and by no printed count)"
                            % (len(log["non_row"]),
                               [d["text"] for d in log["non_row"]]))
    if log["prose"]:
        rec["flags"].append("PROSE_SHAPE_LINES=%d lines=%s (a shape word "
                            "without a quoted name is not a row)"
                            % (len(log["prose"]),
                               [d["line"] for d in log["prose"]]))
    if src is None:
        rec["soft"].append("SRC_MISSING (def-row metric UNMEASURED, not 0)")
    else:
        if src["sorry_in_code"] or src["admit_in_code"]:
            rec["verdict"] = "REJECTED_SOURCE_SORRY"
            rec["reasons"].append("SORRY_IN_CODE=%d ADMIT_IN_CODE=%d "
                                  "(comments blanked before the scan)"
                                  % (src["sorry_in_code"],
                                     src["admit_in_code"]))
        bad = {k: v for k, v in src["forbidden_code"].items() if v}
        if bad:
            rec["verdict"] = "REJECTED_FORBIDDEN_CODE"
            rec["reasons"].append("FORBIDDEN_CODE=%s (CODE only)" % bad)
        if src["axiom_decls"] or src["opaque_decls"]:
            rec["verdict"] = "REJECTED_AXIOM_DECL"
            rec["reasons"].append("AXIOM_DECLS=%d OPAQUE_DECLS=%d "
                                  "(the trust base is widened in the source)"
                                  % (src["axiom_decls"],
                                     src["opaque_decls"]))
        if len(src["print_targets"]) > log["printed"]:
            rec["soft"].append("TARGET_SKEW targets=%d printed=%d (a "
                               "declaration was asked for and no row came "
                               "back)" % (len(src["print_targets"]),
                                          log["printed"]))
        printed_names = {r["short"] for r in log["rows"]}
        unprinted = [d["name"] for d in src["def_props"]
                     if d["name"] not in printed_names]
        if unprinted:
            rec["soft"].append("UNPRINTED_DEF_PROP=%s (an obligation with no "
                               "axiom row: the round-29 PASS_PARTIAL case)"
                               % unprinted)
        fake_unprinted = [n for n in src["fake_obligations"]
                          if n not in printed_names]
        if fake_unprinted:
            rec["flags"].append("FAKE_OBLIGATION_UNPRINTED=%s (a `def : Prop "
                                ":= True` printed nowhere would be an unproved "
                                "obligation silent in the record)"
                                % fake_unprinted)
    if rec["metric"].get("measured"):
        m = rec["metric"]
        if m["def_prop_printed"]:
            rec["flags"].append(
                "DEF_PROP_PRINTED=%d %s (an unproved OBLIGATION prints 'does "
                "not depend on any axioms' exactly like an axiom-free "
                "theorem; EXCLUDED from zero-axiom-theorems, verdict "
                "unchanged)" % (m["def_prop_printed"],
                                m["rows_by_kind"][KIND_DEF_PROP]))
        if m["def_other_rows"]:
            rec["flags"].append(
                "DEF_OTHER_PRINTED=%d %s (a `def` has no axioms because it has "
                "no proof; EXCLUDED from zero-axiom-theorems)"
                % (m["def_other_rows"], m["rows_by_kind"][KIND_DEF_OTHER]))
        if m["unmatched"]:
            rec["soft"].append("UNMATCHED_ROWS=%s (a printed name with no "
                               "declaration in this source: the metric is "
                               "incomplete, so no zero-axiom theorem count may "
                               "be quoted for this module)"
                               % m["rows_by_kind"][KIND_UNMATCHED])
        if m["ambiguous"]:
            rec["soft"].append("AMBIGUOUS_ROWS=%s"
                               % m["rows_by_kind"][KIND_AMBIGUOUS])
    if rec["verdict"] in ("PASS", "MISSING") and not rec["reasons"]:
        rec["verdict"] = "PASS_PARTIAL" if rec["soft"] else "PASS"
    return rec


def print_module(rec, rows=False):
    print("MODULE %s" % rec["module"])
    print("  RECORD log=%s lookup=%s src=%s"
          % (rel(rec["log_path"]) if rec["log_path"] else "MISSING",
             rec["log_state"],
             rel(rec["src_path"]) if rec["src_path"] else "MISSING"))
    log = rec["log"]
    if log is None:
        print("  ROW_AUDIT printed=— non_row=— prose=— dup=— (no record)")
        print("  DEFROW prints=— theorem-rows=— def-rows=— "
              "def-Prop-rows-printed=— (UNMEASURED, not 0)")
        print("  MODULE_VERDICT %s = %s" % (rec["module"], rec["verdict"]))
        return
    print("  ROW_AUDIT module=%s printed=%d = %d `depends on axioms: [...]` + "
          "%d `does not depend on any axioms` zero=%d distinct=%d dup=%d "
          "non_row=%d prose=%d log_bytes=%d log_md5=%s"
          % (rec["module"], log["printed"], len(log["list_rows"]),
             len(log["zero_rows"]), len(log["zero_rows"]), log["distinct"],
             log["duplicates"], len(log["non_row"]), len(log["prose"]),
             rec.get("log_bytes", 0), rec.get("log_md5", "-")))
    pv = rec.get("provenance") or dict(state="NO_RECORD", line=None,
                                       text="", label="UNDECLARED")
    print("  PROVENANCE row_label=%s readme_state=%s readme_line=%s "
          "readme_heading_label=%s quote=%r (a label in a text file, never a "
          "byte measurement; the heading label is quoted, not applied)"
          % (pv["label"], pv["state"], pv["line"],
             pv.get("heading", "none"), pv["text"]))
    print("  ROW_AUDIT_CHOICE rows=%d of %d (measured from the log; "
          "`Classical.choice` is an ALLOWED axiom)" %
          (len(log["choice_rows"]), log["printed"]))
    print("  ROW_AUDIT_SORRYAX rows=%d word_hits=%d (LOG bytes only)"
          % (len(log["sorryax_rows"]), log["sorryax_word_hits"]))
    if log["non_row"]:
        print("  ROW_AUDIT_NON_ROW n=%d items=%s (neither row shape; counted "
              "by no total)"
              % (len(log["non_row"]), [d["text"] for d in log["non_row"]]))
    if log["prose"]:
        print("  ROW_AUDIT_PROSE_SHAPE n=%d lines=%s"
              % (len(log["prose"]), [d["line"] for d in log["prose"]]))
    m = rec["metric"]
    if not m.get("measured"):
        print("  DEFROW prints=%d theorem-rows=— def-rows=— "
              "def-Prop-rows-printed=— (source absent: UNMEASURED, not 0)"
              % log["printed"])
    else:
        print("  DEFROW prints=%d distinct=%d theorem-rows=%d def-rows=%d "
              "(def-Prop-rows-printed=%d + def-other-rows=%d) "
              "abbrev-rows=%d unmatched=%d ambiguous=%d"
              % (m["prints"], m["distinct"], m["theorem_rows"],
                 m["def_rows"], m["def_prop_rows"], m["def_other_rows"],
                 m["abbrev_rows"], m["unmatched"], m["ambiguous"]))
        print("  DEFROW_ZERO_AXIOM zero-axiom-rows=%d zero-axiom-theorems=%d "
              "def-Prop-rows-in-zero=%d def-other-rows-in-zero=%d "
              "abbrev-rows-in-zero=%d unmatched-in-zero=%d excluded-from-"
              "theorem-count=%d"
              % (m["zero_total"], m["zero_theorems"], m["zero_def_prop"],
                 m["zero_def_other"], m["zero_abbrev"], m["zero_unmatched"],
                 m["zero_total"] - m["zero_theorems"]))
        if m["def_rows"]:
            print("  DEFROW_NAMES def-Prop=%s def-other=%s fake-body-printed=%s"
                  % (m["rows_by_kind"][KIND_DEF_PROP],
                     m["rows_by_kind"][KIND_DEF_OTHER], m["fake_printed"]))
        print("  DEFROW_RULE printed-def-is-not-an-axiom-free-theorem=ENFORCED "
              "excluded=%d (a `def` prints 'does not depend on any axioms' "
              "because it has no proof, not because it has no axioms)"
              % (m["zero_total"] - m["zero_theorems"]))
    src = rec["src"]
    if src is not None:
        print("  SOURCE md5=%s lines=%d bytes=%d theorems=%d defs=%d abbrevs=%d "
              "print_targets=%d"
              % (src["md5"], src["lines"], src["n_bytes"], len(src["theorems"]),
                 len(src["defs"]), len(src["abbrevs"]),
                 len(src["print_targets"])))
        print("  SOURCE_SORRY in_code=%d admit_in_code=%d raw_hits=%d "
              "(comments and string literals BLANKED before the scan, so a "
              "docstring mentioning `sorry` is not a hit)"
              % (src["sorry_in_code"], src["admit_in_code"],
                 src["sorry_in_raw"]))
        print("  SOURCE_DEF_PROP n=%d names=%s"
              % (len(src["def_props"]), [d["name"] for d in src["def_props"]]))
        if src["fake_obligations"]:
            print("  SOURCE_FAKE_OBLIGATION names=%s (a `def : Prop := True` "
                  "is a verdict input, not a flag)" %
                  src["fake_obligations"])
    for f in rec["flags"]:
        print("  FLAG %s" % f)
    for f in rec["soft"]:
        print("  PARTIAL %s" % f)
    for r in rec["reasons"]:
        print("  REASON %s" % r)
    if rows:
        for d in (log["non_row"] or []):
            print("  NON_ROW line=%d text=%r" % (d["line"], d["text"]))
    print("  MODULE_VERDICT %s = %s" % (rec["module"], rec["verdict"]))


# --------------------------------------------------------------------------- #
# 6. the four-name aggregate and the Σ
# --------------------------------------------------------------------------- #
def aggregate(recs):
    part = dict(all_pass=0, partial=0, rejected=0, failed=0, missing=0)
    worst = []
    for r in recs:
        v = r["verdict"]
        if v == "PASS":
            part["all_pass"] += 1
        elif v == "PASS_PARTIAL":
            part["partial"] += 1
        elif v.startswith("REJECTED"):
            part["rejected"] += 1
        elif v == "MISSING":
            part["missing"] += 1
        else:
            part["failed"] += 1
            worst.append((r["module"], v))
    present = len(recs) - part["missing"]
    if part["failed"] or present == 0:
        name = "FAIL"
    elif part["rejected"]:
        name = "REJECTED_PRESENT"
    elif part["partial"]:
        name = "PARTIAL_PRESENT"
    else:
        name = "ALL_PASS"
    return dict(partition=part, name=name, present=present, worst=worst)


def print_aggregate(recs):
    agg = aggregate(recs)
    p = agg["partition"]
    print("AGGREGATE_PARTITION all_pass=%d partial=%d rejected=%d failed=%d "
          "missing=%d (modules=%d present=%d)"
          % (p["all_pass"], p["partial"], p["rejected"], p["failed"],
             p["missing"], len(recs), agg["present"]))
    print("AGGREGATE_FOUR_NAMES=ALL_PASS|PARTIAL_PRESENT|REJECTED_PRESENT|FAIL "
          "severity=FAIL>REJECTED_PRESENT>PARTIAL_PRESENT>ALL_PASS "
          "computed_from=AGGREGATE_PARTITION")
    worst_mod = [r for r in recs if r["verdict"] not in ("PASS", "MISSING")]
    if worst_mod:
        print("AGGREGATE_REASON=%s"
              % ", ".join("%s=%s" % (r["module"], r["verdict"])
                          for r in worst_mod))
    if p["missing"]:
        print("MISSING=%d (no record: not a FAIL and not evidence; named, "
              "never silently skipped)"
              % p["missing"])
    print("GATE_VERDICT=%s  (aggregate)" % agg["name"])
    if agg["name"] != "FAIL" and p["failed"] == 0:
        print("AGGREGATE_WART_CHECK worst_per_module_verdict_is_not_FAIL=yes "
              "(the round-29 defect: a batch whose worst module is "
              "PASS_PARTIAL must not print FAIL)")
    return agg


def sigma(recs):
    inc = [r for r in recs
           if r["verdict"] in ("PASS", "PASS_PARTIAL") and r["log"] is not None]
    exc = [r for r in recs if r not in inc]
    unmeasured = [r for r in inc if not r["metric"].get("measured")]
    tot = dict(printed=0, theorem_rows=0, def_rows=0, zero_rows=0,
               zero_theorems=0, zero_def_prop=0, choice_rows=0)
    for r in inc:
        tot["printed"] += r["log"]["printed"]
        tot["zero_rows"] += len(r["log"]["zero_rows"])
        tot["choice_rows"] += len(r["log"]["choice_rows"])
        if r["metric"].get("measured"):
            tot["theorem_rows"] += r["metric"]["theorem_rows"]
            tot["def_rows"] += r["metric"]["def_rows"]
            tot["zero_theorems"] += r["metric"]["zero_theorems"]
            tot["zero_def_prop"] += r["metric"]["zero_def_prop"]
    return dict(included=inc, excluded=exc, unmeasured=unmeasured, totals=tot)


def print_sigma(recs):
    s = sigma(recs)
    t = s["totals"]
    print("SIGMA included=%d excluded=%d unmeasured=%d"
          % (len(s["included"]), len(s["excluded"]), len(s["unmeasured"])))
    for r in s["excluded"]:
        print("SIGMA_EXCLUDED module=%s verdict=%s (enters no total)"
              % (r["module"], r["verdict"]))
    for r in s["unmeasured"]:
        print("SIGMA_UNMEASURED module=%s field=defrow why=SRC_MISSING"
              % r["module"])
    if s["unmeasured"]:
        print("SIGMA_TOTALS=WITHHELD (every included cell must be measured "
              "before a Σ is printed; the per-module numbers above are still "
              "measurements and may be quoted one by one)")
        return s
    print("SIGMA_TOTALS printed=%d theorem-rows=%d def-rows=%d "
          "def-Prop-rows=%d zero-axiom-rows=%d AXIOM-FREE-THEOREMS=%d "
          "choice-rows=%d"
          % (t["printed"], t["theorem_rows"], t["def_rows"],
             t["zero_def_prop"], t["zero_rows"], t["zero_theorems"],
             t["choice_rows"]))
    print("SIGMA_DEFROW_RULE zero-axiom-rows %d = %d theorems + %d def rows; a "
          "Σ that printed %d axiom-free theorems would be counting "
          "definitions and unproved obligations as proofs"
          % (t["zero_rows"], t["zero_theorems"], t["zero_rows"] - t["zero_theorems"],
             t["zero_rows"]))
    return s


# --------------------------------------------------------------------------- #
# 7. `--fix-move`: a rename, byte-checked, age-guarded, idempotent
# --------------------------------------------------------------------------- #
STRAY_NAMES = ("gate_%s.log", "lead_gate_%s.log")


def move_candidates(modules, archive, stray_dirs, min_age):
    out = []
    for mod in modules:
        dest = os.path.join(archive, "gate_%s.log" % mod)
        if os.path.exists(dest):
            out.append(dict(module=mod, stray=None, dest=dest,
                            action="NOOP", why="DEST_PRESENT"))
            continue
        found = None
        for d in stray_dirs:
            for pat in STRAY_NAMES:
                p = os.path.join(abspath(d), pat % mod)
                if os.path.exists(p) and os.path.abspath(p) != os.path.abspath(dest):
                    found = p
                    break
            if found:
                break
        if not found:
            out.append(dict(module=mod, stray=None, dest=dest,
                            action="NOOP", why="NO_STRAY"))
            continue
        try:
            age = time.time() - os.path.getmtime(found)
        except OSError:
            age = None
        if min_age and age is not None and age < min_age:
            out.append(dict(module=mod, stray=found, dest=dest,
                            action="REFUSED",
                            why="YOUNG age=%.0fs < min_age=%ds"
                                % (age, min_age)))
            continue
        out.append(dict(module=mod, stray=found, dest=dest, action="MOVE",
                        why="STRAY age=%.0fs" % (age if age is not None
                                                 else -1)))
    return out


def fix_move(modules, archive, stray_dirs=("/tmp",), dry_run=False,
             min_age=60, quiet=False):
    say = (lambda *a: None) if quiet else print
    say("FIX_MOVE archive=%s modules=%d dry_run=%s min_age=%ds "
        "(a RENAME, never a delete; a second run must move 0)"
        % (rel(abspath(archive)), len(modules),
           "yes" if dry_run else "no", min_age))
    cands = move_candidates(modules, archive, stray_dirs, min_age)
    moved, refused = 0, 0
    for c in cands:
        if c["action"] == "MOVE":
            before = md5_file(c["stray"])
            size_before = os.path.getsize(c["stray"])
            if not dry_run:
                os.makedirs(archive, exist_ok=True)
                os.rename(c["stray"], c["dest"])
                after = md5_file(c["dest"])
                preserved = (before == after
                             and size_before == os.path.getsize(c["dest"]))
            else:
                after, preserved = before, True
            moved += 1
            say("FIX_MOVE_ITEM module=%s from=%s to=%s md5_before=%s "
                "md5_after=%s BYTES_PRESERVED=%s"
                % (c["module"], rel(c["stray"]), rel(c["dest"]), before,
                   after, "yes" if preserved else "NO"))
        elif c["action"] == "REFUSED":
            refused += 1
            say("FIX_MOVE_REFUSED module=%s stray=%s why=%s (never raced: a "
                "file a compile may still be writing)"
                % (c["module"], rel(c["stray"]), c["why"]))
        else:
            say("FIX_MOVE_NOOP module=%s why=%s" % (c["module"], c["why"]))
    eligible = sum(1 for c in cands if c["action"] == "MOVE")
    say("FIX_MOVE_SUMMARY moved=%d eligible=%d refused=%d dry_run=%s"
        % (moved, eligible, refused, "yes" if dry_run else "no"))
    return dict(moved=moved, eligible=eligible, refused=refused,
                dry_run=dry_run, items=cands)


# --------------------------------------------------------------------------- #
# 8. AST audit of THIS file: no process, no dynamic evaluation
# --------------------------------------------------------------------------- #
SPAWN_NODES = ("subprocess", "Popen", "system", "popen", "spawnv", "fork",
               "execv", "runpy", "exec_module")


def ast_audit(source_text, path):
    tree = ast.parse(source_text)
    c = dict(subprocess=0, os_system=0, eval=0, exec=0, compile=0,
             import_=0, spawn_other=0, imports_subprocess=0)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in ("subprocess", "runpy", "pty",
                                            "multiprocessing", "asyncio"):
                    c["imports_subprocess"] += 1
                if a.name.split(".")[0] == "os":
                    c["import_"] += 1
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in ("subprocess", "runpy", "pty", "multiprocessing"):
                c["imports_subprocess"] += 1
        elif isinstance(node, ast.Call):
            f = node.func
            if isinstance(f, ast.Attribute):
                base = f.value.id if isinstance(f.value, ast.Name) else ""
                if base == "subprocess":
                    c["subprocess"] += 1
                if base == "os" and f.attr in ("system", "popen", "fork",
                                               "spawnv", "execv"):
                    c["os_system"] += 1
                if f.attr in ("exec_module",):
                    c["spawn_other"] += 1
            elif isinstance(f, ast.Name):
                if f.id == "eval":
                    c["eval"] += 1
                elif f.id == "exec":
                    c["exec"] += 1
                elif f.id == "compile":
                    c["compile"] += 1
                elif f.id in ("__import__",):
                    c["import_"] += 1
    sub = sum(1 for n in ast.walk(tree)
              if isinstance(n, ast.Attribute)
              and getattr(n.value, "id", "") == "subprocess")
    blob = source_text.encode("utf-8")
    return dict(path=path, md5=md5_bytes(blob), lines=n_lines(blob),
                bytes=len(blob), subprocess=c["subprocess"] + sub,
                subprocess_run=c["subprocess"], os_system=c["os_system"],
                eval=c["eval"], exec=c["exec"], compile=c["compile"],
                imports_subprocess=c["imports_subprocess"],
                spawn_other=c["spawn_other"],
                other=c["os_system"] + c["eval"] + c["exec"] + c["compile"]
                + c["imports_subprocess"] + c["spawn_other"])


def print_ast_audit(sa):
    print("AST_AUDIT tool=%s md5=%s lines=%d bytes=%d"
          % (sa["path"], sa["md5"], sa["lines"], sa["bytes"]))
    print("AST_AUDIT_ALLOWED subprocess=%d subprocess_run=%d os.system=%d "
          "eval=%d exec=%d compile=%d imports_of_spawn_modules=%d other=%d "
          "(this tool starts ZERO processes; round 38 spent one on `wc -l`, "
          "round 39 computes the same number from newline bytes)"
          % (sa["subprocess"], sa["subprocess_run"], sa["os_system"],
             sa["eval"], sa["exec"], sa["compile"], sa["imports_subprocess"],
             sa["other"]))
    print("AST_AUDIT_OK=%s (a build, a Lean invocation or a dynamic call "
          "cannot hide in this file)"
          % ("yes" if (sa["subprocess"] == 0 and sa["other"] == 0) else "NO"))


def predecessor_pin():
    p = abspath(PRED_REL)
    if not os.path.exists(p):
        return dict(pinned=False, md5="-", lines=0, bytes=0, state="ABSENT")
    blob = read_bytes(p)
    md5 = md5_bytes(blob)
    pinned = (md5 == PRED_MD5 and n_lines(blob) == PRED_LINES
              and len(blob) == PRED_BYTES)
    return dict(pinned=pinned, md5=md5, lines=n_lines(blob), bytes=len(blob),
                state="PIN=yes" if pinned else "PIN=NO")


def print_predecessor(pin):
    print("PREDECESSOR tool=%s md5=%s lines=%d bytes=%d %s "
          "(hashed, never imported and never executed)"
          % (PRED_REL, pin["md5"], pin["lines"], pin["bytes"], pin["state"]))


# --------------------------------------------------------------------------- #
# 9. self-test fixtures
# --------------------------------------------------------------------------- #
SRC_FIXTURE = """import LangtonsAnt.Basic
/-
  a block comment that says sorry and admit and native_decide
  /- nested: sorry -/
-/
/-- docstring: this file contains no `sorry` and no `admit` -/

-- a line comment with sorry and admit after the dashes

def s39_open (n : Nat) : Prop := n = n + 0

def s39_threshold (n : Nat) : Nat := n + 1

theorem s39_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s39_open
#print axioms s39_threshold
#print axioms s39_witness
"""

# THE round-39 defect in miniature: a `def : Prop` and a `def : Nat` both print
# "does not depend on any axioms".  A naive zero-axiom counter prints 2.
LOG_FIXTURE = (
    "'LangtonsAnt.S39.s39_open' does not depend on any axioms\n"
    "'LangtonsAnt.S39.s39_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S39.s39_witness' depends on axioms: [propext, Quot.sound]\n")

LOG_FIXTURE_SORRY = (
    "'LangtonsAnt.S39.s39_open' depends on axioms: [sorryAx]\n"
    "'LangtonsAnt.S39.s39_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S39.s39_witness' depends on axioms: [propext, Quot.sound]\n")

SRC_FIXTURE_LEAKY = SRC_FIXTURE.replace(
    "theorem s39_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9",
    "theorem s39_witness : \u2203 n : Nat, n + 1 = 2 := by sorry")

# The SAME log, the SAME name, a DIFFERENT declaration kind: `s39_threshold`
# becomes a theorem.  This is the round-39 metric's own flip control.
SRC_FIXTURE_THEOREM = SRC_FIXTURE.replace(
    "def s39_threshold (n : Nat) : Nat := n + 1",
    "theorem s39_threshold : 1 + 1 = 2 := rfl")

# Deceptive result types: none of these is a `def : Prop` obligation.  The
# round-29 head test (`head[:4] == "Prop"`) accepted the first two.
SRC_FIXTURE_NOTPROP = """import LangtonsAnt.Basic

def s39_arrow (p : Prop) : Prop \u2192 Prop := fun q => q

def s39_list : List Prop := []

def s39_nat (n : Nat) : Nat \u2192 Prop := fun k => k = n

def s39_propx : PropX := trivial

theorem s39_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s39_witness
"""

SRC_FIXTURE_MEMCAP = """import LangtonsAnt.Basic

def s39_open (n : Nat) : Prop := n = n + 0

theorem s39_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s39_open
#print axioms s39_witness
"""

LOG_FIXTURE_MEMCAP = (
    "S39Fixture.lean:1:1: error: (kernel) excessive memory consumption "
    "detected\n"
    "S39Fixture.lean:2:1: error: (kernel) excessive memory consumption "
    "detected\n"
    "S39Fixture.lean:3:1: error: maximum number of errors (100; from option "
    "`maxErrors`) reached, exiting\n")

# The three bare numeral lines CaseI103's log opens with (real bytes, quoted
# here so a CONTROL can run without a repository file; the real file is used by
# `pos_casei103_non_row` when it is present).
LOG_FIXTURE_NUMERALS = (
    "10\n10\n20\n"
    "'LangtonsAnt.S39.s39_open' does not depend on any axioms\n"
    "'LangtonsAnt.S39.s39_witness' depends on axioms: [propext]\n")


def _w(path, text):
    d = os.path.dirname(path)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def mkfix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S39Fixture",
          archive=None):
    d = os.path.join(tmp, tag)
    arch = archive or os.path.join(d, "arch")
    _w(os.path.join(arch, "gate_%s.log" % module), logtext)
    _w(os.path.join(d, "src", module + ".lean"), srctext)
    return dict(archive=arch, src=os.path.join(d, "src", module + ".lean"),
                module=module)


def audit_fix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S39Fixture"):
    f = mkfix(tmp, tag, logtext, srctext, module)
    return audit_module(module, f["archive"], src_hint=f["src"])


def naive_def_prop_names(code):
    """Round 29's ruler: `^def \\w+ *: *Prop`.  Kept ONLY as a control."""
    return set(re.findall(
        r"(?m)^[ \t]*def[ \t]+([A-Za-z0-9_]+)[ \t]*:[ \t]*Prop", code))


# --------------------------------------------------------------------------- #
# 10. the self-test: 12 positive + 10 negative controls
# --------------------------------------------------------------------------- #
def selftest():
    cases = []

    def add(kind, name, expect, fn, mode="EQ", literal=True, skip_if=None):
        cases.append(dict(kind=kind, name=name, expect=expect, fn=fn,
                          mode=mode, literal=literal, skip_if=skip_if))

    def add_neg(name, expect, fn, mode="EQ", literal=True, skip_if=None):
        add("NEG", name, expect, fn, mode=mode, literal=literal,
            skip_if=skip_if)

    def add_pos(name, expect, fn, mode="EQ", literal=True, skip_if=None):
        add("POS", name, expect, fn, mode=mode, literal=literal,
            skip_if=skip_if)

    def missing(key):
        p = abspath(REG[key])
        if os.path.exists(p):
            return None
        return "input absent: %s" % REG[key]

    tmp = tempfile.mkdtemp(prefix="gate39-")
    try:
        clean = audit_fix(tmp, "clean", LOG_FIXTURE)
        drained = audit_fix(tmp, "sorrylog", LOG_FIXTURE_SORRY)
        leaky = audit_fix(tmp, "leaky", LOG_FIXTURE, SRC_FIXTURE_LEAKY)
        memc = audit_fix(tmp, "memcap", LOG_FIXTURE_MEMCAP,
                         SRC_FIXTURE_MEMCAP)
        numerals = audit_fix(tmp, "numerals", LOG_FIXTURE_NUMERALS)
        theotwin = audit_fix(tmp, "theotwin", LOG_FIXTURE, SRC_FIXTURE_THEOREM)
        notprop = audit_fix(tmp, "notprop", LOG_FIXTURE, SRC_FIXTURE_NOTPROP)
        empty_dir = os.path.join(tmp, "nodir")
        gone = audit_module("S39AbsentModule", empty_dir,
                            src_hint=None, src_dirs=("nowhere",))

        # ---------------- real-byte inputs (read before the controls) ----- #
        r148_metric = None
        if not missing("r148_log") and not missing("r148_src"):
            r148_log = parse_log(read_text(abspath(REG["r148_log"])))
            r148_src = scan_source(abspath(REG["r148_src"]))
            r148_metric = defrow_metric(r148_log, r148_src)
        c103_log = None
        if not missing("casei103_log"):
            c103_log = parse_log(read_text(abspath(REG["casei103_log"])))
        a310_doc = None
        a310_metric = None
        if not missing("a310_src"):
            a310_src_scan = scan_source(abspath(REG["a310_src"]))
            a310_doc = docstring_break_audit(a310_src_scan)
        a310_log = None
        if not missing("a310_log"):
            a310_log = parse_log(read_text(abspath(REG["a310_log"])))
            if a310_metric is None and not missing("a310_src"):
                a310_metric = defrow_metric(a310_log, a310_src_scan)
        s102 = None
        if not missing("s102_src"):
            s102 = scan_source(abspath(REG["s102_src"]))
        s98 = None
        if not missing("s98_src"):
            s98 = scan_source(abspath(REG["s98_src"]))

        # ================= POSITIVE controls ============================== #
        # (a) fixed regression 1: Round148's printed def rows, from real bytes.
        add_pos("pos_r148_defrow_metric", "26/23/3/2/18/15",
                lambda: "%d/%d/%d/%d/%d/%d" % (
                    r148_metric["prints"], r148_metric["theorem_rows"],
                    r148_metric["def_rows"], r148_metric["def_prop_rows"],
                    r148_metric["zero_total"], r148_metric["zero_theorems"]),
                skip_if=missing("r148_log") or missing("r148_src"))
        add_pos("pos_r148_defrow_names",
                "r148_blank_dominates;r148_cross_word_global_open|"
                "r148_threshold_def",
                lambda: "%s|%s" % (
                    ";".join(r148_metric["rows_by_kind"][KIND_DEF_PROP]),
                    ";".join(r148_metric["rows_by_kind"][KIND_DEF_OTHER])),
                skip_if=missing("r148_log") or missing("r148_src"))
        # The corrigendum's own number (16) must be UNREACHABLE: 18 rows - 3
        # def rows = 15.  This is the NEG control below, asserted by inequality.
        add_neg("neg_r148_zero_theorems_is_not_sixteen", "16",
                lambda: str(r148_metric["zero_theorems"]), mode="NE",
                skip_if=missing("r148_log") or missing("r148_src"))

        # (b) fixed regression 2: CaseI103's three bare numeral lines.
        add_pos("pos_casei103_non_row", "56/3/10|10|20",
                lambda: "%d/%d/%s" % (
                    c103_log["printed"], len(c103_log["non_row"]),
                    "|".join(d["text"] for d in c103_log["non_row"])),
                skip_if=missing("casei103_log"))
        add_neg("neg_casei103_line_count_is_not_printed", "59",
                lambda: str(c103_log["printed"]), mode="NE",
                skip_if=missing("casei103_log"))

        # (c) fixed regression 3: A310's docstring `L = 11` vs name `L12`.
        add_pos("pos_a310_doc_vs_name", "CONFUSABLE/11/12/1",
                lambda: "%s/%d/%d/%d" % (
                    a310_doc["state"], a310_doc["pairs"][0]["doc_L"],
                    a310_doc["pairs"][0]["name_L"],
                    a310_doc["pairs"][0]["delta"]),
                skip_if=missing("a310_src"))
        add_neg("neg_a310_docstring_does_not_agree", "agree",
                lambda: "agree" if a310_doc["state"] == "CONFUSABLE"
                and a310_doc["pairs"][0]["doc_L"] ==
                a310_doc["pairs"][0]["name_L"] else "disagree", mode="NE",
                skip_if=missing("a310_src"))
        add_pos("pos_a310_defrow", "134/134/0",
                lambda: "%d/%d/%d" % (
                    a310_metric["prints"], a310_metric["theorem_rows"],
                    a310_metric["def_rows"]),
                skip_if=missing("a310_log") or missing("a310_src"))

        # parameterised `def ... : Prop`: the two round-30 regressions
        add_pos("pos_parameterised_def_prop_s102", "DEF_PROP:s102_decides",
                lambda: ",".join("DEF_PROP:%s" % d["name"]
                                 for d in s102["def_props"]
                                 if d["name"] == "s102_decides") or "MISSED",
                skip_if=missing("s102_src"))
        add_pos("pos_parameterised_def_prop_botflux",
                "DEF_PROP:BotFluxOccupied",
                lambda: ",".join("DEF_PROP:%s" % d["name"]
                                 for d in s98["def_props"]
                                 if d["name"] == "BotFluxOccupied") or "MISSED",
                skip_if=missing("s98_src"))
        add_pos("pos_naive_ruler_misses_both", "missed_both",
                lambda: "missed_both" if not (
                    {"s102_decides"} & naive_def_prop_names(s102["code"])
                    or {"BotFluxOccupied"} & naive_def_prop_names(s98["code"]))
                else "naive_ruler_would_have_found_it",
                skip_if=missing("s102_src") or missing("s98_src"))

        # the round-39 metric in miniature, on a synthetic record
        add_pos("pos_def_row_is_not_axiom_free_theorem", "2/0",
                lambda: "%d/%d" % (clean["metric"]["zero_total"],
                                   clean["metric"]["zero_theorems"]))
        add_pos("pos_def_row_split", "def-Prop=1 def-other=1",
                lambda: "def-Prop=%d def-other=%d" % (
                    clean["metric"]["def_prop_rows"],
                    clean["metric"]["def_other_rows"]))

        # de-commented scan: the fixture's comments contain both words
        add_pos("pos_decomment_scan", "0/0/4/3",
                lambda: "%d/%d/%d/%d" % (
                    clean["src"]["sorry_in_code"], clean["src"]["admit_in_code"],
                    clean["src"]["sorry_in_raw"], clean["src"]["admit_in_raw"]))

        # `sorryAx` in the log with a clean source is a FAIL
        add_pos("pos_log_sorryax_with_clean_source", "FAIL/1/0",
                lambda: "%s/%d/%d" % (
                    drained["verdict"], len(drained["log"]["sorryax_rows"]),
                    drained["src"]["sorry_in_code"]))

        # the four-name aggregate computes its word from the partition
        recs = [clean, gone, memc]
        add_pos("pos_aggregate_partition", "1/0/1/0/1=REJECTED_PRESENT",
                lambda: "%d/%d/%d/%d/%d=%s" % (
                    aggregate(recs)["partition"]["all_pass"],
                    aggregate(recs)["partition"]["partial"],
                    aggregate(recs)["partition"]["rejected"],
                    aggregate(recs)["partition"]["failed"],
                    aggregate(recs)["partition"]["missing"],
                    aggregate(recs)["name"]))

        # `--fix-move` on a temp archive: run 1 moves, run 2 moves nothing
        stray = os.path.join(tmp, "stray")
        _w(os.path.join(stray, "gate_S39Fixture.log"), LOG_FIXTURE)
        md5_before = md5_file(os.path.join(stray, "gate_S39Fixture.log"))
        dest_dir = os.path.join(tmp, "fixed", "arch")
        run1 = fix_move(["S39Fixture"], dest_dir, stray_dirs=(stray,),
                        min_age=0, quiet=True)
        run2 = fix_move(["S39Fixture"], dest_dir, stray_dirs=(stray,),
                        min_age=0, quiet=True)
        add_pos("pos_fixmove_first_run", "1/1/0",
                lambda: "%d/%d/%d" % (run1["moved"], run1["eligible"],
                                      run1["refused"]))
        add_neg("neg_fixmove_second_run_moves_nothing", "1",
                lambda: str(run2["moved"]), mode="NE")
        add_pos("pos_fixmove_bytes_preserved", md5_before,
                lambda: md5_file(os.path.join(dest_dir,
                                              "gate_S39Fixture.log")))
        young = os.path.join(tmp, "young")
        _w(os.path.join(young, "gate_S39Young.log"), LOG_FIXTURE)
        guard = fix_move(["S39Young"], os.path.join(tmp, "young_arch"),
                         stray_dirs=(young,), min_age=3600, quiet=True)
        add_pos("pos_fixmove_refuses_a_young_file", "REFUSED/0",
                lambda: "%s/%d" % (
                    "REFUSED" if guard["refused"] == 1 else "MOVED",
                    guard["moved"]))

        # ================= NEGATIVE controls ============================== #
        add_neg("neg_comment_sorry_is_not_code", "2",
                lambda: str(clean["src"]["sorry_in_code"]), mode="NE")
        add_neg("neg_clean_log_is_not_fail", "FAIL",
                lambda: clean["verdict"], mode="NE")
        add_neg("neg_leaky_source_is_not_pass", "PASS",
                lambda: leaky["verdict"], mode="NE")
        add_neg("neg_memcap_is_not_a_theorem_failure", "FAIL",
                lambda: memc["verdict"], mode="NE")
        add_pos("pos_numeral_lines_are_not_rows", "2/5",
                lambda: "%d/%d" % (numerals["log"]["printed"],
                                   numerals["log"]["lines"]))
        add_neg("neg_absent_record_is_not_pass", "PASS",
                lambda: gone["verdict"], mode="NE")
        add_neg("neg_def_prop_row_is_not_in_theorem_rows", "yes",
                lambda: "yes" if "r148_blank_dominates" in
                (r148_metric or {}).get("rows_by_kind", {}).get(
                    KIND_THEOREM, []) else "no", mode="NE",
                skip_if=missing("r148_log") or missing("r148_src"))
        add_neg("neg_sigma_does_not_count_def_rows_as_theorems", "2",
                lambda: str(sigma([clean])["totals"]["zero_theorems"]),
                mode="NE")
        add_pos("pos_parameterised_ruler_rejects_non_Prop", "none",
                lambda: ",".join(d["name"]
                                 for d in notprop["src"]["def_props"])
                or "none")
        add_pos("pos_duplicate_rows_are_counted_separately", "3/3",
                lambda: "%d/%d" % (parse_log(LOG_FIXTURE + LOG_FIXTURE)
                                   ["duplicates"],
                                   parse_log(LOG_FIXTURE + LOG_FIXTURE)
                                   ["distinct"]))

        # the mutation probe: the ONLY non-literal expectation, and it is the
        # UNMUTATED audit of the same record, named in ARTIFACT_CHECK.
        mutated = audit_fix(tmp, "mut", LOG_FIXTURE.replace(
            "'LangtonsAnt.S39.s39_threshold' does not depend on any axioms\n",
            "'LangtonsAnt.S39.s39_threshold' depends on axioms: [propext]\n"))
        add_neg("neg_artifact_mutation_detected",
                clean["metric"]["zero_total"],
                lambda: mutated["metric"]["zero_total"], mode="NE",
                literal=False)

        # ---------------- run every control ------------------------------- #
        sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
        pin = predecessor_pin()
        print(TIER_LINE)
        print(TIER_TOOL)
        print("ROUND=%s MODE=selftest" % ROUND)
        print_ast_audit(sa)
        print_predecessor(pin)
        print("SELFTEST_FIXTURES=tempdir (the path is deliberately not "
              "printed: a byte-identical second run must not see one)")
        print("SELFTEST_CASE_LIST_BEGIN")
        passed = dict(POS=0, NEG=0)
        failed, skipped = [], []
        for c in cases:
            why = c["skip_if"] if c.get("skip_if") else None
            if why:
                skipped.append(c["name"])
                print("case=%-50s kind=%-3s SKIPPED reason=%s"
                      % (c["name"], c["kind"], why))
                continue
            got = str(c["fn"]())
            if c["mode"] == "NE":
                ok = got != str(c["expect"])
                shown = "!=" + str(c["expect"])
            else:
                ok = got == str(c["expect"])
                shown = str(c["expect"])
            passed[c["kind"]] += 1 if ok else 0
            if not ok:
                failed.append(c["name"])
            print("case=%-50s kind=%-3s %s expected=%s got=%s"
                  % (c["name"], c["kind"], "PASS" if ok else "FAIL", shown,
                     got))
        print("SELFTEST_CASE_LIST_END")

        executed = [c for c in cases if c["name"] not in skipped]
        n_pos = sum(1 for c in executed if c["kind"] == "POS")
        n_neg = sum(1 for c in executed if c["kind"] == "NEG")
        denom = n_pos + n_neg                     # == len(executed)
        total_pass = passed["POS"] + passed["NEG"]
        literal_n = sum(1 for c in executed if c["literal"])
        exempt = [c["name"] for c in executed if not c["literal"]]
        print("SELFTEST_PASS=%d/%d" % (total_pass, denom))
        print("SELFTEST_PASS_FORMAT numerator=%d denominator=%d = P+N = %d+%d; "
              "denominator_is_len_of_controls=%s"
              % (total_pass, denom, n_pos, n_neg,
                 "yes" if denom == len(executed) else "NO"))
        print("positive=%d/%d" % (passed["POS"], n_pos))
        print("negative=%d/%d" % (passed["NEG"], n_neg))
        print("SELFTEST_ROUND30_SHAPE=%d/%d (the WRONG shape -- numerator = "
              "pos_pass, denominator = P+N -- printed only so a reader can see "
              "it is a DIFFERENT string from SELFTEST_PASS=%d/%d; P != N in "
              "this file by construction, so the two cannot be confused)"
              % (passed["POS"], denom, total_pass, denom))
        print("SELFTEST_DENOM_IS_P_PLUS_N=%s P=%d N=%d DENOM=%d"
              % ("yes" if denom == n_pos + n_neg else "NO", n_pos, n_neg, denom))
        print("SELFTEST_CASES=%d POSITIVE=%d NEGATIVE=%d SKIPPED=%d "
              "DISTINCT_NAMES=%d P_NE_N=%s"
              % (len(executed), n_pos, n_neg, len(skipped),
                 len({c["name"] for c in executed}),
                 "yes" if n_pos != n_neg else "NO"))
        if skipped:
            print("SELFTEST_SKIPPED_NAMES=%s (an input file was absent: the "
                  "control is NAMED and excluded from the denominator, never "
                  "silently passed and never silently counted)" % skipped)
        print("ARTIFACT_CHECK literal_expectation_cases=%d/%d exempt=%s "
              "(every expectation is a literal written into this file from "
              "bytes read before the control was written; the mutation probe's "
              "expectation is the UNMUTATED audit of the same record and it is "
              "counted in the denominator)" % (literal_n, len(executed), exempt))
        # Two flips, each changing the COUNTED OBJECT and nothing else:
        #   (a) the same name, declared `theorem` instead of `def`  ->
        #       zero-axiom-theorems moves 0 -> 1
        #   (b) the same name, its axiom set made non-empty in the LOG ->
        #       zero-axiom-rows moves 2 -> 1
        flips = [
            dict(name="declaration_kind_def_to_theorem",
                 changes="source-decl-kind",
                 before=str(clean["metric"]["zero_theorems"]),
                 after=str(theotwin["metric"]["zero_theorems"])),
            dict(name="axiom_set_made_nonempty",
                 changes="log-axiom-set",
                 before=str(clean["metric"]["zero_total"]),
                 after=str(mutated["metric"]["zero_total"])),
        ]
        for f in flips:
            f["moved"] = f["before"] != f["after"]
            print("ARTIFACT_FLIP case=%-32s changes=%-18s before=%-4s "
                  "after=%-4s flipped=%s"
                  % (f["name"], f["changes"], f["before"], f["after"],
                     "yes" if f["moved"] else "NO"))
        print("ARTIFACT_FLIP_CONTROLS=%d/%d (each changes the COUNTED OBJECT "
              "-- a declaration's kind, a log axiom set -- never a label)"
              % (sum(1 for f in flips if f["moved"]), len(flips)))
        det = (json.dumps(clean["metric"]["zero_theorems"], sort_keys=True)
               == json.dumps(audit_fix(tmp, "clean_again",
                                       LOG_FIXTURE)["metric"]["zero_theorems"],
                             sort_keys=True))
        print("SELFTEST_DETERMINISM same_record_audited_twice_equal=%s"
              % ("yes" if det else "NO"))
        print("SELFTEST_ENCODES_ARTIFACT=0")
        print("SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0 (no expectation in "
              "this file is produced by calling the function under test for "
              "its own answer; the one exemption is named above and counted)")
        ok = (not failed) and all(f["moved"] for f in flips) \
            and det and sa["subprocess"] == 0 and sa["other"] == 0 \
            and pin["pinned"]
        if failed:
            print("SELFTEST_FAILURES=%s" % failed)
        if not pin["pinned"]:
            print("SELFTEST_PREDECESSOR_PIN=NO (the pinned predecessor bytes "
                  "moved; the engine named in the header is not the engine on "
                  "disk)")
        print("SELFTEST=%s" % ("OK" if ok else "FAIL"))
        return ok
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# --------------------------------------------------------------------------- #
# 11. modes
# --------------------------------------------------------------------------- #
def manifest_records(modules, archive, quiet=False, rows=False):
    recs = []
    for (mod, src) in modules:
        r = audit_module(mod, abspath(archive), src_hint=src)
        recs.append(r)
        if quiet:
            m = r["metric"]
            print("DEFROW_SUMMARY module=%-34s verdict=%-22s printed=%-4s "
                  "theorem-rows=%-4s def-Prop-rows=%s zero-axiom-theorems=%s "
                  "flags=%d"
                  % (mod, r["verdict"],
                     r["log"]["printed"] if r["log"] else "—",
                     m["theorem_rows"] if m.get("measured") else "—",
                     m["def_prop_rows"] if m.get("measured") else "—",
                     m["zero_theorems"] if m.get("measured") else "—",
                     len(r["flags"])))
        else:
            print_module(r, rows=rows)
    return recs


def parse_modules(spec):
    """`A,B` or `A:path/to/A.lean,B` -- a bare name is searched for."""
    out = []
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if ":" in part:
            name, src = part.split(":", 1)
            out.append((name.strip(), src.strip()))
        else:
            found = find_source(part)
            out.append((part, rel(found) if found else None))
    return out


def run_batch(modules, archive, quiet=False, rows=False):
    recs = manifest_records(modules, archive, quiet=quiet, rows=rows)
    agg = print_aggregate(recs)
    if not quiet:
        print_sigma(recs)
    else:
        s = sigma(recs)
        t = s["totals"]
        if s["unmeasured"]:
            print("SIGMA_TOTALS=WITHHELD unmeasured=%d"
                  % len(s["unmeasured"]))
        else:
            print("SIGMA_TOTALS printed=%d theorem-rows=%d def-rows=%d "
                  "def-Prop-rows=%d zero-axiom-rows=%d "
                  "AXIOM-FREE-THEOREMS=%d choice-rows=%d"
                  % (t["printed"], t["theorem_rows"], t["def_rows"],
                     t["zero_def_prop"], t["zero_rows"], t["zero_theorems"],
                     t["choice_rows"]))
    sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
    pin = predecessor_pin()
    print_predecessor(pin)
    print("AST_AUDIT subprocess=%d os.system=%d eval=%d exec=%d other=%d"
          % (sa["subprocess"], sa["os_system"], sa["eval"], sa["exec"],
             sa["other"]))
    inputs = [r["log_path"] for r in recs if r["log_path"]] + \
             [r["src_path"] for r in recs if r["src_path"]]
    print("INPUT_SNAPSHOT_MD5=%s (names + sizes + md5 of %d inputs; no mtime, "
          "so a second run is identical)" % (snapshot_md5(inputs),
                                             len(inputs)))
    mv = move_candidates([m for (m, _s) in modules], abspath(archive),
                         ("/tmp",), 60)
    print("MOVE_ELIGIBLE=%d (nothing was moved: `--fix-move` is never implied)"
          % sum(1 for c in mv if c["action"] == "MOVE"))
    ok = (agg["name"] == "ALL_PASS") and sa["subprocess"] == 0 \
        and sa["other"] == 0 and pin["pinned"]
    print("ALL_EXIT_RULE=0 iff (GATE_VERDICT==ALL_PASS and AST clean and "
          "predecessor pin yes) -> %s" % ("0" if ok else "1"))
    print("END_RUN round=%s" % ROUND)
    return ok


def log_audit_mode(path):
    p = abspath(path)
    print(TIER_LINE)
    text = read_text(p)
    log = parse_log(text)
    print("LOG_AUDIT path=%s md5=%s lines=%d printed=%d non_row=%d prose=%d "
          "dup=%d" % (rel(p), md5_bytes(text.encode("utf-8")),
                      n_lines(read_bytes(p)), log["printed"],
                      len(log["non_row"]), len(log["prose"]),
                      log["duplicates"]))
    print("LOG_AUDIT_CHOICE rows=%d of %d"
          % (len(log["choice_rows"]), log["printed"]))
    print("LOG_AUDIT_SORRYAX rows=%d word_hits=%d"
          % (len(log["sorryax_rows"]), log["sorryax_word_hits"]))
    for d in log["non_row"]:
        print("LOG_AUDIT_NON_ROW line=%d text=%r" % (d["line"], d["text"]))
    if log["memcap"]:
        print("LOG_AUDIT_MEMORY markers=%d" % len(log["memcap"]))
    verdict = "PASS"
    if log["memcap"]:
        verdict = "REJECTED_BY_MEMORY"
    elif log["errors"]:
        verdict = "REJECTED_COMPILE_ERROR"
    elif log["sorryax_rows"]:
        verdict = "FAIL"
    elif log["printed"] == 0:
        verdict = "FAIL"
    print("LOG_AUDIT_VERDICT=%s" % verdict)
    return verdict == "PASS"


def scan_mode(path, defrows_only=False):
    p = abspath(path)
    print(TIER_LINE)
    src = scan_source(p)
    print("SCAN source=%s md5=%s lines=%d bytes=%d" %
          (rel(p), src["md5"], src["lines"], src["n_bytes"]))
    print("SCAN_TARGETS theorems=%d defs=%d abbrevs=%d print_targets=%d"
          % (len(src["theorems"]), len(src["defs"]), len(src["abbrevs"]),
             len(src["print_targets"])))
    print("SCAN_CODE sorry=%d admit=%d forbidden=%s axiom_decls=%d opaque=%d"
          % (src["sorry_in_code"], src["admit_in_code"],
             {k: v for (k, v) in src["forbidden_code"].items() if v} or "none",
             src["axiom_decls"], src["opaque_decls"]))
    print("SCAN_DEF_PROP n=%d names=%s"
          % (len(src["def_props"]), [d["name"] for d in src["def_props"]]))
    print("SCAN_DEF_PROP_FAKE names=%s (body is exactly `True`: a verdict "
          "input)" % src["fake_obligations"])
    if defrows_only:
        print("SCAN_DEF_OTHER n=%d names=%s"
              % (len(src["def_others"]), src["def_others"]))
        d = docstring_break_audit(src)
        print("SCAN_DOC_VS_NAME state=%s pairs=%s"
              % (d["state"], [(p["doc_L"], p["name_L"], p["delta"])
                              for p in d["pairs"]]))
    return True


def ast_crosscheck_mode():
    p = abspath(SELF_REL)
    sa = ast_audit(read_text(p), SELF_REL)
    print_ast_audit(sa)
    own = n_lines(read_bytes(p))
    print("WC_CROSSCHECK path=%s wc=%d bytecount=%d via_newline_bytes=%s "
          "processes_spawned=0 agree=%s"
          % (SELF_REL, own, os.path.getsize(p),
             "yes" if own == sa["lines"] else "NO",
             "yes" if own == sa["lines"] else "NO"))
    print_predecessor(predecessor_pin())
    print("AST_CROSSCHECK_OK=%s"
          % ("yes" if (own == sa["lines"] and sa["subprocess"] == 0
                       and sa["other"] == 0) else "NO"))
    return own == sa["lines"] and sa["subprocess"] == 0 and sa["other"] == 0


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-39 gate-record audit tool (tier: evidence)")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--modules", default=None,
                    help="comma-separated module names (or Name:path/File.lean)")
    ap.add_argument("--archive", default=None)
    ap.add_argument("--rows", action="store_true")
    ap.add_argument("--log-audit", default=None)
    ap.add_argument("--scan", default=None)
    ap.add_argument("--defrows", default=None)
    ap.add_argument("--ast-crosscheck", action="store_true")
    ap.add_argument("--fix-move", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--min-age", type=int, default=60)
    ap.add_argument("--stray-dir", default="/tmp",
                    help="where a stray record may sit (--fix-move only)")
    args = ap.parse_args(argv)

    if args.ast_crosscheck:
        return 0 if ast_crosscheck_mode() else 1
    if args.scan:
        return 0 if scan_mode(args.scan) else 1
    if args.defrows:
        return 0 if scan_mode(args.defrows, defrows_only=True) else 1
    if args.log_audit:
        return 0 if log_audit_mode(args.log_audit) else 1

    if args.modules:
        modules = parse_modules(args.modules)
        for k, (m, s) in enumerate(modules):
            if s is None:
                modules[k] = (m, None)
    else:
        modules = list(MANIFEST)
    archive = args.archive or DEFAULT_ARCHIVE

    if args.fix_move:
        print(TIER_LINE)
        r = fix_move([m for (m, _s) in modules], archive,
                     stray_dirs=tuple(args.stray_dir.split(",")),
                     dry_run=args.dry_run, min_age=args.min_age)
        return 0 if (r["refused"] == 0) else 1

    if args.selftest:
        return 0 if selftest() else 1

    print(TIER_LINE)
    print("ROUND=%s MODE=%s ARCHIVE=%s modules=%d"
          % (ROUND, "quiet" if args.quiet else "batch", rel(abspath(archive)),
             len(modules)))
    ok = run_batch(modules, archive, quiet=args.quiet, rows=args.rows)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
