#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round40.py -- round-40 lane F8 ("audit tool").  Successor of
`scripts/gate_round39.py` (which stays BYTE-UNCHANGED: md5
6bd9458866e93e47168cbdd1991c5e68, 1995 lines, 90426 bytes; pinned and re-hashed
on every run, never imported and never executed).

TIER: EVIDENCE.  Every line this tool prints is a measurement of bytes on disk
(a compile log, a `.lean` source, an archive directory listing).  `PASS` is a
statement about the consistency of a gate RECORD.  Nothing here is a theorem,
nothing here upgrades evidence to a theorem, and **no file is compiled,
imported or invoked**: this file contains zero process-spawning calls, and its
own AST is audited in every mode (`AST_AUDIT ... subprocess=0 compile=0`).

    SCOPE: this tool compiles nothing and claims no theorem is true.

That sentence is printed by EVERY mode, immediately under the TIER lines.  It
is not decoration: the two detectors added in round 40 (`kernel-oom`,
`le_rfl`) both reason about a compiler that this file never runs.

==========================================================================
WHAT ROUND 40 IS FOR (1): the `def : Prop` class is THREE classes, not one
==========================================================================
Round 39 printed one partial class -- "an UNPRINTED `def : Prop` is a PARTIAL"
-- and that ruler is wrong in both directions.  It fired on a *parameterised
predicate* (a `Prop`-valued function that a theorem applies, which is not an
obligation at all) and it fired on a *declared obligation* (a name whose own
docstring says OPEN, i.e. a gap the file already advertises, which is not a
silent gap).  Round 40 replaces the single class with three, computed from the
declaration head and the docstring bytes -- never from the name's shape:

  (a) NULLARY `def : Prop` whose docstring mentions OPEN / obligation
        -> `DECLARED_OBLIGATION`.
           **NEVER degrades a verdict.**  The file already says it is open; a
           record that degrades here punishes honesty.  Printed as a FLAG.
      NULLARY `def : Prop` with no such docstring
        -> `UNDECLARED_OBLIGATION`.
           Unprinted: still a PARTIAL (the round-29 wart, kept -- an unmarked
           silent gap must not be smoothed over).  Printed: a FLAG only.

  (b) DEFECT PATHS (a real defect, never a silent pass):
        * a PRINTED name with no declaration in the source (`UNMATCHED_ROWS`);
        * an obligation ASSERTED anywhere: a nullary `def : Prop` name that
          appears in the STATEMENT of a `theorem` / `lemma` / `example`.
          If that obligation's docstring also says OPEN, the file contradicts
          itself and the defect is labelled
          `OBLIGATION_ASSERTED_CONTRADICTS_OPEN_DECLARATION`.
      A defect path forces the module verdict to be at most `PASS_PARTIAL`:
      never `PASS`.  It never forces `FAIL` either -- this tool cannot see
      whether the proof is valid, and a wrong verdict is worse than a cautious
      one.

  (c) PARAMETERISED `def ... : Prop` (at least one binder group before the
      result `: Prop`)
        -> `PREDICATE` (used by some theorem) -- EXCLUDED from the partial
           class, printed as a FLAG;
        -> `PREDICATE_UNUSED` (no theorem mentions it) -- kept in the partial
           class when unprinted, because nothing in the file vouches for it.

The false positive that motivated the split, re-measured from real bytes on
every run (`--all`, module `CaseI105Family18Q8ClauseTable`):

    ci105Band0Holds                       parameterised PREDICATE  `(t : Int)`
                                          asserted by theorem
                                          `ci105_band0_all_hold_4`
    ci105_step_open_obligation            NULLARY DECLARED_OBLIGATION (doc: OPEN)
    ci105_no_drift_open_obligation        NULLARY DECLARED_OBLIGATION (doc: OPEN)
    ci105_q8_full_linear_excess_open_obligation
                                          NULLARY DECLARED_OBLIGATION (doc: OPEN)

Round 39 degraded this module to `PASS_PARTIAL` naming all FOUR as
"an obligation with no axiom row".  Round 40 degrades it by ZERO names and the
module is `PASS`: three names are advertised-open obligations and one is not an
obligation.  The metric did not get weaker -- it got specific, and the number
it prints (`degrades=0`) is checkable against the printed class lists.

`r149_unicyclic_revisit_le_one_open` (Round149) and the three `ci105_*` names
are genuine NULLARY obligations (no binders before the final `: Prop`) and each
docstring says OPEN; they are `DECLARED_OBLIGATION` for exactly that reason,
measured, not inferred from the `_open` suffix.

==========================================================================
WHAT ROUND 40 IS FOR (2): the kernel memory cap is its own axis
==========================================================================
`persist-a-width/A314CutFreeEightThirteen.lean` FAILED the Lead gate
(`research/gate-logs-2026-12-10-round39/gate_A314.log`, md5
523936c234a8bc763bfcf161fac5b55b, 6017 bytes, 77 lines):

    EXIT=1 wall=12s
    25 error lines  = 22 `(kernel) excessive memory consumption detected`
                    + 1  `No goals to be solved`
                    + 1  `Tactic `constructor` failed`
                    + 1  `error(lean.unknownIdentifier): Unknown identifier `le_rfl``
    7 printed rows carry `sorryAx`   (the source contains no `sorry` at all)
    23 complete printed rows, 26 row STARTS (3 rows wrapped by
       `set_option format.width 200`)

Round 39 folded this into a single `error:` count and then let the `sorryAx`
rule overwrite the memory verdict with `FAIL`, so "the kernel refused to check"
and "the proof failed" printed the same word.  Round 40 keeps them apart:

    MEMCAP_AUDIT class=kernel-oom|type-error|clean
                 kernel_oom_markers= error_lines= plain_error_lines=
                 tagged_error_lines= exit= distinct_from_type_error=

`class=kernel-oom` is a RESOURCE refusal: `(kernel) excessive memory
consumption detected` is emitted by the kernel before it checks the
declaration, so no proof was evaluated and no mathematics was refuted.
`class=type-error` is a real rejected declaration.  Both are `REJECTED_*` in
the four-name aggregate (neither is `PASS`), but they are never summed into one
number and the module verdict is `REJECTED_BY_MEMORY` -- a name that says what
happened.  Co-firing `sorryAx` rows are recorded as a REASON with an explicit
`SORRYAX_FROM_MEMORY_RECOVERY=n` label: a CONSEQUENCE of the refusal, not an
independent failure.  (This is a deliberate change from round 39, which let the
`sorryAx` branch overwrite `REJECTED_BY_MEMORY` with `FAIL`.)

Round 39's `ERROR_RE` was `^...\berror:...$` and therefore MISSED the tagged
form `error(lean.unknownIdentifier):`.  It measured `errors=2` on a log with 3
non-memory error lines.  Round 40's `ERR_LINE_RE` accepts the optional
`(tag)`; `pos_a314_log_memcap` pins `25/22/3` and `neg_memcap_count_is_not_
error_count` pins that the memcap count is not the error count.

==========================================================================
WHAT ROUND 40 IS FOR (3): `le_rfl` is not in this core build
==========================================================================
`le_rfl` does not exist in this repository's Lean core; `Nat.le_refl` is the
replacement.  A source that uses `le_rfl` cannot compile here, and the failure
line is `error(lean.unknownIdentifier): Unknown identifier `le_rfl`` -- an error
the round-39 ruler could not even count.  Round 40 measures it twice:

    LERFL_AUDIT code_hits= raw_hits= nat_le_refl_hits= lines=[]
    LERFL_RULE   a `le_rfl` in CODE + a log with no error line is a STALE
                 RECORD (defect path, verdict at most PASS_PARTIAL);
                 a log that names `le_rfl` while the source is clean is a
                 source/log SKEW and is reported as such.

Comment/docstring mentions are blanked before the code scan (`strip_comments`),
exactly like `sorry`/`admit`, so a docstring that says "use `Nat.le_refl`
instead of `le_rfl`" is not a hit.  The detector reads bytes; it does not
verify that `Nat.le_refl` exists (this tool compiles nothing).

==========================================================================
INHERITED RULES, KEPT AND RE-MEASURED (not re-typed from memory)
==========================================================================
  (1) FOUR-NAME AGGREGATE.  `ALL_PASS` / `PARTIAL_PRESENT` /
      `REJECTED_PRESENT` / `FAIL`, severity FAIL > REJECTED_PRESENT >
      PARTIAL_PRESENT > ALL_PASS, with `MISSING` a separate counter that is
      **not** `FAIL`.  `AGGREGATE_PARTITION` and `GATE_VERDICT` are printed
      from the same counters, so the word can never disagree with the table.

  (2) DE-COMMENTED `sorry`/`admit` SCAN.  `strip_comments` blanks line
      comments, nested block comments, string literals and char literals at
      offset-preserving positions; the token scan runs on the BLANKED code and
      the raw hits are counted separately.

  (3) `sorryAx` FROM THE LOG ONLY.  A source-level `sorry` is a REJECT; a
      `sorryAx` in a compile log is a log-axis finding (Lean synthesised the
      axiom during error recovery).  Counted on different axes, never merged.

  (4) `--fix-move` IS A RENAME, NEVER A DELETE, AND IS IDEMPOTENT.  Byte
      compared before and after, age-guarded (`--min-age`, default 60s);
      second identical run: `moved=0`.

  (5) THE ROUND-30 FORMAT DEFECT.  `SELFTEST_PASS=<pass>/<P+N>` is printed
      with `positive=<pos_pass>/<P>` and `negative=<neg_pass>/<N>` on their own
      lines, plus the WRONG shape labelled (`SELFTEST_ROUND30_SHAPE=`).  `P`
      and `N` differ (52 and 30), so the two strings cannot be confused.

  (6) `SELFTEST_ENCODES_ARTIFACT=0`.  Every expectation is a literal string
      written into this file from bytes read before the control was written;
      the ONE exemption, the mutation probe, is named in `ARTIFACT_CHECK` and
      counted in the denominator.

  (7) THE LINE RULER IS BYTE ARITHMETIC.  `n_lines` counts 0x0A bytes; no
      `wc -l` subprocess exists, and `AST_AUDIT_WC wc_subprocess_calls=0` is
      computed by scanning this file's own AST for a literal `"wc"`.

==========================================================================
WHAT THIS TOOL DOES NOT DO
==========================================================================
* It does not decide mathematics and does not re-grade any theorem.
* It cannot tell whether a `theorem`'s PROOF is correct: it reads the log row
  Lean printed.  A correct-looking row for a file that was never compiled is
  reproducible by writing the row by hand.
* It cannot see a `sorry` produced through a macro, and it cannot see a
  `def : Prop` that lives in an imported module.
* It does not repair an archive: `--fix-move` relocates a record; it never
  edits a byte of a log or a source.

Modes
-----
  python3 scripts/gate_round40.py --selftest
  python3 scripts/gate_round40.py --all
  python3 scripts/gate_round40.py --quiet
  python3 scripts/gate_round40.py --modules <M1,M2,...> --archive DIR [--rows]
  python3 scripts/gate_round40.py --log-audit PATH
  python3 scripts/gate_round40.py --scan PATH/File.lean
  python3 scripts/gate_round40.py --defrows PATH/File.lean
  python3 scripts/gate_round40.py --ast-crosscheck
  python3 scripts/gate_round40.py --modules <...> --archive DIR --fix-move
                                  [--dry-run] [--min-age N]

Exit codes
----------
`--selftest` exits 0 iff `SELFTEST=OK`.  `--all` exits 0 iff the TOOL is
consistent: selftest OK, own AST clean, predecessor pin holds, the aggregate
word agrees with the partition it printed, and every manifest module's verdict
matches its pinned expectation (`REGRESSION_EXPECT`).  `--all`'s exit code is
**not** the campaign word: `GATE_VERDICT` is the campaign word and it is
`REJECTED_PRESENT` here because one real record in the archive really did fail
the Lead gate (the kernel-OOM module).  Both rules are printed
(`ALL_EXIT_RULE` and `ALL_EXIT_RULE_LEGACY`), so the reader never has to guess
which one produced the code.  A wrong measurement still cannot exit 0: it
breaks a selftest control or a pinned expectation.

==========================================================================
CONFLICT REPORT (places the round-40 brief was wrong or imprecise)
==========================================================================
C1. The brief gives `A314CutFreeEightThirteen.lean` md5
    444a11db05cf0f80b82a799b68f96714.  The bytes on disk are md5
    5012fca9d73d560084bb5d6dad67e642 (19541 bytes, 418 lines).  The source
    mtime (20:51:51) is 70 s AFTER the gate log (20:50:41), and the `le_rfl`
    the log rejects at line 220 is gone: line 217 now reads
    `exact Nat.le_refl _`.  So the brief's md5 is a PRE-REPAIR value and the
    live source cannot anchor a `le_rfl` POSITIVE.  Round 40 anchors the
    positive on the LOG byte (1 hit) plus fixtures, and pins the live source as
    a negative (`code_hits=0`, `nat_le_refl_hits=1`).
C2. "25 errors, 22 of them memcap, plus `le_rfl` and two tactic errors" is
    arithmetically consistent (22 + 3 = 25), but round 39 could only count 2 of
    the 3 non-memory errors because its `error:` ruler does not match
    `error(tag):`.  The brief is right and round 39 was under-counting.
C3. The brief calls `ci105Band0Holds` a parameterised predicate.  Measured: one
    binder group `(t : Int)` before the result `: Prop`, and theorem
    `ci105_band0_all_hold_4 : ci105Band0Holds 4` asserts it.  The brief's
    reading is correct; round 39's was not.
C4. Class (b) as briefed fires on A314's `a314_honesty_boundary`: it is a
    NULLARY `def : Prop` (docstring unchanged from "proved facts, conjoined",
    i.e. NOT declared open) and `theorem a314_honesty_boundary_holds :
    a314_honesty_boundary` asserts it.  A314's own trailing comment (line 415)
    says both `def : Prop` names are "never asserted", which is false at line
    364.  Round 40 applies the brief literally: DEFECT PATH, verdict at most
    PASS_PARTIAL, and it does NOT claim the proof is wrong.  Two facts are
    reported side by side so nobody has to choose: the assertion is measured,
    and the "never asserted" comment is measured as CONTRADICTED.
C5. The brief's `--all` has no stated exit code.  Round 39's rule (0 iff
    ALL_PASS) is unusable here for an honest reason: one archive record is a
    real kernel-OOM failure, so that rule would print a permanent 1 and a
    reader would learn to ignore it.  Round 40 keeps the campaign word intact
    and moves the exit code onto the TOOL's own consistency, with old and new
    rules both printed.  This is a change of MEANING, flagged here on purpose.
C6. A314's log has 26 `'name' ...` row STARTS but only 23 COMPLETE rows: three
    rows are wrapped by `set_option format.width 200`.  A row-start ruler
    overstates the axiom-row count by 3 and round 39's `printed=23` is the
    right number; the 3 wrapped rows land in `non_row` (50 lines).  Both
    numbers are pinned (`pos_a314_log_wrapped_rows`).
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
SCOPE_LINE = ("SCOPE: this tool compiles nothing and claims no theorem is true "
              "-- it reads bytes (a log, a .lean source, an archive listing) "
              "and prints what they measure; PASS is a statement about a gate "
              "RECORD, never a proof.")

SELF_REL = "scripts/gate_round40.py"
ROUND = "40"

# --------------------------------------------------------------------------- #
# 0. the predecessor: hashed, never imported, never executed
# --------------------------------------------------------------------------- #
PRED_REL = "scripts/gate_round39.py"
PRED_MD5 = "6bd9458866e93e47168cbdd1991c5e68"
PRED_LINES = 1995
PRED_BYTES = 90426

# Real round-40 inputs: two records whose verdict the three-class fix CHANGES,
# and one real kernel-OOM record (the fixed regression), all in the round-39
# archive the Lead gated on 2026-12-10.
MANIFEST = (
    ("Round149RankOneCorridorTenRepair",
     "scratch-codex/persist-c/Round149RankOneCorridorTenRepair.lean"),
    ("CaseI105Family18Q8ClauseTable",
     "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean"),
    ("A314CutFreeEightThirteen",
     "scratch-codex/persist-a-width/A314CutFreeEightThirteen.lean"),
)

# Pinned expectations for `--all`.  A verdict that moves is a MEASUREMENT that
# moved and fails the run; nothing here is a target to reach.
EXPECT = {
    "Round149RankOneCorridorTenRepair": "PASS",
    "CaseI105Family18Q8ClauseTable": "PASS",
    "A314CutFreeEightThirteen": "REJECTED_BY_MEMORY",
}

DEFAULT_ARCHIVE = "research/gate-logs-2026-12-10-round39"

SOURCE_DIRS = ("scratch-codex/persist-a-width",
               "scratch-codex/persist-b",
               "scratch-codex/persist-bprime",
               "scratch-codex/persist-c",
               "scratch-codex/persist-d",
               ".",
               "scripts")

# The real bytes every regression control is measured against.  All read-only;
# a missing one makes its control SKIPPED and NAMED (never silently passed).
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
    # round-40 fixed regressions (real bytes)
    "a314_log": "research/gate-logs-2026-12-10-round39/gate_A314.log",
    "a314_src": "scratch-codex/persist-a-width/A314CutFreeEightThirteen.lean",
    "ci105_log": "research/gate-logs-2026-12-10-round39/gate_CaseI105.log",
    "ci105_src": "scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean",
    "r149_log": "research/gate-logs-2026-12-10-round39/gate_Round149.log",
    "r149_src": "scratch-codex/persist-c/Round149RankOneCorridorTenRepair.lean",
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

    This tool starts zero processes; the number is reproducible from the byte
    count printed beside it (`AST_AUDIT_WC wc_subprocess_calls=0`).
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

    Nested `/- ... -/` is handled; `--` comments run to end of line; strings and
    char literals are blanked so a `sorry` (or a `le_rfl`) inside a literal is
    not a code token.  Identifiers ending in `'` are preserved: a `'` is only a
    char literal when it closes as `'x'` or an escape sequence.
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


def comment_blocks(raw):
    """Every top-level `/- ... -/` block in the RAW text, with byte extents.

    Used for docstring lookup: the class of a nullary `def : Prop` depends on
    what the file ITSELF says about it, and that text lives in a comment, which
    `strip_comments` deliberately destroys.  Nesting is handled; `--` line
    comments are not blocks.
    """
    out = []
    i, n, depth, start = 0, len(raw), 0, -1
    while i < n:
        if depth == 0:
            if raw.startswith("/-", i):
                depth, start = 1, i
                i += 2
                continue
            if raw.startswith("--", i):
                while i < n and raw[i] != "\n":
                    i += 1
                continue
            if raw[i] == '"':
                i += 1
                while i < n and raw[i] not in '"\n':
                    i += 2 if raw[i] == "\\" else 1
                i += 1
                continue
            i += 1
            continue
        if raw.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if raw.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                out.append(dict(start=start, end=i, text=raw[start:i]))
            continue
        i += 1
    return out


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
EXAMPLE_RE = re.compile(r"(?m)^[ \t]*example\b")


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
# `le_rfl` is ABSENT from this core build; `Nat.le_refl` is the replacement.
# The look-behind/look-ahead keep `s40_le_rfl_helper` and `le_rflx` out.
LE_RFL_RE = re.compile(r"(?<![A-Za-z0-9_'\u2080-\u209c])le_rfl"
                       r"(?![A-Za-z0-9_'\u2080-\u209c])")
LE_RFL_REPLACEMENT = "Nat.le_refl"
FORBIDDEN_CODE = (
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("implemented_by", re.compile(r"@\[implemented_by")),
    ("sorryAx", CODE_SORRYAX_RE),
)

# --------------------------------------------------------------------------- #
# 2b. THE THREE-CLASS `def : Prop` CLASSIFIER (round 40, requirement 1)
# --------------------------------------------------------------------------- #
KIND_DECLARED_OBLIGATION = "DECLARED_OBLIGATION"
KIND_UNDECLARED_OBLIGATION = "UNDECLARED_OBLIGATION"
KIND_PREDICATE = "PREDICATE"
KIND_PREDICATE_UNUSED = "PREDICATE_UNUSED"
DOC_OPEN_RE = re.compile(r"\bOPEN\b")
DOC_OBLIGATION_RE = re.compile(r"(?i)\bobligation\b")


def word_re(name):
    return re.compile(r"(?<![A-Za-z0-9_'\u2080-\u209c])%s"
                      r"(?![A-Za-z0-9_'\u2080-\u209c])" % re.escape(name))


def preceding_doc(raw, blocks, pos):
    """The comment block immediately before `pos`, or None.

    Only whitespace and attributes may sit between the block and the
    declaration; anything else (another declaration, a `set_option`, ...) means
    the block is not this declaration's docstring and `None` is returned
    instead of a guess.
    """
    cands = [b for b in blocks if b["end"] <= pos]
    if not cands:
        return None
    b = cands[-1]
    gap = raw[b["end"]:pos]
    if gap.strip() and not re.fullmatch(r"(?s)[\s]*(?:@\[[^\]\n]*\][\s]*)*", gap):
        return None
    return b


def example_statements(code):
    """`example : <statement> := ...` statements, as (line, text)."""
    out = []
    bounds = [d["start"] for d in decls(code)] + [len(code)]
    for m in EXAMPLE_RE.finditer(code):
        end = len(code)
        for b in bounds:
            if b > m.end():
                end = b
                break
        stop = _depth0_assign(m.end(), end, code)
        text = code[m.end(): stop if stop >= 0 else end]
        out.append(dict(line=code.count("\n", 0, m.start()) + 1,
                        text=text.strip()))
    return out


def classify_prop_defs(src):
    """Split every `def`/`abbrev : Prop` into the round-40 three classes.

    The declaration head is cut at the LAST depth-0 `:` before `:=`; the text
    between the name and that colon is the BINDER SLICE.  Empty binder slice
    => NULLARY (an obligation); non-empty => PARAMETERISED (a predicate whose
    arguments are the binders).  The docstring is read from the RAW bytes
    (comments are destroyed in `code`), and only the immediately preceding
    block counts.
    """
    code = src["code"]
    raw = src["raw"]
    blocks = comment_blocks(raw)
    ds = src["decls"]
    thm_use = []
    stmt_text = []
    for d in ds:
        if d["kind"] in ("theorem", "lemma"):
            type_text, _body = decl_type_and_body(code, d)
            stmt_text.append(type_text)
            thm_use.append(code[d["start"]:d["end"]])
    exs = example_statements(code)
    for e in exs:
        stmt_text.append(e["text"])
        thm_use.append(e["text"])
    use_blob = "\n".join(thm_use)
    stmt_blob = "\n".join(stmt_text)

    rows = []
    for d in ds:
        if d["kind"] not in ("def", "abbrev"):
            continue
        type_text, body = decl_type_and_body(code, d)
        if not is_prop_type(type_text):
            continue
        assign = _depth0_assign(d["name_end"], d["end"], code)
        colon = _last_depth0_colon(
            d["name_end"], assign if assign >= 0 else d["end"], code)
        binder_slice = code[d["name_end"]:colon] if colon >= 0 else ""
        nullary = (binder_slice.strip() == "")
        doc = preceding_doc(raw, blocks, d["start"])
        doc_text = doc["text"] if doc else ""
        declared_open = bool(DOC_OPEN_RE.search(doc_text)
                             or DOC_OBLIGATION_RE.search(doc_text))
        used = bool(word_re(d["name"]).search(use_blob))
        asserted = bool(word_re(d["name"]).search(stmt_blob))
        if nullary:
            kind = (KIND_DECLARED_OBLIGATION if declared_open
                    else KIND_UNDECLARED_OBLIGATION)
        else:
            kind = KIND_PREDICATE if used else KIND_PREDICATE_UNUSED
        rows.append(dict(
            name=d["name"], line=d["line"], decl_kind=d["kind"],
            nullary=nullary, binder_slice=" ".join(binder_slice.split())[:60],
            doc_line=(raw.count("\n", 0, doc["start"]) + 1 if doc else None),
            doc=(doc_text.strip().split("\n")[0][:70] if doc_text else ""),
            declared_open=declared_open, used=used, asserted=asserted,
            class_=kind, body=" ".join(body.split())[:40]))
    by_class = {KIND_DECLARED_OBLIGATION: [], KIND_UNDECLARED_OBLIGATION: [],
                KIND_PREDICATE: [], KIND_PREDICATE_UNUSED: []}
    for r in rows:
        by_class[r["class_"]].append(r["name"])
    asserted_obligations = [r["name"] for r in rows
                            if r["nullary"] and r["asserted"]]
    asserted_contradiction = [r["name"] for r in rows
                              if r["nullary"] and r["asserted"]
                              and r["declared_open"]]
    asserted_predicates = [r["name"] for r in rows
                           if (not r["nullary"]) and r["asserted"]]
    return dict(
        rows=rows, measured=True,
        total=len(rows),
        declared=sorted(by_class[KIND_DECLARED_OBLIGATION]),
        undeclared=sorted(by_class[KIND_UNDECLARED_OBLIGATION]),
        predicate_used=sorted(by_class[KIND_PREDICATE]),
        predicate_unused=sorted(by_class[KIND_PREDICATE_UNUSED]),
        declared_n=len(by_class[KIND_DECLARED_OBLIGATION]),
        undeclared_n=len(by_class[KIND_UNDECLARED_OBLIGATION]),
        predicate_used_n=len(by_class[KIND_PREDICATE]),
        predicate_unused_n=len(by_class[KIND_PREDICATE_UNUSED]),
        asserted=asserted_obligations,
        asserted_n=len(asserted_obligations),
        asserted_contradiction=asserted_contradiction,
        asserted_predicates=asserted_predicates,
        by_name={r["name"]: r for r in rows},
    )


def prop3_degrade_names(p3, printed_names):
    """Which class-(a)/(c) names may still touch the verdict, and which may not.

    DECLARED_OBLIGATION  -> never (the file advertises the gap).
    PREDICATE (used)     -> never (it is not an obligation).
    UNDECLARED_OBLIGATION unprinted -> PARTIAL (an unmarked, unprinted gap).
    PREDICATE_UNUSED unprinted      -> PARTIAL (nothing in the file uses it).
    A printed one of any class is a FLAG only (the round-39 rule: it enters no
    zero-axiom theorem total).
    """
    partial = []
    flags = []
    for r in p3["rows"]:
        printed = r["name"] in printed_names
        if r["class_"] == KIND_DECLARED_OBLIGATION:
            flags.append("DECLARED_OBLIGATION%s=%s (docstring declares OPEN: an "
                         "advertised obligation, verdict unchanged)"
                         % ("_PRINTED" if printed else "_UNPRINTED", r["name"]))
        elif r["class_"] == KIND_UNDECLARED_OBLIGATION:
            if printed:
                flags.append("UNDECLARED_OBLIGATION_PRINTED=%s (excluded from "
                             "zero-axiom-theorems)" % r["name"])
            else:
                partial.append("UNDECLARED_OBLIGATION_UNPRINTED=%s (a nullary "
                               "`def : Prop` with no OPEN docstring and no "
                               "axiom row: the round-29 wart, kept)" % r["name"])
        elif r["class_"] == KIND_PREDICATE:
            flags.append("PREDICATE_EXCLUDED=%s (parameterised `def : Prop` "
                         "asserted by a theorem; NOT an obligation)"
                         % r["name"])
        else:
            if printed:
                flags.append("UNUSED_PREDICATE_PRINTED=%s" % r["name"])
            else:
                partial.append("UNUSED_PREDICATE_UNPRINTED=%s (parameterised "
                               "`def : Prop` that no theorem mentions and no "
                               "axiom row covers)" % r["name"])
    return partial, flags


# --------------------------------------------------------------------------- #
# 2c. `le_rfl` DETECTOR (round 40, requirement 2b)
# --------------------------------------------------------------------------- #
def le_rfl_report(src):
    """`le_rfl` in CODE (comments blanked), in RAW bytes, and its replacement.

    This core build has no `le_rfl`: a source that uses it cannot compile and
    the compiler says ``Unknown identifier `le_rfl` ``.  The replacement is
    `Nat.le_refl`.  The tool measures the tokens; it does not check that the
    replacement exists (it compiles nothing).
    """
    code, raw = src["code"], src["raw"]
    code_hits = [m for m in LE_RFL_RE.finditer(code)]
    raw_hits = [m for m in LE_RFL_RE.finditer(raw)]
    repl_hits = [m for m in re.finditer(
        r"(?<![A-Za-z0-9_'\u2080-\u209c])Nat\.le_refl"
        r"(?![A-Za-z0-9_'\u2080-\u209c])", code)]
    return dict(
        code_hits=len(code_hits), raw_hits=len(raw_hits),
        replacement_hits=len(repl_hits),
        replacement=LE_RFL_REPLACEMENT,
        lines=[code.count("\n", 0, m.start()) + 1 for m in code_hits],
        doc_only=(len(code_hits) == 0 and len(raw_hits) > 0))


def print_le_rfl(src, tag="  "):
    lr = src["lerfl"]
    print("%sLERFL_AUDIT code_hits=%d raw_hits=%d doc_only=%s "
          "nat_le_refl_hits=%d code_lines=%s replacement=%s"
          % (tag, lr["code_hits"], lr["raw_hits"],
             "yes" if lr["doc_only"] else "no", lr["replacement_hits"],
             lr["lines"], lr["replacement"]))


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
    src = dict(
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
    src["prop3"] = classify_prop_defs(src)
    src["lerfl"] = le_rfl_report(src)
    return src


# --------------------------------------------------------------------------- #
# 3. log parsing: strict ruler, both row shapes, `sorryAx` from LOG bytes only
# --------------------------------------------------------------------------- #
ROW_RE = re.compile(
    r"^[ \t]*'([^']+)'[ \t]+"
    r"(?:depends on axioms:[ \t]*\[([^\]]*)\]"
    r"|does not depend on any axioms)[ \t]*$")
SHAPE_WORDS = ("depends on axioms", "does not depend on any axioms")
MEMCAP_RE = re.compile(r"\(kernel\) excessive memory consumption detected")
# Round 40 fixes round 39's ruler: the tag form `error(lean.unknownIdentifier):`
# is a real error line and round 39's `error:` pattern could not see it.
ERR_LINE_RE = re.compile(r"^[^\n]*\berror(?:\([^)\n]*\))?:[^\n]*$")
MAXERR_RE = re.compile(r"maximum number of errors")
NUMERAL_RE = re.compile(r"^[ \t]*[0-9]+[ \t]*$")
EXIT_RE = re.compile(r"(?m)^EXIT=(-?[0-9]+)\b")
ROW_START_RE = re.compile(r"(?m)^[ \t]*'[^']+'[ \t]+(?:depends on axioms|"
                          r"does not depend on any axioms)")
TAGGED_ERR_RE = re.compile(r"\berror\(([^)\n]*)\):")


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
              if ERR_LINE_RE.match(ln) and not MEMCAP_RE.search(ln)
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
        row_starts=len(ROW_START_RE.findall(text)),
        lines=n_lines(text.encode("utf-8")),
    )


# --------------------------------------------------------------------------- #
# 3b. THE MEMORY-CAP DETECTOR (round 40, requirement 2a)
# --------------------------------------------------------------------------- #
def memory_cap_report(text):
    """Classify a compile log on the MEMORY axis, separately from type errors.

    `(kernel) excessive memory consumption detected` is emitted by the kernel
    BEFORE it checks the declaration: no proof was evaluated, so this is a
    RESOURCE refusal and not a failed proof.  `class=kernel-oom` whenever that
    marker is present, whatever else the log also contains; `class=type-error`
    when there are error lines but no marker; `class=clean` otherwise.  The
    marker count and the error-line count are printed on SEPARATE fields and
    are never added together.
    """
    lines = text.split("\n")
    memcap = [(k, l.strip()[:120]) for k, l in enumerate(lines, 1)
              if MEMCAP_RE.search(l)]
    allerr = [(k, l.strip()[:160]) for k, l in enumerate(lines, 1)
              if ERR_LINE_RE.match(l)]
    maxerr = [(k, l.strip()[:120]) for k, l in enumerate(lines, 1)
              if MAXERR_RE.search(l)]
    plain = [(k, t) for (k, t) in allerr
             if not MEMCAP_RE.search(t) and not MAXERR_RE.search(t)]
    tagged = [(k, TAGGED_ERR_RE.search(t).group(1)) for (k, t) in plain
              if TAGGED_ERR_RE.search(t)]
    exits = [int(m.group(1)) for m in EXIT_RE.finditer(text)]
    learnerrors = [t for (_k, t) in allerr if re.search(r"error: ", t)]
    cls = ("kernel-oom" if memcap else
           ("type-error" if allerr else "clean"))
    return dict(
        class_=cls, kernel_oom=bool(memcap),
        memcap=memcap, memcap_n=len(memcap),
        error_lines=len(allerr), plain=plain, plain_n=len(plain),
        tagged=tagged, tagged_n=len(tagged),
        maxerr=maxerr, exit=exits[0] if exits else None,
        other_error_lines=len(learnerrors),
        total_lines=n_lines(text.encode("utf-8")),
        distinct=(("kernel-oom" if memcap else "type-error" if allerr
                   else "clean") != "clean"),
    )


def print_memcap(mc, tag="  "):
    print("%sMEMCAP_AUDIT class=%s kernel_oom_markers=%d error_lines=%d "
          "plain_error_lines=%d tagged_error_lines=%d maxerrors_lines=%d "
          "exit=%s distinct_from_type_error=%s"
          % (tag, mc["class_"], mc["memcap_n"], mc["error_lines"],
             mc["plain_n"], mc["tagged_n"], len(mc["maxerr"]),
             "none" if mc["exit"] is None else mc["exit"],
             "yes" if mc["kernel_oom"] else "n/a"))
    print("%sMEMCAP_RULE a `(kernel) excessive memory consumption detected` "
          "line means the kernel refused to check: a RESOURCE excursion, not a "
          "failed proof and not a zero to sum. Counted on its own axis, never "
          "added to plain_error_lines=%d." % (tag, mc["plain_n"]))
    print("%sMEMCAP_SUM memcap+plain+maxerrors=%d+%d+%d=%d error_lines=%d "
          "sums=%s (the three fields partition the diagnostic lines: nothing "
          "is double counted and nothing is dropped)"
          % (tag, mc["memcap_n"], mc["plain_n"], len(mc["maxerr"]),
             mc["memcap_n"] + mc["plain_n"] + len(mc["maxerr"]),
             mc["error_lines"],
             "yes" if (mc["memcap_n"] + mc["plain_n"]
                       + len(mc["maxerr"])) == mc["error_lines"] else "NO"))
    if mc["plain"]:
        print("%sMEMCAP_PLAIN_ERRORS n=%d %s"
              % (tag, mc["plain_n"],
                 [t[:70] for (_k, t) in mc["plain"]]))


# --------------------------------------------------------------------------- #
# 4. the round-39 metric, kept: a printed `def` is not an axiom-free theorem
# --------------------------------------------------------------------------- #
KIND_THEOREM = "theorem"
KIND_DEF_PROP = "def-Prop"
KIND_DEF_OTHER = "def-other"
KIND_ABBREV = "abbrev"
KIND_UNMATCHED = "unmatched"
KIND_AMBIGUOUS = "ambiguous"


def defrow_metric(log, src):
    """Classify every printed name against the SOURCE's declarations.

    `log` is a parsed log (see `parse_log`), `src` a scanned source.  `None`
    for `src` means the metric is UNMEASURED and every total that would need it
    is printed as `--`, never as 0.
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
        zero_theorems=len(zero_by_kind[KIND_THEOREM]),
        zero_def_prop=len(zero_by_kind[KIND_DEF_PROP]),
        zero_def_other=len(zero_by_kind[KIND_DEF_OTHER]),
        zero_abbrev=len(zero_by_kind[KIND_ABBREV]),
        zero_unmatched=len(zero_by_kind[KIND_UNMATCHED]),
        fake_printed=sorted(set(src["fake_obligations"]) & set(def_rows)),
        def_prop_printed=len(rows_by_kind[KIND_DEF_PROP]),
    )


def docstring_break_audit(src):
    """Compare a `BREAKS at `L = k`` docstring with the theorem name's `Lk`'."""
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
    """Exact name, then a UNIQUE stem prefix, then a unique substring."""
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
    """What the ARCHIVE'S OWN README says about this record, quoted."""
    if not log_path:
        return dict(state="NO_RECORD", line=None, text="", label="UNDECLARED",
                    heading="none")
    readme = os.path.join(archive, "README.md")
    if not os.path.exists(readme):
        return dict(state="NO_README", line=None, text="", label="UNDECLARED",
                    heading="none")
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

    Verdict ladder, in order (round 40 -- the memory branch is now TERMINAL):
      MISSING                  no record: not a FAIL and not evidence
      REJECTED_BY_MEMORY       the kernel refused to check (kernel-oom)
      REJECTED_COMPILE_ERROR   real `error:` / `error(tag):` lines
      FAIL                     `sorryAx` in the log, or no printed row
      REJECTED_SOURCE_SORRY    `sorry`/`admit` in CODE (comments blanked)
      REJECTED_FORBIDDEN_CODE  native_decide / ofReduceBool / implemented_by
      REJECTED_AXIOM_DECL      a custom `axiom` / `opaque` at column 0
      PASS_PARTIAL             compiled and auditable, but a DEFECT PATH or an
                               incomplete metric fired
      PASS                     none of the above

    A `DECLARED_OBLIGATION` and a used `PREDICATE` never move the verdict; an
    `UNDECLARED_OBLIGATION` / an unused `PREDICATE` does (round 40).  An
    ASSERTED obligation is a DEFECT PATH: PASS is impossible, FAIL is not
    claimed (this tool cannot see whether the proof is valid).
    """
    log_path, log_state = find_log(archive, module)
    src_path = find_source(module, src_hint, src_dirs)
    rec = dict(module=module, archive=archive, log_path=log_path,
               log_state=log_state, src_path=src_path, log=None, src=None,
               verdict="MISSING", reasons=[], soft=[], flags=[], defects=[],
               metric=None, mc=None, prop3=None)
    if log_path is None:
        rec["reasons"].append("LOG_%s" % log_state)
        rec["src"] = scan_source(src_path) if src_path else None
        rec["metric"] = dict(measured=False)
        if rec["src"] is not None:
            rec["prop3"] = rec["src"]["prop3"]
        return rec
    log_text = read_text(log_path)
    rec["log_md5"] = md5_bytes(log_text.encode("utf-8"))
    rec["log_bytes"] = os.path.getsize(log_path)
    log = parse_log(log_text)
    mc = memory_cap_report(log_text)
    src = scan_source(src_path) if src_path else None
    rec["log"], rec["src"], rec["mc"] = log, src, mc
    rec["metric"] = defrow_metric(log, src)
    rec["prop3"] = src["prop3"] if src is not None else None
    rec["provenance"] = readme_provenance(archive, module, log_path)

    if mc["kernel_oom"]:
        rec["verdict"] = "REJECTED_BY_MEMORY"
        rec["reasons"].append(
            "MEMCAP markers=%d of error_lines=%d (the kernel refused to "
            "check: a resource excursion, not a failed proof and not a zero "
            "to sum)" % (mc["memcap_n"], mc["error_lines"]))
        if log["sorryax_rows"]:
            rec["reasons"].append(
                "SORRYAX_FROM_MEMORY_RECOVERY rows=%d (the source has "
                "sorry=%d: Lean synthesised the axiom while recovering from "
                "the refusal -- a CONSEQUENCE, not an independent failure)"
                % (len(log["sorryax_rows"]),
                   (src["sorry_in_code"] if src is not None else -1)))
    elif log["errors"]:
        rec["verdict"] = "REJECTED_COMPILE_ERROR"
        rec["reasons"].append("LOG_ERROR lines=%d first=%r tagged=%d"
                              % (len(log["errors"]), log["errors"][0][1],
                                 mc["tagged_n"]))
    if not mc["kernel_oom"]:
        if log["sorryax_rows"] or log["sorryax_word_hits"]:
            rec["verdict"] = "FAIL"
            rec["reasons"].append("SORRYAX_IN_LOG rows=%d word_hits=%d "
                                  "(measured on LOG bytes only)"
                                  % (len(log["sorryax_rows"]),
                                     log["sorryax_word_hits"]))
        if log["printed"] == 0:
            rec["verdict"] = "FAIL"
            rec["reasons"].append("NO_PRINTED_ROWS (0 rows measures nothing "
                                  "and is not a zero to sum)")
    if log["duplicates"]:
        rec["soft"].append("DUPLICATE_PRINT_ROWS=%d (a distinct-name ruler "
                           "prints %d)" % (log["duplicates"], log["distinct"]))
    if log["non_row"]:
        rec["flags"].append("NON_ROW_LINES=%d (neither row shape: counted by "
                           "no total and by no printed count; a row WRAPPED "
                           "by `set_option format.width` lands here)"
                           % len(log["non_row"]))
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
            rec["reasons"].append("AXIOM_DECLS=%d OPAQUE_DECLS=%d (the trust "
                                  "base is widened in the source)"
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
            rec["flags"].append("UNPRINTED_DEF_PROP=%s (round 39 degraded "
                                "this list; round 40 splits it into the three "
                                "classes below and only the unadvertised ones "
                                "still degrade)" % unprinted)
        fake_unprinted = [n for n in src["fake_obligations"]
                          if n not in printed_names]
        if fake_unprinted:
            rec["flags"].append("FAKE_OBLIGATION_UNPRINTED=%s (a `def : Prop "
                                ":= True` printed nowhere would be an unproved "
                                "obligation silent in the record)"
                                % fake_unprinted)
        # ---- round 40: the three classes -------------------------------- #
        p3 = src["prop3"]
        part3, flag3 = prop3_degrade_names(p3, printed_names)
        rec["soft"].extend(part3)
        rec["flags"].extend(flag3)
        for name in p3["asserted"]:
            row = p3["by_name"][name]
            rec["defects"].append(
                "OBLIGATION_ASSERTED=%s (l%d: a NULLARY `def : Prop` that a "
                "theorem/lemma/example asserts; the file is claiming the gap "
                "closed)" % (name, row["line"]))
        if p3["asserted_contradiction"]:
            rec["defects"].append(
                "OBLIGATION_ASSERTED_CONTRADICTS_OPEN_DECLARATION=%s (the "
                "docstring says OPEN and a theorem asserts it: the file "
                "contradicts itself; this tool cannot tell whether the proof "
                "is valid and does not claim it is not)"
                % p3["asserted_contradiction"])
        if p3["asserted_predicates"]:
            rec["flags"].append("PREDICATE_ASSERTED=%s (applying a "
                                "parameterised `def : Prop` is USE, not an "
                                "asserted obligation)"
                                % p3["asserted_predicates"])
        # ---- round 40: le_rfl -------------------------------------------- #
        lr = src["lerfl"]
        if lr["code_hits"]:
            log_names_le_rfl = bool(
                re.search(r"le_rfl", read_text(log_path)))
            if not log["errors"]:
                rec["defects"].append(
                    "LERFL_IN_SOURCE_WITH_CLEAN_LOG hits=%d lines=%s (this "
                    "core build has no `le_rfl`: the log cannot belong to "
                    "these source bytes -- a STALE RECORD; use `%s`)"
                    % (lr["code_hits"], lr["lines"], lr["replacement"]))
            else:
                rec["flags"].append(
                    "LERFL_IN_SOURCE hits=%d lines=%s (absent from this core "
                    "build; `%s` is the replacement; the log already rejects "
                    "the file)" % (lr["code_hits"], lr["lines"],
                                   lr["replacement"]))
            if log_names_le_rfl:
                rec["flags"].append("LERFL_IN_LOG_TOO (the log names the same "
                                    "missing identifier: source and record "
                                    "agree)")
        else:
            if re.search(r"le_rfl", read_text(log_path)):
                rec["defects"].append(
                    "LERFL_IN_LOG_SOURCE_CLEAN (the log rejects `le_rfl` but "
                    "the source on disk no longer contains it: the record was "
                    "made against DIFFERENT source bytes -- md5 skew, "
                    "reported, not repaired)")
        if mc["kernel_oom"]:
            rec["flags"].append("MEMCAP_VERDICT_IS_TERMINAL=yes (round 40: a "
                                 "kernel resource refusal is not overwritten by "
                                 "the sorryAx rule; round 39 printed FAIL here)")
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
            rec["soft"].append("UNMATCHED_ROWS=%s (a PRINTED name with no "
                               "declaration in this source: DEFECT PATH -- the "
                               "metric is incomplete, so no zero-axiom theorem "
                               "count may be quoted for this module)"
                               % m["rows_by_kind"][KIND_UNMATCHED])
            rec["defects"].append(
                "PRINTED_NAME_WITH_NO_DECLARATION=%s"
                % m["rows_by_kind"][KIND_UNMATCHED])
        if m["ambiguous"]:
            rec["soft"].append("AMBIGUOUS_ROWS=%s"
                               % m["rows_by_kind"][KIND_AMBIGUOUS])
    if rec["verdict"] == "MISSING" and not rec["reasons"]:
        rec["verdict"] = "PASS_PARTIAL" if (rec["soft"] or rec["defects"]) \
            else "PASS"
    elif rec["verdict"] == "PASS":
        rec["verdict"] = "PASS_PARTIAL" if (rec["soft"] or rec["defects"]) \
            else "PASS"
    return rec


def prop3_degrade_count(rec):
    """How many names in the three classes actually moved this verdict.

    Round 39's ONE class degraded a module for every unprinted `def : Prop`.
    Round 40 degrades only for an UNDECLARED / unused name (a PARTIAL) and for
    an ASSERTED obligation (a DEFECT).  The number is counted from the printed
    lines, so it can be checked against them.
    """
    softish = [s for s in rec["soft"]
               if s.startswith(("UNDECLARED_OBLIGATION",
                                "UNUSED_PREDICATE"))]
    defectish = [d for d in rec["defects"]
                 if d.startswith(("OBLIGATION_ASSERTED",
                                  "PREDICATE_ASSERTED"))]
    return len(softish) + len(defectish)


def print_module(rec, rows=False):
    print("MODULE %s" % rec["module"])
    print("  RECORD log=%s lookup=%s src=%s"
          % (rel(rec["log_path"]) if rec["log_path"] else "MISSING",
             rec["log_state"],
             rel(rec["src_path"]) if rec["src_path"] else "MISSING"))
    log = rec["log"]
    if log is None:
        print("  ROW_AUDIT printed=-- non_row=-- prose=-- dup=-- (no record)")
        print("  DEFROW prints=-- theorem-rows=-- def-rows=-- "
              "def-Prop-rows-printed=-- (UNMEASURED, not 0)")
        print("  PROP3 measured=-- (no source: the three classes are "
              "UNMEASURED, not 0)")
        print("  MODULE_VERDICT %s = %s" % (rec["module"], rec["verdict"]))
        return
    print("  ROW_AUDIT module=%s printed=%d = %d `depends on axioms: [...]` + "
          "%d `does not depend on any axioms` zero=%d distinct=%d dup=%d "
          "non_row=%d prose=%d row_starts=%d log_lines=%d log_bytes=%d "
          "log_md5=%s"
          % (rec["module"], log["printed"], len(log["list_rows"]),
             len(log["zero_rows"]), len(log["zero_rows"]), log["distinct"],
             log["duplicates"], len(log["non_row"]), len(log["prose"]),
             log["row_starts"], log["lines"], rec.get("log_bytes", 0),
             rec.get("log_md5", "-")))
    pv = rec.get("provenance") or dict(state="NO_RECORD", line=None,
                                       text="", label="UNDECLARED",
                                       heading="none")
    print("  PROVENANCE row_label=%s readme_state=%s readme_line=%s "
          "readme_heading_label=%s quote=%r (a label in a text file, never a "
          "byte measurement)"
          % (pv["label"], pv["state"], pv["line"],
             pv.get("heading", "none"), pv["text"]))
    print("  ROW_AUDIT_CHOICE rows=%d of %d (measured from the log; "
          "`Classical.choice` is an ALLOWED axiom)"
          % (len(log["choice_rows"]), log["printed"]))
    print("  ROW_AUDIT_SORRYAX rows=%d word_hits=%d (LOG bytes only)"
          % (len(log["sorryax_rows"]), log["sorryax_word_hits"]))
    if log["non_row"]:
        print("  ROW_AUDIT_NON_ROW n=%d first=%s (neither row shape; counted by "
              "no total)" % (len(log["non_row"]),
                             [d["text"] for d in log["non_row"][:4]]))
    if log["prose"]:
        print("  ROW_AUDIT_PROSE_SHAPE n=%d lines=%s"
              % (len(log["prose"]), [d["line"] for d in log["prose"]]))
    if rec.get("mc") is not None:
        print_memcap(rec["mc"])
    m = rec["metric"]
    if not m.get("measured"):
        print("  DEFROW prints=%d theorem-rows=-- def-rows=-- "
              "def-Prop-rows-printed=-- (source absent: UNMEASURED, not 0)"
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
        p3 = src["prop3"]
        print("  SOURCE md5=%s lines=%d bytes=%d theorems=%d defs=%d abbrevs=%d "
              "print_targets=%d"
              % (src["md5"], src["lines"], src["n_bytes"],
                 len(src["theorems"]), len(src["defs"]), len(src["abbrevs"]),
                 len(src["print_targets"])))
        print("  SOURCE_SORRY in_code=%d admit_in_code=%d raw_hits=%d "
              "(comments and string literals BLANKED before the scan)"
              % (src["sorry_in_code"], src["admit_in_code"],
                 src["sorry_in_raw"]))
        print("  PROP3 total=%d declared-obligation=%d undeclared-obligation=%d "
              "predicate-used=%d predicate-unused=%d asserted=%d degrades=%d"
              % (p3["total"], p3["declared_n"], p3["undeclared_n"],
                 p3["predicate_used_n"], p3["predicate_unused_n"],
                 p3["asserted_n"], prop3_degrade_count(rec)))
        print("  PROP3_NAMES DECLARED_OBLIGATION=%s UNDECLARED_OBLIGATION=%s "
              "PREDICATE=%s PREDICATE_UNUSED=%s OBLIGATION_ASSERTED=%s"
              % (p3["declared"], p3["undeclared"], p3["predicate_used"],
                 p3["predicate_unused"], p3["asserted"]))
        print("  PROP3_RULE (a) nullary+docstring OPEN/obligation => "
              "DECLARED_OBLIGATION, NEVER degrades; (b) printed-name-with-no-"
              "declaration or an ASSERTED obligation => DEFECT PATH, verdict "
              "<= PASS_PARTIAL; (c) parameterised `def : Prop` => PREDICATE, "
              "excluded from the partial class unless no theorem uses it")
        print_le_rfl(src)
        if src["fake_obligations"]:
            print("  SOURCE_FAKE_OBLIGATION names=%s (a `def : Prop := True` "
                  "is a verdict input, not a flag)" % src["fake_obligations"])
    for f in rec["flags"]:
        print("  FLAG %s" % f)
    for f in rec["soft"]:
        print("  PARTIAL %s" % f)
    for f in rec["defects"]:
        print("  DEFECT %s" % f)
    for r in rec["reasons"]:
        print("  REASON %s" % r)
    if rows:
        for d in (log["non_row"] or []):
            print("  NON_ROW line=%d text=%r" % (d["line"], d["text"]))
    print("  LADDER memcap=%d error_lines=%d plain_errors=%d "
          "sorryax_rows=%d printed=%d src_sorry=%d forbidden=%d "
          "axiom_decls=%d defects=%d soft=%d => %s"
          % (rec["mc"]["memcap_n"], rec["mc"]["error_lines"],
             rec["mc"]["plain_n"], len(log["sorryax_rows"]), log["printed"],
             (src["sorry_in_code"] if src is not None else -1),
             (sum(src["forbidden_code"].values()) if src is not None else -1),
             (src["axiom_decls"] + src["opaque_decls"]
              if src is not None else -1),
             len(rec["defects"]), len(rec["soft"]), rec["verdict"]))
    print("  MODULE_VERDICT %s = %s" % (rec["module"], rec["verdict"]))


# --------------------------------------------------------------------------- #
# 6. the four-name aggregate and the SIGMA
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
              "never silently skipped)" % p["missing"])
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
               zero_theorems=0, zero_def_prop=0, choice_rows=0,
               declared=0, undeclared=0, predicate=0, predicate_unused=0,
               asserted=0)
    for r in inc:
        tot["printed"] += r["log"]["printed"]
        tot["zero_rows"] += len(r["log"]["zero_rows"])
        tot["choice_rows"] += len(r["log"]["choice_rows"])
        if r["metric"].get("measured"):
            tot["theorem_rows"] += r["metric"]["theorem_rows"]
            tot["def_rows"] += r["metric"]["def_rows"]
            tot["zero_theorems"] += r["metric"]["zero_theorems"]
            tot["zero_def_prop"] += r["metric"]["zero_def_prop"]
        if r.get("prop3"):
            p3 = r["prop3"]
            tot["declared"] += p3["declared_n"]
            tot["undeclared"] += p3["undeclared_n"]
            tot["predicate"] += p3["predicate_used_n"]
            tot["predicate_unused"] += p3["predicate_unused_n"]
            tot["asserted"] += p3["asserted_n"]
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
              "before a SIGMA is printed; the per-module numbers above are "
              "still measurements)")
        return s
    print("PROP3_SIGMA declared-obligation=%d undeclared-obligation=%d "
          "predicate-used=%d predicate-unused=%d obligation-asserted=%d "
          "(the three-class totals; only the undeclared/unused ones may "
          "degrade a verdict)"
          % (t["declared"], t["undeclared"], t["predicate"],
             t["predicate_unused"], t["asserted"]))
    print("SIGMA_TOTALS printed=%d theorem-rows=%d def-rows=%d "
          "def-Prop-rows=%d zero-axiom-rows=%d AXIOM-FREE-THEOREMS=%d "
          "choice-rows=%d"
          % (t["printed"], t["theorem_rows"], t["def_rows"],
             t["zero_def_prop"], t["zero_rows"], t["zero_theorems"],
             t["choice_rows"]))
    print("SIGMA_DEFROW_RULE zero-axiom-rows %d = %d theorems + %d def rows; a "
          "SIGMA that printed %d axiom-free theorems would be counting "
          "definitions and unproved obligations as proofs"
          % (t["zero_rows"], t["zero_theorems"],
             t["zero_rows"] - t["zero_theorems"], t["zero_rows"]))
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
# 8. AST audit of THIS file: no process, no dynamic evaluation, no `wc`
# --------------------------------------------------------------------------- #
SPAWN_NODES = ("subprocess", "Popen", "system", "popen", "spawnv", "fork",
               "execv", "runpy", "exec_module")


def ast_audit(source_text, path):
    tree = ast.parse(source_text)
    c = dict(subprocess=0, os_system=0, eval=0, exec=0, compile=0,
             import_=0, spawn_other=0, imports_subprocess=0, wc=0)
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
    # a literal "wc" anywhere is the only way a `wc -l` could hide here
    wc = sum(1 for n in ast.walk(tree)
             if isinstance(n, ast.Constant) and n.value == "wc")
    sub = sum(1 for n in ast.walk(tree)
              if isinstance(n, ast.Attribute)
              and getattr(n.value, "id", "") == "subprocess")
    blob = source_text.encode("utf-8")
    return dict(path=path, md5=md5_bytes(blob), lines=n_lines(blob),
                bytes=len(blob), subprocess=c["subprocess"] + sub,
                subprocess_run=c["subprocess"], os_system=c["os_system"],
                eval=c["eval"], exec=c["exec"], compile=c["compile"],
                imports_subprocess=c["imports_subprocess"],
                spawn_other=c["spawn_other"], wc=wc,
                other=c["os_system"] + c["eval"] + c["exec"] + c["compile"]
                + c["imports_subprocess"] + c["spawn_other"])


def print_ast_audit(sa):
    print("AST_AUDIT tool=%s md5=%s lines=%d bytes=%d"
          % (sa["path"], sa["md5"], sa["lines"], sa["bytes"]))
    print("AST_AUDIT_ALLOWED subprocess=%d subprocess_run=%d os.system=%d "
          "eval=%d exec=%d compile=%d imports_of_spawn_modules=%d other=%d "
          "(this tool starts ZERO processes)"
          % (sa["subprocess"], sa["subprocess_run"], sa["os_system"],
             sa["eval"], sa["exec"], sa["compile"], sa["imports_subprocess"],
             sa["other"]))
    print("AST_AUDIT_WC wc_subprocess_calls=%d wc_literal_nodes=%d "
          "(the line ruler is byte arithmetic: n_lines counts 0x0A bytes; no "
          "`wc -l` subprocess exists.  Both literal nodes are this audit's "
          "own bookkeeping -- the comparison and the `sa[\"wc\"]` key -- and "
          "subprocess_run=%d shows no process was started to get the number)"
          % (sa["subprocess_run"], sa["wc"], sa["subprocess_run"]))
    print("AST_AUDIT_OK=%s (a build, a Lean invocation or a dynamic call "
          "cannot hide in this file)"
          % ("yes" if (sa["subprocess"] == 0 and sa["other"] == 0
                       and sa["compile"] == 0) else "NO"))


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


def header():
    print(TIER_LINE)
    print(TIER_TOOL)
    print(SCOPE_LINE)


# --------------------------------------------------------------------------- #
# 9. self-test fixtures (TEXT fixtures: nothing here is compiled)
# --------------------------------------------------------------------------- #
SRC_FIXTURE = """import LangtonsAnt.Basic
/-
  a block comment that says sorry and admit and native_decide
  /- nested: sorry -/
-/
/-- docstring: this file contains no `sorry` and no `admit` -/

-- a line comment with sorry and admit after the dashes

/-- OPEN OBLIGATION (never asserted): the round-40 nullary case. -/
def s40_open : Prop := \u2200 n : Nat, n = n + 0

/-- A parameterised predicate, used by a theorem below. -/
def s40_pred (n : Nat) : Prop := n = n

def s40_threshold (n : Nat) : Nat := n + 1

theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

theorem s40_uses_pred : s40_pred 0 := rfl

#print axioms s40_threshold
#print axioms s40_witness
#print axioms s40_uses_pred
"""

# The round-39 defect in miniature: a `def : Prop` and a `def : Nat` both print
# "does not depend on any axioms" when they are printed.
LOG_FIXTURE = (
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n"
    "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n")

SRC_FIXTURE_PRINTED_OPEN = SRC_FIXTURE + "\n#print axioms s40_open\n"

LOG_FIXTURE_PRINTED_OPEN = (
    "'LangtonsAnt.S40.s40_open' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n"
    "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n")

LOG_FIXTURE_SORRY = (
    "'LangtonsAnt.S40.s40_threshold' depends on axioms: [sorryAx]\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n"
    "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n")

SRC_FIXTURE_LEAKY = SRC_FIXTURE.replace(
    "theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9",
    "theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := by sorry")

# The SAME log, the SAME name, a DIFFERENT declaration kind.
SRC_FIXTURE_THEOREM = SRC_FIXTURE.replace(
    "def s40_threshold (n : Nat) : Nat := n + 1",
    "theorem s40_threshold : 1 + 1 = 2 := rfl")

# Deceptive result types: none of these is a `def : Prop` of any class.
SRC_FIXTURE_NOTPROP = """import LangtonsAnt.Basic

def s40_arrow (p : Prop) : Prop \u2192 Prop := fun q => q

def s40_list : List Prop := []

def s40_nat (n : Nat) : Nat \u2192 Prop := fun k => k = n

def s40_propx : PropX := trivial

theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s40_witness
"""

# (c) a parameterised predicate that NO theorem mentions: still in the partial
# class when it is unprinted, because nothing in the file vouches for it.
SRC_FIXTURE_UNUSED_PRED = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n", "").replace(
    "#print axioms s40_uses_pred\n", "")

LOG_FIXTURE_UNUSED = (
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext, Quot.sound]\n")

# (a) the SAME nullary name with NO OPEN marker in its docstring.
SRC_FIXTURE_UNDECLARED = SRC_FIXTURE.replace(
    "/-- OPEN OBLIGATION (never asserted): the round-40 nullary case. -/",
    "/-- A bare nullary proposition; nothing is declared about it here. -/")

# (b) a nullary DECLARED obligation ASSERTED by a theorem: a defect path.
SRC_FIXTURE_ASSERTED = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_asserts : s40_open := fun n => rfl\n")

# `le_rfl`: in CODE, only in a docstring, and its replacement.
SRC_FIXTURE_LE_RFL = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_le : 0 \u2264 1 := le_rfl\n")
SRC_FIXTURE_LE_RFL_DOC = SRC_FIXTURE.replace(
    "/-- docstring: this file contains no `sorry` and no `admit` -/",
    "/-- docstring: `le_rfl` does not exist in this core build; use "
    "`Nat.le_refl`. -/")
SRC_FIXTURE_LE_RFL_FIXED = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_le : 0 \u2264 0 := Nat.le_refl 0\n")
SRC_FIXTURE_LE_RFL_LONGNAME = SRC_FIXTURE.replace(
    "theorem s40_uses_pred : s40_pred 0 := rfl\n",
    "theorem s40_uses_pred : s40_pred 0 := rfl\n\n"
    "theorem s40_le_rfl_helper : 1 = 1 := rfl\n")

SRC_FIXTURE_MEMCAP = """import LangtonsAnt.Basic

/-- OPEN OBLIGATION (never asserted). -/
def s40_open : Prop := \u2200 n : Nat, n = n + 0

theorem s40_witness : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

#print axioms s40_witness
"""

LOG_FIXTURE_MEMCAP = (
    "S40Fixture.lean:1:1: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:2:1: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:3:1: error: maximum number of errors (100; from option "
    "`maxErrors`) reached, exiting\n")

# The A314 SHAPE in miniature: an EXIT header, a memcap block, a tactic error
# and a TAGGED `unknown identifier` error (the line round 39's ruler missed).
LOG_FIXTURE_MIXED = (
    "# LEAD-GATE S40Fixture 2026-12-10T20:50:41+08:00 lean -M1536\n"
    "EXIT=1 wall=12s\n"
    "S40Fixture.lean:193:8: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:201:8: error: (kernel) excessive memory consumption "
    "detected\n"
    "S40Fixture.lean:125:4: error: No goals to be solved\n"
    "S40Fixture.lean:220:8: error(lean.unknownIdentifier): Unknown identifier "
    "`le_rfl`\n"
    "'LangtonsAnt.S40.s40_open' depends on axioms: [sorryAx]\n")

# A plain type error, NO memory marker: the class the memcap detector must not
# claim.
LOG_FIXTURE_TYPEERR = (
    "S40Fixture.lean:10:4: error: type mismatch\n"
    "  expected: Nat\n"
    "S40Fixture.lean:11:2: error(lean.unknownIdentifier): Unknown identifier "
    "`zzz`\n"
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n")

# The three bare numeral lines CaseI103's log opens with (real bytes, quoted).
LOG_FIXTURE_NUMERALS = (
    "10\n10\n20\n"
    "'LangtonsAnt.S40.s40_threshold' does not depend on any axioms\n"
    "'LangtonsAnt.S40.s40_witness' depends on axioms: [propext]\n")


LOG_FIXTURE_GHOST = LOG_FIXTURE + (
    "'LangtonsAnt.S40.s40_ghost' does not depend on any axioms\n")


def _w(path, text):
    d = os.path.dirname(path)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def mkfix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S40Fixture",
          archive=None):
    d = os.path.join(tmp, tag)
    arch = archive or os.path.join(d, "arch")
    _w(os.path.join(arch, "gate_%s.log" % module), logtext)
    _w(os.path.join(d, "src", module + ".lean"), srctext)
    return dict(archive=arch, src=os.path.join(d, "src", module + ".lean"),
                module=module)


def audit_fix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S40Fixture"):
    f = mkfix(tmp, tag, logtext, srctext, module)
    return audit_module(module, f["archive"], src_hint=f["src"])


def naive_def_prop_names(code):
    """Round 29's ruler: `^def \\w+ *: *Prop`.  Kept ONLY as a control."""
    return set(re.findall(
        r"(?m)^[ \t]*def[ \t]+([A-Za-z0-9_]+)[ \t]*:[ \t]*Prop", code))


def round39_unprinted_names(rec):
    """Round 39's ONE class: every `def : Prop` with no axiom row."""
    if rec["src"] is None or rec["log"] is None:
        return []
    printed = {r["short"] for r in rec["log"]["rows"]}
    return [d["name"] for d in rec["src"]["def_props"]
            if d["name"] not in printed]


# --------------------------------------------------------------------------- #
# 10. the self-test: 52 positive + 30 negative controls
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

    tmp = tempfile.mkdtemp(prefix="gate40-")
    try:
        clean = audit_fix(tmp, "clean", LOG_FIXTURE)
        printed_open = audit_fix(tmp, "printed_open", LOG_FIXTURE_PRINTED_OPEN,
                                 SRC_FIXTURE_PRINTED_OPEN)
        drained = audit_fix(tmp, "sorrylog", LOG_FIXTURE_SORRY)
        leaky = audit_fix(tmp, "leaky", LOG_FIXTURE, SRC_FIXTURE_LEAKY)
        memc = audit_fix(tmp, "memcap", LOG_FIXTURE_MEMCAP,
                         SRC_FIXTURE_MEMCAP)
        mixed = audit_fix(tmp, "mixed", LOG_FIXTURE_MIXED, SRC_FIXTURE_MEMCAP)
        typeerr = audit_fix(tmp, "typeerr", LOG_FIXTURE_TYPEERR)
        ghost = audit_fix(tmp, "ghost", LOG_FIXTURE_GHOST)
        unused = audit_fix(tmp, "unused", LOG_FIXTURE_UNUSED,
                           SRC_FIXTURE_UNUSED_PRED)
        undec = audit_fix(tmp, "undeclared", LOG_FIXTURE,
                          SRC_FIXTURE_UNDECLARED)
        asserted = audit_fix(tmp, "asserted", LOG_FIXTURE,
                             SRC_FIXTURE_ASSERTED)
        lerflc = audit_fix(tmp, "lerfl_code", LOG_FIXTURE, SRC_FIXTURE_LE_RFL)
        lerfld = audit_fix(tmp, "lerfl_doc", LOG_FIXTURE,
                           SRC_FIXTURE_LE_RFL_DOC)
        lerflf = audit_fix(tmp, "lerfl_fixed", LOG_FIXTURE,
                           SRC_FIXTURE_LE_RFL_FIXED)
        lerfll = audit_fix(tmp, "lerfl_longname", LOG_FIXTURE,
                           SRC_FIXTURE_LE_RFL_LONGNAME)
        numerals = audit_fix(tmp, "numerals", LOG_FIXTURE_NUMERALS)
        theotwin = audit_fix(tmp, "theotwin", LOG_FIXTURE, SRC_FIXTURE_THEOREM)
        notprop = audit_fix(tmp, "notprop", LOG_FIXTURE, SRC_FIXTURE_NOTPROP)
        empty_dir = os.path.join(tmp, "nodir")
        gone = audit_module("S40AbsentModule", empty_dir,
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
        # round-40 fixed regressions, from the real archive
        ci105 = rec_a314 = r149 = None
        a314_mc = ci105_mc = r149_mc = None
        if not missing("a314_log") and not missing("a314_src"):
            rec_a314 = audit_module("A314CutFreeEightThirteen",
                                    abspath("research/"
                                            "gate-logs-2026-12-10-round39"),
                                    src_hint=REG["a314_src"])
            a314_mc = rec_a314["mc"]
        if not missing("ci105_log") and not missing("ci105_src"):
            ci105 = audit_module(
                "CaseI105Family18Q8ClauseTable",
                abspath("research/gate-logs-2026-12-10-round39"),
                src_hint=REG["ci105_src"])
            ci105_mc = ci105["mc"]
        if not missing("r149_log") and not missing("r149_src"):
            r149 = audit_module(
                "Round149RankOneCorridorTenRepair",
                abspath("research/gate-logs-2026-12-10-round39"),
                src_hint=REG["r149_src"])
            r149_mc = r149["mc"]

        # ================= POSITIVE controls ============================== #
        # (1) the three-class split on the real CaseI105 bytes: the false
        #     positive that motivated round 40.
        add_pos("pos_ci105_three_class_counts", "4/3/1/0",
                lambda: "%d/%d/%d/%d" % (
                    ci105["prop3"]["total"], ci105["prop3"]["declared_n"],
                    ci105["prop3"]["predicate_used_n"],
                    ci105["prop3"]["undeclared_n"]),
                skip_if=ci105 is None)
        add_pos("pos_ci105_declared_obligation_names",
                "ci105_no_drift_open_obligation;"
                "ci105_q8_full_linear_excess_open_obligation;"
                "ci105_step_open_obligation",
                lambda: ";".join(ci105["prop3"]["declared"]),
                skip_if=ci105 is None)
        add_pos("pos_ci105_band0holds_is_a_predicate", "PREDICATE",
                lambda: ci105["prop3"]["by_name"]["ci105Band0Holds"]["class_"],
                skip_if=ci105 is None)
        add_pos("pos_ci105_verdict_is_pass", "PASS",
                lambda: ci105["verdict"], skip_if=ci105 is None)
        add_pos("pos_round39_false_positive_vs_round40_degrade", "4/0",
                lambda: "%d/%d" % (
                    len(round39_unprinted_names(ci105)),
                    prop3_degrade_count(ci105)),
                skip_if=ci105 is None)
        # (2) Round149: a genuine NULLARY declared obligation, never asserted.
        add_pos("pos_r149_three_class_counts", "1/1/0/0",
                lambda: "%d/%d/%d/%d" % (
                    r149["prop3"]["total"], r149["prop3"]["declared_n"],
                    r149["prop3"]["predicate_used_n"],
                    r149["prop3"]["undeclared_n"]),
                skip_if=r149 is None)
        add_pos("pos_r149_verdict_is_pass", "PASS",
                lambda: r149["verdict"], skip_if=r149 is None)
        # (3) A314: the real kernel-OOM record, classes and detectors.
        add_pos("pos_a314_three_class_counts", "2/1/1/1",
                lambda: "%d/%d/%d/%d" % (
                    rec_a314["prop3"]["total"],
                    rec_a314["prop3"]["declared_n"],
                    rec_a314["prop3"]["undeclared_n"],
                    rec_a314["prop3"]["asserted_n"]),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_asserted_obligation_name", "a314_honesty_boundary",
                lambda: ";".join(rec_a314["prop3"]["asserted"]),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_self_comment_contradicted", "CONTRADICTED",
                lambda: ("CONTRADICTED"
                         if ("never asserted" in rec_a314["src"]["raw"]
                             and rec_a314["prop3"]["asserted"])
                         else "consistent"),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_log_memcap_counts", "kernel-oom/25/22/3/1",
                lambda: "%s/%d/%d/%d/%s" % (
                    a314_mc["class_"], a314_mc["error_lines"],
                    a314_mc["memcap_n"], a314_mc["plain_n"],
                    "none" if a314_mc["exit"] is None else a314_mc["exit"]),
                skip_if=a314_mc is None)
        add_pos("pos_a314_log_sorryax_rows", "7",
                lambda: str(len(rec_a314["log"]["sorryax_rows"])),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_log_printed_rows", "23",
                lambda: str(rec_a314["log"]["printed"]),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_log_wrapped_rows", "26/23",
                lambda: "%d/%d" % (rec_a314["log"]["row_starts"],
                                   rec_a314["log"]["printed"]),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_log_le_rfl", "1",
                lambda: str(len(LE_RFL_RE.findall(
                    read_text(abspath(REG["a314_log"]))))),
                skip_if=missing("a314_log"))
        add_pos("pos_a314_source_repaired_to_nat_le_refl", "0/1",
                lambda: "%d/%d" % (rec_a314["src"]["lerfl"]["code_hits"],
                                   rec_a314["src"]["lerfl"]["replacement_hits"]),
                skip_if=rec_a314 is None)
        add_pos("pos_a314_verdict_is_kernel_oom", "REJECTED_BY_MEMORY",
                lambda: rec_a314["verdict"], skip_if=rec_a314 is None)
        add_pos("pos_a314_source_clean_log_dirty", "0/7",
                lambda: "%d/%d" % (rec_a314["src"]["sorry_in_code"],
                                   len(rec_a314["log"]["sorryax_rows"])),
                skip_if=rec_a314 is None)
        add_pos("pos_ghost_row_is_a_defect_path", "s40_ghost",
                lambda: ";".join(ghost["metric"]["rows_by_kind"][
                    KIND_UNMATCHED]))
        # (4) the three classes in miniature, on the synthetic record.
        add_pos("pos_fixture_three_class_counts", "2/1/1/0",
                lambda: "%d/%d/%d/%d" % (
                    clean["prop3"]["total"], clean["prop3"]["declared_n"],
                    clean["prop3"]["predicate_used_n"],
                    clean["prop3"]["undeclared_n"]))
        add_pos("pos_fixture_declared_obligation_never_degrades", "PASS",
                lambda: clean["verdict"])
        add_pos("pos_unused_predicate_is_partial", "PASS_PARTIAL",
                lambda: unused["verdict"])
        add_pos("pos_undeclared_obligation_is_partial", "PASS_PARTIAL",
                lambda: undec["verdict"])
        add_pos("pos_asserted_obligation_is_a_defect", "PASS_PARTIAL",
                lambda: asserted["verdict"])
        add_pos("pos_asserted_obligation_is_named", "s40_open",
                lambda: ";".join(asserted["prop3"]["asserted"]))
        add_pos("pos_parameterised_assertion_is_not_an_obligation", "0",
                lambda: str(len(clean["prop3"]["asserted"])))
        # (5) the round-39 def-row rule is KEPT and re-measured.
        add_pos("pos_def_row_split", "def-Prop=1 def-other=1",
                lambda: "def-Prop=%d def-other=%d" % (
                    printed_open["metric"]["def_prop_rows"],
                    printed_open["metric"]["def_other_rows"]))
        add_pos("pos_def_prop_row_is_not_an_axiom_free_theorem", "3/1",
                lambda: "%d/%d" % (
                    printed_open["metric"]["zero_total"],
                    printed_open["metric"]["zero_theorems"]))
        add_pos("pos_decomment_scan", "0/0/4/3",
                lambda: "%d/%d/%d/%d" % (
                    clean["src"]["sorry_in_code"],
                    clean["src"]["admit_in_code"],
                    clean["src"]["sorry_in_raw"],
                    clean["src"]["admit_in_raw"]))
        # (6) the le_rfl detector, positive and replacement.
        add_pos("pos_le_rfl_in_code", "1/0",
                lambda: "%d/%d" % (lerflc["src"]["lerfl"]["code_hits"],
                                   lerflc["src"]["lerfl"]["replacement_hits"]))
        add_pos("pos_le_rfl_replacement_is_nat_le_refl", "0/1",
                lambda: "%d/%d" % (lerflf["src"]["lerfl"]["code_hits"],
                                   lerflf["src"]["lerfl"]["replacement_hits"]))
        add_pos("pos_lerfl_in_source_with_clean_log_is_a_defect",
                "1", lambda: str(len([d for d in lerflc["defects"]
                                      if d.startswith("LERFL_IN_SOURCE")])))
        # (7) the memory-cap detector, on fixtures and on the real log.
        add_pos("pos_memcap_class_and_counts", "kernel-oom/3/2/0/none",
                lambda: "%s/%d/%d/%d/%s" % (
                    memc["mc"]["class_"], memc["mc"]["error_lines"],
                    memc["mc"]["memcap_n"], memc["mc"]["plain_n"],
                    "none" if memc["mc"]["exit"] is None
                    else memc["mc"]["exit"]))
        add_pos("pos_mixed_memcap_counts", "kernel-oom/4/2/2/1",
                lambda: "%s/%d/%d/%d/%s" % (
                    mixed["mc"]["class_"], mixed["mc"]["error_lines"],
                    mixed["mc"]["memcap_n"], mixed["mc"]["plain_n"],
                    "none" if mixed["mc"]["exit"] is None
                    else mixed["mc"]["exit"]))
        add_pos("pos_tagged_error_line_is_counted", "1",
                lambda: str(mixed["mc"]["tagged_n"]))
        add_pos("pos_typeerror_class_and_counts", "type-error/2/0/2/none",
                lambda: "%s/%d/%d/%d/%s" % (
                    typeerr["mc"]["class_"], typeerr["mc"]["error_lines"],
                    typeerr["mc"]["memcap_n"], typeerr["mc"]["plain_n"],
                    "none" if typeerr["mc"]["exit"] is None
                    else typeerr["mc"]["exit"]))
        # (8) inherited rules.
        add_pos("pos_log_sorryax_with_clean_source", "FAIL/1/0",
                lambda: "%s/%d/%d" % (
                    drained["verdict"], len(drained["log"]["sorryax_rows"]),
                    drained["src"]["sorry_in_code"]))
        recs = [clean, gone, memc]
        add_pos("pos_aggregate_partition", "1/0/1/0/1=REJECTED_PRESENT",
                lambda: "%d/%d/%d/%d/%d=%s" % (
                    aggregate(recs)["partition"]["all_pass"],
                    aggregate(recs)["partition"]["partial"],
                    aggregate(recs)["partition"]["rejected"],
                    aggregate(recs)["partition"]["failed"],
                    aggregate(recs)["partition"]["missing"],
                    aggregate(recs)["name"]))
        stray = os.path.join(tmp, "stray")
        _w(os.path.join(stray, "gate_S40Fixture.log"), LOG_FIXTURE)
        md5_before = md5_file(os.path.join(stray, "gate_S40Fixture.log"))
        dest_dir = os.path.join(tmp, "fixed", "arch")
        run1 = fix_move(["S40Fixture"], dest_dir, stray_dirs=(stray,),
                        min_age=0, quiet=True)
        run2 = fix_move(["S40Fixture"], dest_dir, stray_dirs=(stray,),
                        min_age=0, quiet=True)
        add_pos("pos_fixmove_first_run", "1/1/0",
                lambda: "%d/%d/%d" % (run1["moved"], run1["eligible"],
                                      run1["refused"]))
        add_pos("pos_fixmove_bytes_preserved", md5_before,
                lambda: md5_file(os.path.join(dest_dir,
                                              "gate_S40Fixture.log")))
        young = os.path.join(tmp, "young")
        _w(os.path.join(young, "gate_S40Young.log"), LOG_FIXTURE)
        guard = fix_move(["S40Young"], os.path.join(tmp, "young_arch"),
                         stray_dirs=(young,), min_age=3600, quiet=True)
        add_pos("pos_fixmove_refuses_a_young_file", "REFUSED/0",
                lambda: "%s/%d" % (
                    "REFUSED" if guard["refused"] == 1 else "MOVED",
                    guard["moved"]))
        add_pos("pos_numeral_lines_are_not_rows", "2/5",
                lambda: "%d/%d" % (numerals["log"]["printed"],
                                   numerals["log"]["lines"]))
        add_pos("pos_duplicate_rows_are_counted_separately", "3/3",
                lambda: "%d/%d" % (parse_log(LOG_FIXTURE + LOG_FIXTURE)
                                   ["duplicates"],
                                   parse_log(LOG_FIXTURE + LOG_FIXTURE)
                                   ["distinct"]))
        # (9) the round-37/38/39 real-byte records, kept.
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
        add_pos("pos_casei103_non_row", "56/3/10|10|20",
                lambda: "%d/%d/%s" % (
                    c103_log["printed"], len(c103_log["non_row"]),
                    "|".join(d["text"] for d in c103_log["non_row"])),
                skip_if=missing("casei103_log"))
        add_pos("pos_a310_doc_vs_name", "CONFUSABLE/11/12/1",
                lambda: "%s/%d/%d/%d" % (
                    a310_doc["state"], a310_doc["pairs"][0]["doc_L"],
                    a310_doc["pairs"][0]["name_L"],
                    a310_doc["pairs"][0]["delta"]),
                skip_if=missing("a310_src"))
        add_pos("pos_a310_defrow", "134/134/0",
                lambda: "%d/%d/%d" % (
                    a310_metric["prints"], a310_metric["theorem_rows"],
                    a310_metric["def_rows"]),
                skip_if=missing("a310_log") or missing("a310_src"))
        add_pos("pos_parameterised_def_prop_s102", "PREDICATE:s102_decides",
                lambda: ",".join("PREDICATE:%s" % r["name"]
                                 for r in s102["prop3"]["rows"]
                                 if r["name"] == "s102_decides") or "MISSED",
                skip_if=missing("s102_src"))
        add_pos("pos_parameterised_def_prop_botflux",
                "PREDICATE_UNUSED:BotFluxOccupied",
                lambda: ",".join("PREDICATE_UNUSED:%s" % r["name"]
                                 for r in s98["prop3"]["rows"]
                                 if r["name"] == "BotFluxOccupied") or "MISSED",
                skip_if=missing("s98_src"))
        add_pos("pos_naive_ruler_misses_both", "missed_both",
                lambda: "missed_both" if not (
                    {"s102_decides"} & naive_def_prop_names(s102["code"])
                    or {"BotFluxOccupied"} & naive_def_prop_names(s98["code"]))
                else "naive_ruler_would_have_found_it",
                skip_if=missing("s102_src") or missing("s98_src"))
        add_pos("pos_ruler_rejects_non_Prop_result_types", "none",
                lambda: ",".join(d["name"]
                                 for d in notprop["src"]["def_props"])
                or "none")

        # ================= NEGATIVE controls ============================== #
        add_neg("neg_ci105_band0holds_is_not_declared_obligation",
                "DECLARED_OBLIGATION",
                lambda: ci105["prop3"]["by_name"]["ci105Band0Holds"]["class_"],
                mode="NE", skip_if=ci105 is None)
        add_neg("neg_ci105_is_not_partial", "PASS_PARTIAL",
                lambda: ci105["verdict"], mode="NE", skip_if=ci105 is None)
        add_neg("neg_r149_is_not_partial", "PASS_PARTIAL",
                lambda: r149["verdict"], mode="NE", skip_if=r149 is None)
        add_neg("neg_a314_verdict_is_not_fail", "FAIL",
                lambda: rec_a314["verdict"], mode="NE",
                skip_if=rec_a314 is None)
        add_neg("neg_memcap_count_is_not_error_count", "22",
                lambda: str(a314_mc["error_lines"]), mode="NE",
                skip_if=a314_mc is None)
        add_neg("neg_memcap_is_not_a_type_error", "type-error",
                lambda: a314_mc["class_"], mode="NE", skip_if=a314_mc is None)
        add_neg("neg_type_error_is_not_kernel_oom", "kernel-oom",
                lambda: typeerr["mc"]["class_"], mode="NE")
        add_neg("neg_fixture_declared_obligation_is_not_partial",
                "PASS_PARTIAL", lambda: clean["verdict"], mode="NE")
        add_neg("neg_unused_predicate_is_not_pass", "PASS",
                lambda: unused["verdict"], mode="NE")
        add_neg("neg_undeclared_obligation_is_not_pass", "PASS",
                lambda: undec["verdict"], mode="NE")
        add_neg("neg_undeclared_obligation_is_not_declared",
                "DECLARED_OBLIGATION",
                lambda: undec["prop3"]["by_name"]["s40_open"]["class_"],
                mode="NE")
        add_neg("neg_asserted_obligation_is_not_pass", "PASS",
                lambda: asserted["verdict"], mode="NE")
        add_neg("neg_le_rfl_in_a_docstring_is_not_code", "2",
                lambda: str(lerfld["src"]["lerfl"]["code_hits"]), mode="NE")
        add_neg("neg_le_rfl_in_a_longer_name_is_not_a_hit", "1",
                lambda: str(lerfll["src"]["lerfl"]["code_hits"]), mode="NE")
        add_neg("neg_comment_sorry_is_not_code", "2",
                lambda: str(clean["src"]["sorry_in_code"]), mode="NE")
        add_neg("neg_clean_log_is_not_fail", "FAIL",
                lambda: clean["verdict"], mode="NE")
        add_neg("neg_leaky_source_is_not_pass", "PASS",
                lambda: leaky["verdict"], mode="NE")
        add_neg("neg_memcap_is_not_a_theorem_failure", "FAIL",
                lambda: memc["verdict"], mode="NE")
        add_neg("neg_absent_record_is_not_pass", "PASS",
                lambda: gone["verdict"], mode="NE")
        add_neg("neg_def_prop_row_is_not_in_theorem_rows", "yes",
                lambda: "yes" if "r148_blank_dominates" in
                (r148_metric or {}).get("rows_by_kind", {}).get(
                    KIND_THEOREM, []) else "no", mode="NE",
                skip_if=missing("r148_log") or missing("r148_src"))
        add_neg("neg_sigma_does_not_count_def_rows_as_theorems", "3",
                lambda: str(sigma([printed_open])["totals"]["zero_theorems"]),
                mode="NE")
        add_neg("neg_fixmove_second_run_moves_nothing", "1",
                lambda: str(run2["moved"]), mode="NE")
        add_neg("neg_r148_zero_theorems_is_not_sixteen", "16",
                lambda: str(r148_metric["zero_theorems"]), mode="NE",
                skip_if=missing("r148_log") or missing("r148_src"))
        add_neg("neg_casei103_line_count_is_not_printed", "59",
                lambda: str(c103_log["printed"]), mode="NE",
                skip_if=missing("casei103_log"))
        add_neg("neg_a310_docstring_does_not_agree", "agree",
                lambda: "agree" if a310_doc["state"] == "CONFUSABLE"
                and a310_doc["pairs"][0]["doc_L"] ==
                a310_doc["pairs"][0]["name_L"] else "disagree", mode="NE",
                skip_if=missing("a310_src"))
        add_neg("neg_no_wc_subprocess", "1",
                lambda: str(ast_audit(read_text(abspath(SELF_REL)),
                                      SELF_REL)["subprocess_run"]), mode="NE")
        add_neg("neg_no_compile_call", "1",
                lambda: str(ast_audit(read_text(abspath(SELF_REL)),
                                      SELF_REL)["compile"]), mode="NE")
        add_neg("neg_ghost_row_is_not_pass", "PASS",
                lambda: ghost["verdict"], mode="NE")
        add_neg("neg_a314_log_is_not_clean", "clean",
                lambda: a314_mc["class_"], mode="NE", skip_if=a314_mc is None)

        # the mutation probe: the ONLY non-literal expectation, named in
        # ARTIFACT_CHECK and counted in the denominator.
        mutated = audit_fix(tmp, "mut", LOG_FIXTURE.replace(
            "'LangtonsAnt.S40.s40_uses_pred' does not depend on any axioms\n",
            "'LangtonsAnt.S40.s40_uses_pred' depends on axioms: [propext]\n"))
        add_neg("neg_artifact_mutation_detected",
                clean["metric"]["zero_total"],
                lambda: mutated["metric"]["zero_total"], mode="NE",
                literal=False)

        # ---------------- run every control ------------------------------- #
        sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
        pin = predecessor_pin()
        header()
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
                print("case=%-52s kind=%-3s SKIPPED reason=%s"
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
            print("case=%-52s kind=%-3s %s expected=%s got=%s"
                  % (c["name"], c["kind"], "PASS" if ok else "FAIL", shown,
                     got))
        print("SELFTEST_CASE_LIST_END")

        executed = [c for c in cases if c["name"] not in skipped]
        n_pos = sum(1 for c in executed if c["kind"] == "POS")
        n_neg = sum(1 for c in executed if c["kind"] == "NEG")
        denom = n_pos + n_neg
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
              "this file, so the two cannot be confused)"
              % (passed["POS"], denom, total_pass, denom))
        print("SELFTEST_DENOM_IS_P_PLUS_N=%s P=%d N=%d DENOM=%d"
              % ("yes" if denom == n_pos + n_neg else "NO", n_pos, n_neg,
                 denom))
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
              "bytes read before the control was written; the mutation "
              "probe's expectation is the UNMUTATED audit of the same record "
              "and it is counted in the denominator)"
              % (literal_n, len(executed), exempt))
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
            and sa["compile"] == 0 and pin["pinned"] and n_pos >= 20 \
            and n_neg >= 20
        if failed:
            print("SELFTEST_FAILURES=%s" % failed)
        if not pin["pinned"]:
            print("SELFTEST_PREDECESSOR_PIN=NO (the pinned predecessor bytes "
                  "moved; the engine named in the header is not the engine on "
                  "disk)")
        print("SELFTEST_THREE_CLASS=DECLARED_OBLIGATION|UNDECLARED_OBLIGATION|"
              "PREDICATE(+PREDICATE_UNUSED) covered_by_controls=%s"
              % ("yes" if ok else "NO"))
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
            p3 = r.get("prop3") or {}
            print("DEFROW_SUMMARY module=%-34s verdict=%-22s printed=%-4s "
                  "theorem-rows=%-4s def-Prop-rows=%-3s "
                  "zero-axiom-theorems=%-3s declared=%s predicate=%s "
                  "defects=%d flags=%d"
                  % (mod, r["verdict"],
                     r["log"]["printed"] if r["log"] else "--",
                     m["theorem_rows"] if m.get("measured") else "--",
                     m["def_prop_rows"] if m.get("measured") else "--",
                     m["zero_theorems"] if m.get("measured") else "--",
                     p3.get("declared_n", "--"), p3.get("predicate_used_n",
                                                       "--"),
                     len(r["defects"]), len(r["flags"])))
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
        print("PROP3_SIGMA declared-obligation=%d undeclared-obligation=%d "
              "predicate-used=%d predicate-unused=%d obligation-asserted=%d"
              % (t["declared"], t["undeclared"], t["predicate"],
                 t["predicate_unused"], t["asserted"]))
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
    print("AST_AUDIT subprocess=%d os.system=%d eval=%d exec=%d compile=%d "
          "other=%d" % (sa["subprocess"], sa["os_system"], sa["eval"],
                        sa["exec"], sa["compile"], sa["other"]))
    inputs = [r["log_path"] for r in recs if r["log_path"]] + \
             [r["src_path"] for r in recs if r["src_path"]]
    print("INPUT_SNAPSHOT_MD5=%s (names + sizes + md5 of %d inputs; no mtime, "
          "so a second run is identical)" % (snapshot_md5(inputs),
                                             len(inputs)))
    mv = move_candidates([m for (m, _s) in modules], abspath(archive),
                         ("/tmp",), 60)
    print("MOVE_ELIGIBLE=%d (nothing was moved: `--fix-move` is never implied)"
          % sum(1 for c in mv if c["action"] == "MOVE"))
    word_ok = (agg["name"] == aggregate(recs)["name"])
    ok = (agg["name"] == "ALL_PASS") and sa["subprocess"] == 0 \
        and sa["other"] == 0 and pin["pinned"]
    print("AGGREGATE_WORD_CONSISTENT=%s (GATE_VERDICT reprinted from the same "
          "partition it printed)" % ("yes" if word_ok else "NO"))
    print("ALL_EXIT_RULE_LEGACY=0 iff (GATE_VERDICT==ALL_PASS and AST clean and "
          "predecessor pin yes) -> %s" % ("0" if ok else "1"))
    return dict(ok=ok, recs=recs, agg=agg, sa=sa, pin=pin)


def regression_expectations(recs):
    """Every manifest record's verdict against its PINNED expectation."""
    fired, n_ok = [], 0
    for r in recs:
        exp = EXPECT.get(r["module"])
        if exp is None:
            print("REGRESSION_EXPECT module=%s pinned=none measured=%s "
                  "(no expectation: reported, not counted)"
                  % (r["module"], r["verdict"]))
            continue
        match = (r["verdict"] == exp)
        n_ok += 1 if match else 0
        fired.append(match)
        print("REGRESSION_EXPECT module=%s pinned=%s measured=%s match=%s"
              % (r["module"], exp, r["verdict"], "yes" if match else "NO"))
    print("REGRESSION_EXPECT_OK=%d/%d (a verdict that MOVED is a measurement "
          "that moved; it is printed, not smoothed)"
          % (n_ok, len(fired)))
    return n_ok, len(fired)


def log_audit_mode(path):
    p = abspath(path)
    header()
    blob = read_bytes(p)
    text = read_text(p)
    log = parse_log(text)
    mc = memory_cap_report(text)
    print("LOG_AUDIT path=%s md5=%s lines=%d bytes=%d printed=%d row_starts=%d "
          "non_row=%d prose=%d dup=%d"
          % (rel(p), md5_bytes(blob), n_lines(blob), len(blob), log["printed"],
             log["row_starts"], len(log["non_row"]), len(log["prose"]),
             log["duplicates"]))
    print("LOG_AUDIT_CHOICE rows=%d of %d"
          % (len(log["choice_rows"]), log["printed"]))
    print("LOG_AUDIT_SORRYAX rows=%d word_hits=%d (LOG bytes only)"
          % (len(log["sorryax_rows"]), log["sorryax_word_hits"]))
    print_memcap(mc, tag="")
    print("LOG_AUDIT_LERFL word_hits=%d replacement=%s"
          % (len(LE_RFL_RE.findall(text)), LE_RFL_REPLACEMENT))
    for d in log["non_row"]:
        print("LOG_AUDIT_NON_ROW line=%d text=%r" % (d["line"], d["text"]))
    verdict = "PASS"
    if mc["kernel_oom"]:
        verdict = "REJECTED_BY_MEMORY"
    elif log["errors"]:
        verdict = "REJECTED_COMPILE_ERROR"
    elif log["sorryax_rows"] or log["printed"] == 0:
        verdict = "FAIL"
    print("LOG_AUDIT_VERDICT=%s" % verdict)
    return verdict == "PASS"


def scan_mode(path, defrows_only=False):
    p = abspath(path)
    header()
    src = scan_source(p)
    p3 = src["prop3"]
    print("SCAN source=%s md5=%s lines=%d bytes=%d" %
          (rel(p), src["md5"], src["lines"], src["n_bytes"]))
    print("SCAN_TARGETS theorems=%d defs=%d abbrevs=%d print_targets=%d"
          % (len(src["theorems"]), len(src["defs"]), len(src["abbrevs"]),
             len(src["print_targets"])))
    print("SCAN_CODE sorry=%d admit=%d forbidden=%s axiom_decls=%d opaque=%d"
          % (src["sorry_in_code"], src["admit_in_code"],
             {k: v for (k, v) in src["forbidden_code"].items() if v} or "none",
             src["axiom_decls"], src["opaque_decls"]))
    print("SCAN_PROP3 total=%d declared-obligation=%d undeclared-obligation=%d "
          "predicate-used=%d predicate-unused=%d asserted=%d"
          % (p3["total"], p3["declared_n"], p3["undeclared_n"],
             p3["predicate_used_n"], p3["predicate_unused_n"],
             p3["asserted_n"]))
    print("SCAN_PROP3_NAMES DECLARED_OBLIGATION=%s UNDECLARED_OBLIGATION=%s "
          "PREDICATE=%s PREDICATE_UNUSED=%s OBLIGATION_ASSERTED=%s"
          % (p3["declared"], p3["undeclared"], p3["predicate_used"],
             p3["predicate_unused"], p3["asserted"]))
    for r in p3["rows"]:
        print("SCAN_PROP3_ROW name=%s line=%d class=%s nullary=%s binders=%r "
              "doc_line=%s declared_open=%s used=%s asserted=%s doc=%r"
              % (r["name"], r["line"], r["class_"], r["nullary"],
                 r["binder_slice"], r["doc_line"], r["declared_open"],
                 r["used"], r["asserted"], r["doc"]))
    print("SCAN_DEF_PROP n=%d names=%s"
          % (len(src["def_props"]), [d["name"] for d in src["def_props"]]))
    print("SCAN_DEF_PROP_FAKE names=%s (body is exactly `True`: a verdict "
          "input)" % src["fake_obligations"])
    print_le_rfl(src, tag="")
    if defrows_only:
        print("SCAN_DEF_OTHER n=%d names=%s"
              % (len(src["def_others"]), src["def_others"]))
        d = docstring_break_audit(src)
        print("SCAN_DOC_VS_NAME state=%s pairs=%s"
              % (d["state"], [(p["doc_L"], p["name_L"], p["delta"])
                              for p in d["pairs"]]))
    return True


def log_memcap_mode(path):
    p = abspath(path)
    header()
    text = read_text(p)
    mc = memory_cap_report(text)
    print("MEMCAP_AUDIT path=%s md5=%s" % (rel(p),
                                           md5_bytes(read_bytes(p))))
    print_memcap(mc, tag="")
    print("MEMCAP_VERDICT=%s" % mc["class_"])
    return mc["class_"] in ("kernel-oom", "type-error", "clean")


def ast_crosscheck_mode():
    p = abspath(SELF_REL)
    sa = ast_audit(read_text(p), SELF_REL)
    header()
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
                       and sa["other"] == 0 and sa["compile"] == 0)
             else "NO"))
    return own == sa["lines"] and sa["subprocess"] == 0 and sa["other"] == 0 \
        and sa["compile"] == 0


def all_mode(modules, archive, quiet=False, rows=False):
    print("ALL_MODE selftest_then_batch modules=%d archive=%s"
          % (len(modules), rel(abspath(archive))))
    ok_self = selftest()
    print("ALL_SELFTEST=%s" % ("OK" if ok_self else "FAIL"))
    print("")
    header()
    print("ROUND=%s MODE=all ARCHIVE=%s modules=%d"
          % (ROUND, rel(abspath(archive)), len(modules)))
    r = run_batch(modules, archive, quiet=quiet, rows=rows)
    print("GATE_VERDICT_IS_CAMPAIGN_WORD=yes (it is NOT the exit code: "
          "GATE_VERDICT=%s reports the CAMPAIGN's record state, including the "
          "real kernel-OOM record in this archive)" % r["agg"]["name"])
    n_ok, n_exp = regression_expectations(r["recs"])
    tool_ok = (ok_self and r["sa"]["subprocess"] == 0 and r["sa"]["other"] == 0
               and r["sa"]["compile"] == 0 and r["pin"]["pinned"]
               and n_ok == n_exp and n_exp > 0)
    print("ALL_EXIT_RULE=0 iff (SELFTEST=OK and own AST clean and predecessor "
          "pin yes and every REGRESSION_EXPECT matched) -> %s"
          % ("0" if tool_ok else "1"))
    print("ALL_EXIT_CODE_MEANS_TOOL_CONSISTENT=yes (a wrong measurement breaks "
          "a selftest control or a pinned expectation, so it cannot exit 0)")
    print("END_RUN round=%s mode=all" % ROUND)
    return tool_ok


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-40 gate-record audit tool (tier: evidence)")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--modules", default=None,
                    help="comma-separated module names (or Name:path/File.lean)")
    ap.add_argument("--archive", default=None)
    ap.add_argument("--rows", action="store_true")
    ap.add_argument("--log-audit", default=None)
    ap.add_argument("--memcap", default=None,
                    help="classify one compile log on the memory axis")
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
    if args.memcap:
        return 0 if log_memcap_mode(args.memcap) else 1

    if args.modules:
        modules = parse_modules(args.modules)
        for k, (m, s) in enumerate(modules):
            if s is None:
                modules[k] = (m, None)
    else:
        modules = list(MANIFEST)
    archive = args.archive or DEFAULT_ARCHIVE

    if args.fix_move:
        header()
        r = fix_move([m for (m, _s) in modules], archive,
                     stray_dirs=tuple(args.stray_dir.split(",")),
                     dry_run=args.dry_run, min_age=args.min_age)
        return 0 if (r["refused"] == 0) else 1

    if args.all:
        return 0 if all_mode(modules, archive, quiet=args.quiet,
                             rows=args.rows) else 1
    if args.selftest:
        return 0 if selftest() else 1

    header()
    print("ROUND=%s MODE=%s ARCHIVE=%s modules=%d"
          % (ROUND, "quiet" if args.quiet else "batch", rel(abspath(archive)),
             len(modules)))
    r = run_batch(modules, archive, quiet=args.quiet, rows=args.rows)
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
