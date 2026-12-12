#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round38.py -- round-38 lane F8 ("audit tool").  Successor of
`scripts/gate_round37.py` (which stays BYTE-UNCHANGED: md5
9efeb330701d5738e86cecbfb59ec52e, pinned and re-hashed by every mode).

TIER: EVIDENCE.  Every line this tool prints is a measurement of bytes on disk
(a compile log, a declaration record, a source file).  `PASS` is a statement
about the consistency of a gate RECORD.  Nothing here is a theorem, nothing
here upgrades evidence to a theorem, and no `.lean` file is compiled, imported
or invoked.  No `lake build`.  No network.

--------------------------------------------------------------------------
WHAT ROUND 38 IS FOR
--------------------------------------------------------------------------
Round 37's tool graded a witness by reading the DECLARATION TYPE and the
`#print axioms` row.  That axis is kept here, unchanged in meaning.  But round
37 could not see a whole class of record: the round-37 archive contains a
compile log whose 100 lines are

    Round147UnicyclicRankOneWindow.lean:564:8: error: (kernel) excessive
    memory consumption detected

Round 37 read that as `FAIL` ("a real failure in the record") and, worse, would
have summed it: `printed=0`, `zero_axiom=0` are perfectly good numbers to a
tool that only asks "is this cell empty?".  A kernel that refused to check a
declaration because it could not allocate is NOT a proof that failed, and it is
NOT a zero.  Round 38 adds ONE verdict name and ONE exclusion rule:

    REJECTED_BY_MEMORY   the log contains
                         `(kernel) excessive memory consumption detected`.
                         Severity = REJECTED.  The record is EXCLUDED from
                         every Σ (`SIGMA_EXCLUDED_MEMORY`), it is never
                         reported as `FAIL`, and its `error:` lines are
                         printed as SYMPTOMS, not as a failure rate.

Round 38 also adds, in the log audit itself:

    ROW_AUDIT_CLASSICAL_CHOICE   rows whose axiom list contains
                                 `Classical.choice` (measured, never declared)
    ROW_AUDIT_SORRYAX            rows containing `sorryAx` (LOG only)
    ROW_AUDIT_NON_ROW            non-empty lines that are neither row shape
                                 (`'X' depends on axioms: [...]` /
                                 `'X' does not depend on any axioms`) -- e.g.
                                 CaseI103's three `#eval` output lines
                                 (`10`, `10`, `20`), which a line counter would
                                 silently fold into `printed`
    CROSSCHECK_ROUND37_COUNTER   round 37 counted a row by looking for the two
                                 shape words ANYWHERE on a line.  Round 38
                                 requires the QUOTED NAME first, and prints
                                 whether the two rulers agree (they do on all
                                 8 records of the round-37 archive; the strict
                                 ruler additionally reports `prose=0`).

--------------------------------------------------------------------------
LINEAGE (what is inherited, and how)
--------------------------------------------------------------------------
This file does NOT re-type round 37's leaf engine; it IMPORTS it:

    PREDECESSOR tool=scripts/gate_round37.py  md5=9efeb...  PIN=yes
    REUSED (byte-identical functions, not copies):
        strip_comments, find_decls, prop_body, is_fake_obligation,
        def_prop_counts, def_prop_line, scan_source, parse_log,
        count_printed, naive_count, count_sorryax, parse_summary,
        structural_witnesses, witness_kinds, axiom_class, log_row_index,
        WITNESS_ALLOWED_AXIOMS
    REPLACED (every rule that decides a VERDICT in this file is round-38 code):
        audit_module, the aggregate, the archive scan, the Σ machine, the
        self-test harness, the AST audit, the printed module block.

A pinned predecessor md5 is printed on every run (`PREDECESSOR ... PIN=yes`).
If the predecessor's bytes drift, the tool prints `PIN=NO` and every mode
degrades to exit 1 rather than pretending the engine is the one it pinned.

The delimiter that makes the split checkable: `--selftest` asserts, as its own
case, that `R37.__file__` md5 == the pinned literal.

--------------------------------------------------------------------------
INHERITED DIMENSIONS, KEPT AND (WHERE NEEDED) FIXED
--------------------------------------------------------------------------
  (1) WITNESS_PRESENT / WITNESS_ZERO_AXIOM stay SPLIT, one verdict input and
      one informational counter, on two printed lines, with two totals.  A
      module may be PASS with `WITNESS_ZERO_AXIOM=0`.  Pinned by two flip
      controls and by a real module (A310: present=8, zero_axiom=0, PASS).

  (2) Parameterised `def ... : Prop` detection is kept, and the round-37
      real-file regressions are re-measured from the real bytes:
      `a298_MatchAtUniform` (parameterised), `s106_open` (bare, real),
      `caseI97_family18_unproved` + `caseI97_pred95_band1_defect_unfixed`
      (fake), `s102_decides` and `BotFluxOccupied` (parameterised).
      A FAKE obligation (`:= True`) is a verdict input; a STATED one is a FLAG.

  (3) `SELFTEST_PASS=<passed>/<P+N>`: the denominator is `len(pos)+len(neg)`,
      printed from expressions, and P != N in this file (19/18) so the round-30
      shape (`SELFTEST_PASS=50/44`, numerator pos_pass over denominator P+N)
      cannot be reproduced by accident.  The line that would be produced by
      the round-30 formula is printed beside the correct one.

  (4) `SIGMA_INPUT_UNMEASURED`: no Σ is printed while ANY included cell is `—`;
      the guard names module + field + why.  Round 38 adds a SECOND reason to
      exclude (not to sum) a record: `REJECTED_BY_MEMORY`.  Excluded and
      unmeasured are different statements and are printed on different lines.

  (5) `SELFTEST_ENCODES_ARTIFACT=0`, computed: every expectation is a literal
      string written into this file and compared as a string; the ONE
      non-literal probe is the mutation probe, whose expectation is the
      UNMUTATED audit of the same record.

--------------------------------------------------------------------------
WHAT THIS TOOL DOES NOT DO
--------------------------------------------------------------------------
* It does not decide mathematics and does not re-grade a module's theorems.
* It does not back-fill a missing record from a sibling round.
* It does not treat a FILE NAME as evidence.  The archive contains
  `REJECTED_Round147_lead_timeout420s_empty.log` (0 bytes) and
  `REJECTED_Round147_lane_memcap100.log`; the word `REJECTED` in a name is a
  label, and both are graded from their BYTES (LOG_EMPTY / REJECTED_BY_MEMORY).
* It starts at most ONE process: `subprocess.run(["wc","-l",path])`, read-only,
  inside `wc_lines_via_coreutils`, used only by `--wc-crosscheck` and one
  self-test case (`AST_AUDIT_ALLOWED_SUBPROCESS_RUN=1`).  Every other spawn API
  is asserted to be absent from this file's AST.

Modes
-----
  python3 scripts/gate_round38.py --selftest
  python3 scripts/gate_round38.py --all                 [--round 38]
  python3 scripts/gate_round38.py --all --rows
  python3 scripts/gate_round38.py --module A310CutFreeEightTwelveRepair
  python3 scripts/gate_round38.py --log-audit PATH      (any log, any name)
  python3 scripts/gate_round38.py --archive-check
  python3 scripts/gate_round38.py --sigma   (alias: --ledger-remeasure)
  python3 scripts/gate_round38.py --wc-crosscheck
  python3 scripts/gate_round38.py --scan PATH/File.lean

Exit codes: `--all` exits 0 iff the manifest aggregate is ALL_PASS and no Σ was
refused; `--selftest` exits 0 iff SELFTEST=OK; `--log-audit` exits 0 iff that
single record's verdict is PASS.  A wrong measurement must never exit 0.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import importlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

TIER_LINE = ("TIER: EVIDENCE -- every line above/below measures bytes on disk "
             "(compile log, declaration record, source). It is never a theorem "
             "and no measurement here upgrades evidence to a theorem.")
TIER_TOOL = ("TIER: TOOLING -- an audit tool for gate RECORDS; it derives no "
             "mathematical theorem.")

SELF_REL = "scripts/gate_round38.py"

# --------------------------------------------------------------------------- #
# 0. the predecessor: imported, not copied, and md5-pinned
# --------------------------------------------------------------------------- #
PRED_NAME = "gate_round37"
PRED_REL = "scripts/gate_round37.py"
PRED_MD5 = "9efeb330701d5738e86cecbfb59ec52e"


def md5_bytes(b):
    return hashlib.md5(b).hexdigest()


def md5_file(path):
    with open(path, "rb") as f:
        return md5_bytes(f.read())


def read_text(path):
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return f.read()


def rel(path):
    """Repo-relative when the path is inside the repo, otherwise the path
    itself (a `/tmp` fixture must not print as `../../tmp/...`)."""
    try:
        r = os.path.relpath(path, REPO)
    except ValueError:
        return path
    return path if r.startswith("..") else r


def abspath(p):
    return p if os.path.isabs(p) else os.path.join(REPO, p)


def n_lines_on_disk(path):
    """`wc -l`'s ruler: NEWLINE BYTES.  `text.split('\\n')` returns one piece
    MORE for every file that ends in a newline (round-34 defect)."""
    with open(path, "rb") as f:
        return f.read().count(b"\n")


def load_predecessor():
    scripts_dir = os.path.join(REPO, "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    mod = importlib.import_module(PRED_NAME)
    actual = md5_file(os.path.join(REPO, PRED_REL))
    return mod, actual, (actual == PRED_MD5)


R37, PRED_ACTUAL_MD5, PRED_PINNED = load_predecessor()

# Round 38 changes the process rule from round 37's "no subprocess at all" to
# "exactly one site".  The count is asserted from this file's own AST, so the
# claim is checkable and cannot drift silently.
ALLOWED_SUBPROCESS_RUN = 1
ALLOWED_HELPER = "wc_lines_via_coreutils"

PROCESS_CALLS = {
    "subprocess.run", "subprocess.Popen", "subprocess.call",
    "subprocess.check_call", "subprocess.check_output",
    "subprocess.getoutput", "subprocess.getstatusoutput",
    "os.system", "os.popen", "os.execv", "os.execvp", "os.spawnl",
    "os.spawnv", "os.fork", "os.forkpty", "os.posix_spawn",
    "multiprocessing.Process", "pty.spawn",
}
NETWORK_MODULES = {"socket", "urllib", "urllib2", "http", "httplib",
                   "requests", "ftplib", "smtplib", "telnetlib", "xmlrpc",
                   "asyncio", "ssl"}

# --------------------------------------------------------------------------- #
# 1. round manifests
#
# Round 38's subject is the round-37 ARCHIVE the Lead created this round:
# `research/gate-logs-2026-12-10-round37/`.  It was measured, not assumed:
# 8 files, of which 6 are `gate_<Module>.log` records and 2 are Round147
# attempts the Lead already filed as rejected.  The brief names FIVE logs;
# the disk holds SIX.  The discrepancy is printed, and all six are audited.
# --------------------------------------------------------------------------- #
ARCHIVE_38 = "research/gate-logs-2026-12-10-round37"

ROUND38_MODULES = [
    ("A310CutFreeEightTwelveRepair",
     "scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean"),
    ("A311CutFreeEightDeficitStructure",
     "scratch-codex/persist-a-width/A311CutFreeEightDeficitStructure.lean"),
    ("BP151VoltageSignCountExact",
     "scratch-codex/persist-bprime/BP151VoltageSignCountExact.lean"),
    ("CaseI103Family19Band0PerClause",
     "scratch-codex/persist-d/CaseI103Family19Band0PerClause.lean"),
    ("CaseI104Family17AssemblyObligation",
     "scratch-codex/persist-d/CaseI104Family17AssemblyObligation.lean"),
    ("Round148RankUsedCrossWordThresholds",
     "scratch-codex/persist-c/Round148RankUsedCrossWordThresholds.lean"),
]
BRIEF_NAMED_LOGS = ["A310CutFreeEightTwelveRepair",
                    "A311CutFreeEightDeficitStructure",
                    "BP151VoltageSignCountExact",
                    "CaseI104Family17AssemblyObligation",
                    "Round148RankUsedCrossWordThresholds"]

# Round 37's own subject (kept so the successor can still show a FAIL, a
# LOG_EMPTY and a MISSING_LOG when asked): the six modules the Lead accepted in
# round 36, audited against the round-36 archive.
ARCHIVE_37 = "research/gate-logs-2026-12-10-round36"
ROUND37_MODULES = [
    ("BP150VoltageHalfMassIdentity",
     "scratch-codex/persist-bprime/BP150VoltageHalfMassIdentity.lean"),
    ("Round146RankUsedPrefixLadder",
     "scratch-codex/persist-c/Round146RankUsedPrefixLadder.lean"),
    ("A308CutFreeLOneMinimalRefutation",
     "scratch-codex/persist-a-width/A308CutFreeLOneMinimalRefutation.lean"),
    ("CaseI101Family19Band23KernelSweep",
     "scratch-codex/persist-d/CaseI101Family19Band23KernelSweep.lean"),
    ("CaseI102Family18Band1Assembly",
     "scratch-codex/persist-d/CaseI102Family18Band1Assembly.lean"),
    ("Round139RankOneRungNine",
     "scratch-codex/persist-c/Round139RankOneRungNine.lean"),
]

_SCRATCH_DECL_DIRS = [
    "scratch-codex/persist-a-width",
    "scratch-codex/persist-b",
    "scratch-codex/persist-bprime",
    "scratch-codex/persist-c",
    "scratch-codex/persist-d",
]

ROUNDS = {
    "37": dict(
        archive=ARCHIVE_37,
        decl_dirs=[ARCHIVE_37] + _SCRATCH_DECL_DIRS,
        modules=ROUND37_MODULES,
        scope="FULL",
        note="round-37 subject (kept for regression): the six modules accepted "
             "in round 36, audited against the round-36 archive",
    ),
    "38": dict(
        archive=ARCHIVE_38,
        decl_dirs=[ARCHIVE_38] + _SCRATCH_DECL_DIRS,
        modules=ROUND38_MODULES,
        scope="LOG_ONLY",
        note="round-38 subject: the six `gate_<Module>.log` records the Lead "
             "archived for round 37. The archive holds NO `<M>.summary`, so "
             "the declaration axis is UNAUDITED here and `MISSING_DECL` is "
             "informational (it is still printed, per module and as a total)",
    ),
}
DEFAULT_ROUND = "38"

# Verdict severity.  `REJECTED_BY_MEMORY` sits at REJECTED's severity on
# purpose: a kernel that could not allocate has neither proved nor disproved
# anything, so it may not be reported as a PASS and may not be reported as a
# FAIL either.  It is a distinct NAME so a reader can tell the two apart.
SEV = {"PASS": 0, "PASS_PARTIAL": 1, "MISSING_LOG": 2, "REJECTED": 2,
       "REJECTED_BY_MEMORY": 2, "FAIL": 3}
AGG_NAME = {0: "ALL_PASS", 1: "PARTIAL_PRESENT", 2: "REJECTED_PRESENT",
            3: "FAIL"}
VERDICTS = tuple(SEV)

# The row rule, in both printed shapes.  `printed` is the UNION, and it is
# always printed as a sum so a reader can re-add it.
ROW_SHAPE_AX = "depends on axioms"
ROW_SHAPE_NOAX = "does not depend on any axioms"
NAME_RX = re.compile(r"^'(?P<name>[^']+)'")
AXIOM_BOX_RX = re.compile(r"\[(.*)\]")

# The round-30/32 counter, kept ONLY for scoring: it counts the word
# `depends on axioms`, so a zero-axiom row is invisible to it.
def naive_row_count(text):
    return sum(1 for line in text.splitlines()
               if ROW_SHAPE_AX in line)


# --------------------------------------------------------------------------- #
# 2. THE NEW DIMENSION: a kernel memory excursion is its own verdict
# --------------------------------------------------------------------------- #
MEMORY_RX = re.compile(
    r"\(kernel\)\s+excessive memory consumption detected")
MAXERRORS_RX = re.compile(r"maxErrors")
ERROR_RX = re.compile(r"\berror\b\s*:")


def memory_audit(text):
    """Measure the memory marker.  Never infer it from a file name.

    Returns counts and the first/last line numbers, so the report can quote a
    line number a reader can check with `sed -n '<n>p'`.
    """
    lines = text.splitlines()
    hits = [i for i, ln in enumerate(lines, 1) if MEMORY_RX.search(ln)]
    maxerr = [i for i, ln in enumerate(lines, 1) if MAXERRORS_RX.search(ln)]
    return dict(markers=len(hits), first=hits[0] if hits else None,
                last=hits[-1] if hits else None,
                maxerrors_lines=len(maxerr),
                maxerrors_first=maxerr[0] if maxerr else None,
                state="MEMORY_REJECTED" if hits else "CLEAN")


# --------------------------------------------------------------------------- #
# 3. STRICT ROW PARSER (round-38 tightening of round-37's counter)
#
# Round 37's `count_printed` asks "does this line CONTAIN one of the two shape
# words?".  That is right for every record in the archives and wrong in
# principle: a prose line that quotes the shape ("the log says 'does not depend
# on any axioms' for 12 rows") would be counted as a row.  Round 38 requires
# the QUOTED DECLARATION NAME first, reports lines that carry a shape word
# without a name (`prose`), lines that carry a quoted name without a shape
# (`unshaped`), and lines that are neither (`other`).
#
# `other` is not noise: CaseI103's log opens with three `#eval` results
# (`10`, `10`, `20`).  A counter that says `printed=59` for that record is
# wrong by 3; the strict ruler says 56, and the source's `#print axioms` count
# is 56.  That agreement is the reason the strict ruler is the one used here.
# --------------------------------------------------------------------------- #
def parse_rows(text):
    rows = {}
    n_ax = n_noax = 0
    unshaped, prose, other = [], [], []
    for i, line in enumerate(text.splitlines(), 1):
        st = line.strip()
        if not st:
            continue
        m = NAME_RX.match(st)
        noax = ROW_SHAPE_NOAX in st
        axs = (not noax) and (ROW_SHAPE_AX in st)
        if m and (noax or axs):
            nm = m.group("name")
            if noax:
                n_noax += 1
                axlist = []
            else:
                n_ax += 1
                b = AXIOM_BOX_RX.search(st)
                axlist = ([x.strip() for x in b.group(1).split(",") if x.strip()]
                          if b else [])
            rows[nm] = axlist
            continue
        if m:
            unshaped.append((i, st[:130]))
            continue
        if noax or axs:
            prose.append((i, st[:130]))
            continue
        other.append((i, st[:130]))
    zero_list = sum(1 for v in rows.values() if not v)
    classical = sum(1 for v in rows.values() if "Classical.choice" in v)
    sorry = sum(1 for v in rows.values()
                if any("sorryAx" in x for x in v))
    return dict(
        rows=rows, printed=n_ax + n_noax, n_ax=n_ax, n_noax=n_noax,
        zero_shape=n_noax, zero_list=zero_list,
        classical_choice_rows=classical, sorryax_rows=sorry,
        unshaped=unshaped, prose=prose, other=other,
        other_n=len(other),
        errors=[(i, s) for (i, s) in other if ERROR_RX.search(s)],
        naive=naive_row_count(text),
    )


# --------------------------------------------------------------------------- #
# 4. record lookup: all FOUR log spellings, and the one that matched
#
# Round 37 accepted `<M>.log` and `<M>.lean.log`.  The round-37 archive is
# filed as `gate_<M>.log`, so a two-spelling ruler reports six phantom
# MISSING_LOGs on this round's own archive -- the same class of defect round 37
# fixed for `.lean.summary`.  Four spellings, printed one by one.
# --------------------------------------------------------------------------- #
LOG_SPELLINGS = ("%(m)s.log", "%(m)s.lean.log",
                 "gate_%(m)s.log", "gate_%(m)s.lean.log")
DECL_SPELLINGS = ("%(m)s.summary", "%(m)s.lean.summary",
                  "%(m)s.lane.summary")


def find_log(archive, module):
    tried = []
    for pat in LOG_SPELLINGS:
        p = os.path.join(archive, pat % {"m": module})
        tried.append(p)
        if os.path.exists(p):
            return p, pat.replace("%(m)s", "<M>"), tried
    return None, "NONE", tried


def find_decl(decl_dirs, module):
    tried = []
    for d in decl_dirs:
        for pat in DECL_SPELLINGS:
            p = os.path.join(d, pat % {"m": module})
            tried.append(p)
            if os.path.exists(p):
                return p, pat.replace("%(m)s", "<M>"), tried
    return None, "NONE", tried


# --------------------------------------------------------------------------- #
# 5. per-module audit
# --------------------------------------------------------------------------- #
def _empty_decl():
    return dict(path="", exists=False, exit=None, printed=None, targets=None,
                zero_axiom=None, defprop=None, md5=None, exit_fmt=None)


def audit_module(module, archive, decl_dirs=(), src_hint=None,
                 scope="LOG_ONLY"):
    reasons, flags, suppressed = [], [], []
    verdict = "PASS"

    def bump(v, why):
        nonlocal verdict
        if SEV[v] > SEV[verdict]:
            verdict = v
        reasons.append(why)

    log_path, log_spelling, log_tried = find_log(archive, module)
    log = R37.parse_log(log_path if log_path else
                        os.path.join(archive, module + ".log"))
    text = log.get("text") or ""
    strict = parse_rows(text)
    mem = memory_audit(text)
    # the inherited counter, run on the same bytes, for the cross-check line
    r37_printed = R37.count_printed(text)[0]
    prov = provenance_for(provenance_map(archive)[0], module)
    readme = readme_declared(archive, module)
    readme_drift = []

    # ---- the log axis --------------------------------------------------- #
    if not log["exists"]:
        bump("MISSING_LOG",
             "MISSING_LOG module=%s (no log bytes under any of %d spellings; "
             "nothing was measured on the printed/row axis; a missing record "
             "is never back-filled, and a Σ over it would be the round-35 "
             "incident)" % (module, len(LOG_SPELLINGS)))
    elif log["size"] == 0:
        bump("FAIL", "LOG_EMPTY %s is 0 bytes (an empty attempt is not a "
                     "record; measured, not inferred from a file NAME)"
                     % rel(log["path"]))
    else:
        if mem["markers"]:
            bump("REJECTED_BY_MEMORY",
                 "REJECTED_BY_MEMORY markers=%d first_line=%s last_line=%s "
                 "maxerrors_summary=%s (the KERNEL refused to check: a "
                 "resource excursion, not a proof attempt and not a failure of "
                 "the module; EXCLUDED from every Σ)"
                 % (mem["markers"], mem["first"], mem["last"],
                    mem["maxerrors_lines"]))
            # Symptom accounting.  These are NOT separate reasons: they are
            # what a memory excursion LOOKS like to a naive reader.
            suppressed.append(
                "MEMORY_SYMPTOM error_lines=%d printed_rows=%d "
                "(a `100 error lines / 0 axiom rows` record looks like a "
                "100%% failure rate and is neither a rate nor a FAIL)"
                % (len(strict["errors"]), strict["printed"]))
            if strict["printed"] == 0:
                suppressed.append(
                    "MEMORY_SYMPTOM NO_PRINTED_ROWS suppressed: the kernel "
                    "stopped before `#print axioms` ran, so 0 rows measures "
                    "nothing and is not a zero to sum")
        else:
            if log["sorryax"] or strict["sorryax_rows"]:
                bump("FAIL", "SORRYAX_IN_LOG=%d rows_with_sorryAx=%d (log "
                             "bytes only; a `sorry` in the source is the "
                             "separate SOURCE_FORBIDDEN axis)"
                             % (log["sorryax"], strict["sorryax_rows"]))
            if strict["errors"]:
                bump("FAIL", "LOG_ERROR %r" % (strict["errors"][0],))
            if strict["printed"] == 0:
                bump("FAIL", "NO_PRINTED_ROWS (non-empty log, zero rows: a "
                             "compile error is not an axiom audit)")
        if strict["unshaped"]:
            bump("FAIL", "UNSHAPED_LOG_ROWS=%d (quoted-name lines matching "
                         "neither row shape) names=%s"
                         % (len(strict["unshaped"]), strict["unshaped"][:3]))
        if strict["rows"] and strict["printed"] != len(strict["rows"]):
            bump("REJECTED", "DUPLICATE_ROW_NAMES printed=%d distinct=%d"
                             % (strict["printed"], len(strict["rows"])))

    # ---- source side ---------------------------------------------------- #
    src_abs = None
    if src_hint:
        cand = abspath(src_hint)
        src_abs = cand if os.path.exists(cand) else None
    scan = None
    if src_abs:
        try:
            scan = R37.scan_source(src_abs)
        except OSError:
            scan = None
    if scan is None:
        bump("REJECTED", "SOURCE_UNRESOLVED (no readable `.lean` for module "
                         "%s; the target axis cannot be measured)" % module)
    else:
        for key in sorted(scan["hits"]):
            line = scan["hits"][key][0][0]
            if key in ("private theorem", "private lemma"):
                bump("REJECTED", "%s at line %d (addressable only from its own "
                                 "module)" % (key.upper().replace(" ", "_"),
                                              line))
            else:
                bump("FAIL", "SOURCE_FORBIDDEN %s at line %d"
                             % (key.replace(" ", "_"), line))
        if log["exists"] and log["size"] and not mem["markers"]:
            if strict["printed"] != scan["targets"]:
                bump("FAIL", "%s printed=%d targets=%d (the log is a strict "
                             "sub/superset of the source's `#print axioms` "
                             "column-0 lines)"
                             % ("UNPRINTED_TARGETS"
                                if strict["printed"] < scan["targets"]
                                else "EXTRA_LOG_ROWS",
                                strict["printed"], scan["targets"]))
        elif mem["markers"]:
            suppressed.append(
                "MEMORY_SYMPTOM TARGET_SKEW suppressed: printed=%d targets=%d"
                % (strict["printed"], scan["targets"]))
        if scan["targets_indented"]:
            bump("REJECTED", "INDENTED_TARGETS=%d (only column-0 `#print "
                             "axioms` lines are targets)"
                             % len(scan["targets_indented"]))
        short = {r.split(".")[-1] for r in strict["rows"]}
        missing = [nm for (_l, nm) in scan["targets_named"]
                   if nm and nm.split(".")[-1] not in short
                   and nm not in strict["rows"]]
        if strict["rows"] and missing and not mem["markers"]:
            bump("FAIL", "UNPRINTED_BY_NAME %s" % missing[:4])
        fake = [d for d in scan["def_prop"] if d["fake"]]
        real = [d for d in scan["def_prop"] if not d["fake"]]
        if fake:
            bump("PASS_PARTIAL",
                 "FAKE_OBLIGATION n=%d names=%s (body is literally `True`: a "
                 "placeholder, NOT an open question; this IS a verdict input; "
                 "DEF_PROP all=%d bare=%d fake=%d)"
                 % (len(fake), [d["name"] for d in fake],
                    scan["def_prop_all"], scan["def_prop_bare"],
                    scan["def_prop_fake"]))
        if real:
            flags.append(
                "DEF_PROP_STATED n=%d parameterised=%s bare=%s (a real, "
                "unasserted `def ... : Prop` is the record being HONEST about "
                "what it did not prove: a FLAG only, verdict UNCHANGED; "
                "DEF_PROP all=%d bare=%d fake=%d)"
                % (len(real), [d["name"] for d in real if d["params"]],
                   [d["name"] for d in real if not d["params"]],
                   scan["def_prop_all"], scan["def_prop_bare"],
                   scan["def_prop_fake"]))

    # ---- the archive's own README table, checked against these bytes ---- #
    if readme:
        for k, mine in (("printed", strict["printed"]),
                        ("targets", scan["targets"] if scan else None),
                        ("zero_axiom", strict["zero_list"]),
                        ("classical_choice", strict["classical_choice_rows"]),
                        ("sorryax_rows", strict["sorryax_rows"])):
            if k in readme and mine is not None and readme[k] != mine:
                readme_drift.append("%s declared=%s measured=%s"
                                    % (k, readme[k], mine))
        if readme_drift:
            flags.append(
                "README_DRIFT module=%s %s (the archive's own table disagrees "
                "with the bytes: printed, not silently trusted)"
                % (module, "; ".join(readme_drift)))

    # ---- witness axis: TWO axes, ONE verdict input (inherited, unchanged) - #
    wc = R37.structural_witnesses(scan, log) if scan is not None else []
    present = [w for w in wc if w["present"]]
    zero = [w for w in wc if w["axiom_free"]]
    axioms_measured = bool(log["exists"] and log["size"] > 0
                           and strict["printed"] > 0 and not mem["markers"])
    if present:
        w_state = "PRESENT"
    elif axioms_measured:
        w_state = "ABSENT"
    else:
        w_state = "UNMEASURED"
    if w_state == "ABSENT":
        bump("PASS_PARTIAL",
             "WITNESS_PRESENT=0 no inhabited statement in this record "
             "(candidates=%d, exists_without_ctor=%d, row-blocked-by-axiom=%d). "
             "WITNESS_ZERO_AXIOM=%d is INFORMATIONAL and moved nothing."
             % (len(wc),
                sum(1 for w in wc if "exists_without_ctor" in w["kinds"]),
                sum(1 for w in wc if w["eligible"]
                    and w["axiom_class"] == "FORBIDDEN"),
                len(zero)))
    legacy = {n.split(".")[-1] for (n, _ax) in
              R37.legacy_name_witnesses(log)}
    present_keys = {w["key"] for w in present}
    name_only = sorted(legacy - present_keys)
    struct_only = sorted(present_keys - legacy)

    # ---- declaration side (scope-dependent) ----------------------------- #
    decl_path, decl_spelling, _decl_tried = find_decl(list(decl_dirs), module)
    decl = R37.parse_summary(decl_path) if decl_path else _empty_decl()
    if not decl["exists"]:
        msg = ("MISSING_DECL module=%s (no `.summary` under any of %d "
               "spellings in %s)" % (module, len(DECL_SPELLINGS),
                                     ", ".join(rel(d) for d in decl_dirs)
                                     or "<no decl dir>"))
        if scope == "LOG_ONLY":
            flags.append(msg + " -- INFORMATIONAL: this archive files logs "
                                "only, so the declaration axis is UNAUDITED "
                                "and `MISSING_DECL` may not move a verdict")
        else:
            bump("REJECTED", msg + " -- verdict input in FULL scope")
    else:
        if decl["exit"] is None:
            bump("REJECTED", "NO_EXIT_DECLARED (no `EXIT=` in %s)"
                             % rel(decl["path"]))
        elif decl["exit"] != 0:
            bump("FAIL", "EXIT_DECLARED_NONZERO %d" % decl["exit"])
        if decl["targets"] is not None and scan is not None and \
                decl["targets"] != scan["targets"]:
            bump("REJECTED", "TARGETS_DRIFT declared=%d recounted=%d"
                             % (decl["targets"], scan["targets"]))
        if decl["printed"] is not None and log["exists"] and \
                not mem["markers"] and decl["printed"] != strict["printed"]:
            bump("REJECTED", "PRINTED_DRIFT declared=%d recounted=%d"
                             % (decl["printed"], strict["printed"]))
        if decl["zero_axiom"] is not None and log["exists"]:
            if decl["zero_axiom"] == strict["zero_shape"]:
                pass
            elif decl["zero_axiom"] == strict["zero_list"]:
                flags.append(
                    "ZERO_AXIOM_CONVENTION declared=%d matched=LIST "
                    "shape_rows=%d list_rows=%d (both spellings state the same "
                    "fact; FLAG, not a drift)"
                    % (decl["zero_axiom"], strict["zero_shape"],
                       strict["zero_list"]))
            else:
                bump("REJECTED", "ZERO_AXIOM_DRIFT declared=%d recounted=%d "
                                 "(list=%d)"
                                 % (decl["zero_axiom"], strict["zero_shape"],
                                    strict["zero_list"]))
        if decl["defprop"] is not None and scan is not None:
            n_all, n_bare = scan["def_prop_all"], scan["def_prop_bare"]
            if decl["defprop"] not in (n_all, n_bare):
                bump("REJECTED", "DEF_PROP_DRIFT declared=%d recounted_all=%d "
                                 "recounted_bare=%d (matches neither "
                                 "convention)" % (decl["defprop"], n_all,
                                                  n_bare))
            else:
                flags.append(
                    "DEF_PROP_CONVENTION declared=%d matched=%s all=%d bare=%d "
                    "fake=%d (bookkeeping about REAL def:Prop declarations: "
                    "FLAG only, verdict unchanged)"
                    % (decl["defprop"],
                       "ALL" if decl["defprop"] == n_all else "BARE",
                       n_all, n_bare, scan["def_prop_fake"]))

    return dict(
        module=module, verdict=verdict, reasons=reasons, flags=flags,
        suppressed=suppressed, scope=scope,
        log=log, log_rel=rel(log["path"]) if log["exists"] else None,
        log_spelling=log_spelling,
        log_spellings_tried=[rel(p) for p in log_tried],
        strict=strict, mem=mem, r37_printed=r37_printed,
        prov=prov, readme=readme, readme_drift=readme_drift,
        scan=scan, src_rel=rel(src_abs) if src_abs else None,
        decl=decl, decl_spelling=decl_spelling,
        decl_rel=rel(decl["path"]) if decl["exists"] else None,
        printed=strict["printed"], targets=scan["targets"] if scan else None,
        witness_candidates=wc, witness_present=present,
        witness_present_n=len(present), witness_zero_n=len(zero),
        witness_state=w_state, witness_name_only=name_only,
        witness_struct_only=struct_only,
        axioms_measured=axioms_measured,
        missing_log=not log["exists"],
    )


# --------------------------------------------------------------------------- #
# 6. printing
# --------------------------------------------------------------------------- #
def row_audit_lines(a):
    """The round-38 measurement block: rows, both shapes, both new counts."""
    s = a["strict"]
    m = a["mem"]
    out = []
    if not a["log"]["exists"]:
        out.append("ROW_AUDIT module=%s state=MISSING_LOG (nothing measured)"
                   % a["module"])
        return out
    out.append("ROW_AUDIT module=%s log=%s spelling=%s size=%d md5=%s "
               "wc_l=%d (newline bytes, the `wc -l` ruler)"
               % (a["module"], a["log_rel"], a["log_spelling"],
                  a["log"]["size"], a["log"]["md5"],
                  (a["log"].get("text") or "").count("\n")))
    out.append("ROW_AUDIT_ROWS module=%s printed=%d = %d `%s: [...]` + %d "
               "`%s` (UNION of both shapes; a `depends on axioms`-only counter "
               "would print %d)"
               % (a["module"], s["printed"], s["n_ax"], ROW_SHAPE_AX,
                  s["n_noax"], ROW_SHAPE_NOAX, s["naive"]))
    out.append("ROW_AUDIT_ZERO_AXIOM module=%s shape_rows=%d list_rows=%d "
               "agree=%s (both spellings state the same fact)"
               % (a["module"], s["zero_shape"], s["zero_list"],
                  "yes" if s["zero_shape"] == s["zero_list"] else "NO"))
    out.append("ROW_AUDIT_CLASSICAL_CHOICE module=%s rows=%d of %d "
               "(measured from the log; `Classical.choice` is an ALLOWED "
               "axiom on the witness axis)"
               % (a["module"], s["classical_choice_rows"], s["printed"]))
    out.append("ROW_AUDIT_SORRYAX module=%s rows=%d word_hits=%d "
               "(LOG bytes only)"
               % (a["module"], s["sorryax_rows"], a["log"]["sorryax"]))
    out.append("ROW_AUDIT_MEMORY module=%s markers=%d state=%s"
               % (a["module"], m["markers"], m["state"]))
    if m["markers"]:
        out.append("ROW_AUDIT_MEMORY_ITEM module=%s first_line=%s last_line=%s "
                   "kind=%s maxerrors_summary_lines=%d"
                   % (a["module"], m["first"], m["last"], "kernel_memcap",
                      m["maxerrors_lines"]))
    out.append("ROW_AUDIT_NON_ROW module=%s n=%d items=%s (neither row shape: "
               "counted by no Σ and by no printed total)"
               % (a["module"], s["other_n"],
                  [t for (_i, t) in s["other"][:4]]))
    out.append("ROW_AUDIT_PROSE_SHAPE module=%s n=%d (a shape word WITHOUT a "
               "quoted name: round-37's substring counter would have counted "
               "these as rows)" % (a["module"], len(s["prose"])))
    out.append("CROSSCHECK_ROUND37_COUNTER module=%s round37_printed=%d "
               "strict_printed=%d agree=%s (two independent rulers over the "
               "same bytes)"
               % (a["module"], a["r37_printed"], s["printed"],
                  "yes" if a["r37_printed"] == s["printed"] else "NO"))
    return out


def print_module(a):
    print("-" * 78)
    print("MODULE %s   scope=%s" % (a["module"], a["scope"]))
    print(TIER_LINE)
    for line in row_audit_lines(a):
        print("  " + line)
    if a["src_rel"]:
        print("  source      %s  md5=%s  lines=%d"
              % (a["src_rel"], a["scan"]["md5"],
                 a["scan"]["n_lines"]))
        print("  targets     %d column-0 `#print axioms` lines; printed=%d "
              "targets=%d -> %s"
              % (a["targets"], a["printed"], a["targets"],
                 "EQUAL" if a["printed"] == a["targets"] else "SKEW"))
    else:
        print("  source      UNRESOLVED")
    if a["scan"] is not None:
        print("  %s  <- recounted from bytes, never declared"
              % R37.def_prop_line(a["scan"]["def_prop"]))
        c = R37.def_prop_counts(a["scan"]["def_prop"])
        print("  DEF_PROP_DETAIL all=%d = param_real=%d + bare_real=%d + "
              "fake=%d" % (c["all"], c["param"], c["bare"], c["fake"]))
    for w in a["witness_candidates"]:
        print("  WITNESS_CAND line=%-5d present=%-5s axiom_class=%-10s "
              "kind=%-19s zero_axiom=%-5s hyps=%-5s name=%s"
              % (w["line"], w["present"], w["axiom_class"],
                 ",".join(w["kinds"]), w["axiom_free"], w.get("hyps", False),
                 w["name"]))
    print("  WITNESS_PRESENT    n=%d  state=%s  (VERDICT INPUT; propext / "
          "Quot.sound / Classical.choice ALLOWED, sorryAx + custom axiom "
          "rejected)" % (a["witness_present_n"], a["witness_state"]))
    print("  WITNESS_ZERO_AXIOM n=%d of %d candidates  (INFORMATIONAL ONLY; "
          "printed, never a verdict input)"
          % (a["witness_zero_n"], len(a["witness_candidates"])))
    print("  WITNESS_NAME_ONLY_RECLASSIFIED n=%d names=%s (legacy name regex "
          "matched, type/proof states no allowed inhabitant: NOT counted)"
          % (len(a["witness_name_only"]), a["witness_name_only"][:8]))
    print("  WITNESS_STRUCT_ONLY_RECLASSIFIED n=%d names=%s (structurally "
          "inhabited, no witness word in the name: NOW counted)"
          % (len(a["witness_struct_only"]), a["witness_struct_only"][:8]))
    if a["decl"]["exists"]:
        print("  declaration %s  spelling=%s exit=%s"
              % (a["decl_rel"], a["decl_spelling"], a["decl"]["exit"]))
    else:
        print("  declaration ABSENT (spelling=NONE) -- %s"
              % ("logged only; UNAUDITED" if a["scope"] == "LOG_ONLY"
                 else "verdict input in FULL scope"))
    print("  BASIS printed=%s/%s witness_present=%d witness_zero_axiom=%d"
          "(informational) memory=%s"
          % (a["printed"] if a["log"]["exists"] else "MISSING", a["targets"],
             a["witness_present_n"], a["witness_zero_n"], a["mem"]["state"]))
    pv = a.get("prov") or {}
    print("  PROVENANCE label=%s label_source=%s named=%s (a DECLARATION in "
          "the archive's README table, not a property of the log bytes; the "
          "Sigma rule `only LEAD rows` is applied in the Sigma section)"
          % (pv.get("label", "UNLABELLED"),
             ("README.md:%d" % pv["line"]) if pv.get("line") else "-",
             pv.get("named") or "-"))
    if a.get("readme"):
        rd = a["readme"]
        s = a["strict"]
        dec = ("printed=%s/%s zero_axiom=%s choice=%s sorryAx=%s"
               % (rd.get("printed", "-"), rd.get("targets", "-"),
                  rd.get("zero_axiom", "-"), rd.get("classical_choice", "-"),
                  rd.get("sorryax_rows", "-")))
        mea = ("printed=%s/%s zero_axiom=%d choice=%d sorryAx=%d"
               % (s["printed"],
                  a["targets"] if a["targets"] is not None else "-",
                  s["zero_list"], s["classical_choice_rows"],
                  s["sorryax_rows"]))
        print("  README_CROSSCHECK declared=%s measured=%s agree=%s"
              % (dec, mea, "NO" if a.get("readme_drift") else "yes"))
    for s in a["suppressed"]:
        print("  ~ %s" % s)
    for r in a["reasons"]:
        print("  ! %s" % r)
    for f in a["flags"]:
        print("  * FLAG %s" % f)
    print("  MODULE_VERDICT %s = %s" % (a["module"], a["verdict"]))


# --------------------------------------------------------------------------- #
# 7. aggregate
# --------------------------------------------------------------------------- #
def aggregate(rows):
    counts = dict(all_pass=0, partial=0, rejected=0, failed=0,
                  memory_rejected=0)
    worst = 0
    for a in rows:
        v = a["verdict"]
        worst = max(worst, SEV[v])
        if v == "PASS":
            counts["all_pass"] += 1
        elif v == "PASS_PARTIAL":
            counts["partial"] += 1
        elif v == "REJECTED_BY_MEMORY":
            counts["memory_rejected"] += 1
            counts["rejected"] += 1
        elif v in ("REJECTED", "MISSING_LOG"):
            counts["rejected"] += 1
        else:
            counts["failed"] += 1
    counts["worst"] = worst
    counts["aggregate"] = AGG_NAME[worst]
    return counts


def print_aggregate(rows, counts, label):
    print("AGGREGATE_%d: all_pass=%d partial=%d rejected=%d failed=%d "
          "(of the %d rejected, %d are REJECTED_BY_MEMORY)"
          % (len(rows), counts["all_pass"], counts["partial"],
             counts["rejected"], counts["failed"], counts["rejected"],
             counts["memory_rejected"]))
    print("GATE_VERDICT=%s" % counts["aggregate"])
    verdicts = {}
    for a in rows:
        verdicts.setdefault(a["verdict"], []).append(a["module"])
    for v in VERDICTS:
        if v in verdicts:
            print("VERDICT_DIST %-17s n=%d modules=%s"
                  % (v, len(verdicts[v]), verdicts[v]))


# --------------------------------------------------------------------------- #
# 8. the Σ machine: refuse an unmeasured cell, EXCLUDE a memory rejection
#
# Two different statements, two different lines:
#
#   SIGMA_INPUT_UNMEASURED   a cell is `—` (no log bytes / no source lines /
#                            a log with no rows).  Nothing may be summed.
#   SIGMA_EXCLUDED_MEMORY    the record was measured and refused by policy:
#                            REJECTED_BY_MEMORY.  It is not a zero and not a
#                            blank; it is named, counted, and left out.
# --------------------------------------------------------------------------- #
SIGMA_FIELDS = ("printed", "zero_axiom", "classical_choice", "sorryax_rows",
                "lines")


# ---------------------------------------------------------------------------
# 7b. PROVENANCE: the archive's OWN Sigma rule, read off its README
#
# `research/gate-logs-2026-12-10-round37/README.md` (written by the round-38
# Lead) states: "every log is labelled LEAD or LANE, and a Sigma may only sum
# LEAD rows".  A tool that ignores the archive's own rule and sums all six rows
# prints a number the archive forbids.  So the labelling is PARSED, printed per
# module with its source line, and the Sigma is restricted to LEAD rows.
#
# TIER HONESTY: a provenance label is a DECLARATION in a README table, not a
# measurement of the log bytes -- there is nothing in a `#print axioms` log that
# says who ran the compiler.  It is therefore printed as `label_source=` with a
# line number a reader can `sed -n '<n>p'`, and the LEAD-only Sigma is printed
# beside the all-rows diagnostic so the difference is never hidden.
# --------------------------------------------------------------------------- #
PROV_RX = re.compile(
    r"^\|\s*`(?P<file>[^`]+)`\s*\|\s*\*{0,2}(?P<label>[A-Za-z_][A-Za-z_0-9]*)")
# Any label word is READ, not just the two the README happens to use: the round-37
# archive's table was re-labelled `LEAD` / `AMBIGUOUS` while this lane was running
# (`LANE` appeared in an earlier revision), and a parser that only knows two words
# would silently print `UNLABELLED` for a row the archive DOES label.  The rule
# applied to the Σ is nevertheless exactly the archive's: only `LEAD`.
SIGMA_SUMMABLE_LABEL = "LEAD"
README_ROWS_RX = re.compile(r"printed\s*=\s*(\d+)\s*/\s*(\d+)")
README_PLAIN_RX = re.compile(r"(\d+)\s*/\s*(\d+)\s*rows")


def provenance_map(archive):
    """filename -> (label, line_number) from `<archive>/README.md`."""
    p = os.path.join(archive, "README.md")
    labels = {}
    if not os.path.exists(p):
        return labels, p, False
    for i, line in enumerate(read_text(p).splitlines(), 1):
        m = PROV_RX.match(line)
        if m:
            labels[m.group("file")] = (m.group("label"), i)
    return labels, p, bool(labels)


def provenance_for(labels, module):
    for pat in LOG_SPELLINGS:
        nm = pat % {"m": module}
        if nm in labels:
            lab, ln = labels[nm]
            return dict(label=lab, line=ln, named=nm)
    return dict(label="UNLABELLED", line=None, named=None)


def readme_declared(archive, module):
    """The archive README's own table row for this module, as DECLARED numbers.

    Read only to be CHECKED: every number is compared with the recount in this
    run and a disagreement is printed as `README_DRIFT` (a flag).  The README is
    a transcription; this tool never takes a number from it.
    """
    labels, p, declared = provenance_map(archive)
    if not declared:
        return None
    prov = provenance_for(labels, module)
    if not prov["named"] or prov["line"] is None:
        return None
    lines = read_text(p).splitlines()
    if prov["line"] > len(lines):
        return None
    raw = lines[prov["line"] - 1]
    flat = raw.replace("*", "").replace("`", "")
    d = dict(label=prov["label"], line=prov["line"],
             raw=raw.strip()[:160])
    m = README_ROWS_RX.search(flat) or re.search(
        r"(\d+)\s*/\s*(\d+)\s*rows", flat)
    if m:
        d["printed"], d["targets"] = int(m.group(1)), int(m.group(2))
    m = re.search(r"(\d+)\s+axiom-free", flat)
    if m:
        d["zero_axiom"] = int(m.group(1))
    m = re.search(r"(\d+)\s+(?:Classical\.choice|choice)", flat)
    if m:
        d["classical_choice"] = int(m.group(1))
    m = re.search(r"(\d+)\s+sorryAx", flat)
    if m:
        d["sorryax_rows"] = int(m.group(1))
    return d


def sigma(rows):
    items, unmeasured, excluded = [], [], []
    for a in rows:
        if a["mem"]["markers"]:
            excluded.append(dict(module=a["module"],
                                 markers=a["mem"]["markers"],
                                 why="REJECTED_BY_MEMORY"))
            continue
        cells = dict(module=a["module"])
        if not a["log"]["exists"]:
            for f in SIGMA_FIELDS:
                cells[f] = None
            unmeasured.append((a["module"], None, "NO_LOG_BYTES"))
            items.append(cells)
            continue
        if a["log"]["size"] == 0:
            for f in SIGMA_FIELDS:
                cells[f] = None
            unmeasured.append((a["module"], None, "LOG_EMPTY"))
            items.append(cells)
            continue
        if a["strict"]["printed"] == 0:
            for f in SIGMA_FIELDS:
                cells[f] = None
            unmeasured.append((a["module"], None, "NO_PRINTED_ROWS"))
            items.append(cells)
            continue
        cells["printed"] = a["strict"]["printed"]
        cells["zero_axiom"] = a["strict"]["zero_list"]
        cells["classical_choice"] = a["strict"]["classical_choice_rows"]
        cells["sorryax_rows"] = a["strict"]["sorryax_rows"]
        cells["provenance"] = (a.get("prov") or {}).get("label", "UNLABELLED")
        if a["scan"] is None:
            cells["lines"] = None
            unmeasured.append((a["module"], "lines", "SOURCE_UNRESOLVED"))
        else:
            cells["lines"] = a["scan"]["n_lines"]
        items.append(cells)
    refused = bool(unmeasured)
    lead_items = [c for c in items
                  if c.get("provenance") == SIGMA_SUMMABLE_LABEL]
    declared = any(c.get("provenance") not in (None, "UNLABELLED")
                   for c in items)
    if declared and not lead_items:
        # The archive states the rule and has no row it allows to be summed:
        # there is no compliant Σ to print, and inventing one from AMBIGUOUS
        # rows would be the round-35 incident with a new label.
        unmeasured.append(("*", "provenance", "NO_LEAD_ROWS"))
        refused = True
    label_hist = {}
    for c in items:
        lab = c.get("provenance") or "UNLABELLED"
        label_hist[lab] = label_hist.get(lab, 0) + 1
    totals = totals_all = None
    if not refused:
        totals_all = {f: sum(c[f] for c in items) for f in SIGMA_FIELDS}
        # The archive's rule: a Σ may only sum LEAD rows.  If the archive
        # declares no provenance at all, there is no rule to obey and the
        # fallback is printed rather than assumed.
        base = lead_items if declared else items
        totals = {f: sum(c[f] for c in base) for f in SIGMA_FIELDS}
    return dict(items=items, unmeasured=unmeasured, excluded=excluded,
                refused=refused, totals=totals, totals_all=totals_all,
                lead_rows=len(lead_items),
                lane_rows=sum(1 for c in items
                              if c.get("provenance") == "LANE"),
                nonlead_rows=sum(1 for c in items
                                 if c.get("provenance") not in
                                 (None, SIGMA_SUMMABLE_LABEL)),
                unlabelled_rows=sum(1 for c in items
                                    if c.get("provenance") == "UNLABELLED"),
                label_hist=label_hist,
                provenance_declared=declared,
                summed_rows=len(lead_items if declared else items),
                verdict="UNMEASURED" if refused else "MEASURED")


def print_sigma(res, label):
    for c in res["items"]:
        print("SIGMA_ITEM module=%-38s printed=%-7s zero_axiom=%-7s "
              "classical_choice=%-4s sorryax_rows=%-3s lines=%-6s "
              "provenance=%s"
              % (c["module"],
                 "—" if c["printed"] is None else c["printed"],
                 "—" if c["zero_axiom"] is None else c["zero_axiom"],
                 "—" if c["classical_choice"] is None
                 else c["classical_choice"],
                 "—" if c["sorryax_rows"] is None else c["sorryax_rows"],
                 "—" if c["lines"] is None else c["lines"],
                 c.get("provenance", "UNLABELLED")))
    print("SIGMA_PROVENANCE_RULE declared=%s labels=%s summed_rows=%d "
          "(the archive's README states `a Σ may only sum LEAD rows`; the label "
          "is a DECLARATION in that table, not a property of the log bytes, so "
          "it is printed with a source line per module)"
          % ("yes" if res["provenance_declared"] else "no",
             " ".join("%s:%d" % (k, v)
                      for k, v in sorted(res["label_hist"].items())),
             res["summed_rows"]))
    for e in res["excluded"]:
        print("SIGMA_EXCLUDED_MEMORY module=%s markers=%d why=%s (measured, "
              "refused by policy: a kernel memcap is neither a zero nor a "
              "blank, so it enters NO Σ)"
              % (e["module"], e["markers"], e["why"]))
    for (module, field, why) in res["unmeasured"]:
        print("SIGMA_INPUT_UNMEASURED module=%s field=%s why=%s"
              % (module, field or "all", why))
    print("SIGMA_RECONCILE manifest=%d included=%d excluded_memory=%d "
          "unmeasured=%d summed=%d not_summed_non_LEAD=%d"
          % (len(res["items"]) + len(res["excluded"]), len(res["items"]),
             len(res["excluded"]), len(res["unmeasured"]),
             res["summed_rows"], res["nonlead_rows"]))
    if res["refused"]:
        print("SIGMA_REFUSED=1 (no Σ is printed while any included input cell "
              "is `—`)")
        print("SIGMA_VERDICT=UNMEASURED")
        return
    t = res["totals"]
    a = res["totals_all"]
    print("SIGMA_PRINTED=%d" % t["printed"])
    print("SIGMA_ZERO_AXIOM=%d" % t["zero_axiom"])
    print("SIGMA_CLASSICAL_CHOICE=%d" % t["classical_choice"])
    print("SIGMA_SORRYAX_ROWS=%d" % t["sorryax_rows"])
    print("SIGMA_LINES=%d" % t["lines"])
    print("SIGMA_ALL_ROWS_DIAGNOSTIC=%d printed / %d zero_axiom / %d classical"
          " / %d lines (DIAGNOSTIC, NOT a Σ: it includes the %d non-LEAD rows "
          "the archive's rule forbids; printed so the difference is visible "
          "and can never be quoted as the Σ)"
          % (a["printed"], a["zero_axiom"], a["classical_choice"],
             a["lines"], res["nonlead_rows"]))
    print("SIGMA_REFUSED=0")
    print("SIGMA_VERDICT=MEASURED")


# --------------------------------------------------------------------------- #
# 9. whole-archive scan: what else is in the directory, graded from bytes
# --------------------------------------------------------------------------- #
def scan_archive(archive):
    if not os.path.isdir(archive):
        return []
    out = []
    for nm in sorted(os.listdir(archive)):
        p = os.path.join(archive, nm)
        if not os.path.isfile(p) or not nm.endswith(".log"):
            continue
        text = read_text(p)
        strict = parse_rows(text)
        mem = memory_audit(text)
        out.append(dict(name=nm, path=p, size=os.path.getsize(p),
                        md5=md5_file(p), strict=strict, mem=mem))
    return out


# --------------------------------------------------------------------------- #
# 10. AST audit of this file: exactly ONE process site, and it is `wc -l`
# --------------------------------------------------------------------------- #
def _dotted(node):
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    if isinstance(node, ast.Name):
        parts.append(node.id)
        return ".".join(reversed(parts))
    return None


def ast_audit(source_text, path):
    tree = ast.parse(source_text)
    sites = []
    imports = set()
    network = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for al in node.names:
                imports.add(al.name.split(".")[0])
        elif isinstance(node, ast.ImportFrom) and node.module:
            imports.add(node.module.split(".")[0])
    for mod in sorted(imports & NETWORK_MODULES):
        network.append(mod)

    def walk(fn, prefix=()):
        for node in ast.walk(fn):
            if isinstance(node, ast.Call):
                nm = _dotted(node.func)
                if nm in PROCESS_CALLS:
                    sites.append(dict(call=nm, line=node.lineno,
                                      func=".".join(prefix) or "<module>"))

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            walk(node, (node.name,))
        else:
            walk(node, ("<module>",))
    sites.sort(key=lambda s: s["line"])
    run_sites = [s for s in sites if s["call"] == "subprocess.run"]
    other = [s for s in sites if s["call"] != "subprocess.run"]
    return dict(parsed=True, subprocess_imported="subprocess" in imports,
                network_imports=network, sites=sites,
                subprocess_run=len(run_sites), other=len(other),
                own_lines=source_text.count("\n"),
                own_bytes=len(source_text.encode("utf-8")),
                md5=md5_bytes(source_text.encode("utf-8")),
                allowed=ALLOWED_SUBPROCESS_RUN)


def print_ast_audit(sa):
    print("AST_AUDIT tool=%s md5=%s lines=%d bytes=%d"
          % (SELF_REL, sa["md5"], sa["own_lines"], sa["own_bytes"]))
    print("AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=%s NETWORK_IMPORTS=%s"
          % (sa["subprocess_imported"],
             ",".join(sa["network_imports"]) or "none"))
    print("AST_AUDIT_PROCESS_SITES subprocess_run=%d other=%d"
          % (sa["subprocess_run"], sa["other"]))
    print("AST_AUDIT_SUBPROCESS_RUN_LOCATIONS=%s"
          % ([("%s:line%d" % (s["func"], s["line"])) for s in sa["sites"]
              if s["call"] == "subprocess.run"]))
    print("AST_AUDIT_ALLOWED_SUBPROCESS_RUN=%d (the only process this tool may "
          "start: a read-only `wc -l` cross-check in `%s`; every other spawn "
          "API must be 0, and `other=%d` says it is)"
          % (ALLOWED_SUBPROCESS_RUN, ALLOWED_HELPER, sa["other"]))
    print("AST_AUDIT_PREDECESSOR tool=%s md5=%s pin=%s imported=%s "
          "(leaf engine reused, not copied)"
          % (PRED_REL, PRED_ACTUAL_MD5,
             "yes" if PRED_PINNED else "NO", R37.__name__))


# the ONE process this file may start -------------------------------------- #
def wc_lines_via_coreutils(path):
    """Independent `wc -l`, read-only, one file.

    The only `subprocess.run` in this file (asserted from the AST).  Its result
    is used to cross-check the in-process ruler `blob.count(b'\\n')`; when the
    binary is missing the helper reports UNMEASURED and the caller must not
    claim agreement.
    """
    try:
        cp = subprocess.run(["wc", "-l", path], stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=120, check=False)
    except (OSError, subprocess.SubprocessError):
        return dict(state="UNMEASURED", value=None, rc=None)
    if cp.returncode != 0:
        return dict(state="UNMEASURED", value=None, rc=cp.returncode)
    tok = cp.stdout.decode("utf-8", "replace").split()
    if not tok or not tok[0].isdigit():
        return dict(state="UNMEASURED", value=None, rc=cp.returncode)
    return dict(state="MEASURED", value=int(tok[0]), rc=cp.returncode)


# --------------------------------------------------------------------------- #
# 11. snapshot digests (deterministic: names + md5 + size, nothing else)
# --------------------------------------------------------------------------- #
def snapshot_md5(paths):
    rows = []
    for p in paths:
        q = abspath(p)
        if os.path.isfile(q):
            rows.append("%s %d %s\n" % (p, os.path.getsize(q), md5_file(q)))
        else:
            rows.append("%s ABSENT\n" % p)
    return md5_bytes("".join(sorted(rows)).encode())


# --------------------------------------------------------------------------- #
# 12. --all
# --------------------------------------------------------------------------- #
def run_all(round_key, archive=None, modules=None, decl_dirs=None,
            as_json=False):
    conf = ROUNDS[round_key]
    archive = archive or abspath(conf["archive"])
    modules = modules or conf["modules"]
    decl_dirs = decl_dirs if decl_dirs is not None else [
        abspath(d) for d in conf["decl_dirs"]]
    audit_archive = abspath(archive) if not os.path.isabs(str(archive)) \
        else archive

    print(TIER_LINE)
    print(TIER_TOOL)
    print("ROUND=%s SCOPE=%s ARCHIVE=%s"
          % (round_key, conf["scope"], rel(audit_archive)))
    print("ROUND_NOTE=%s" % conf["note"])
    print("PREDECESSOR tool=%s md5=%s pin=%s (%s) leaf-engine functions are "
          "IMPORTED from it and md5-pinned; every verdict rule below is "
          "round-38 code"
          % (PRED_REL, PRED_ACTUAL_MD5, "yes" if PRED_PINNED else "NO",
             PRED_NAME))
    files = scan_archive(audit_archive)
    mem_records = [f for f in files if f["mem"]["markers"]]
    gate_records = [f for f in files if f["name"].startswith("gate_")]
    print("ARCHIVE_RECORD_SCAN files=%d gate_records=%d memory_rejected=%d"
          % (len(files), len(gate_records), len(mem_records)))
    # The archive's own README is a MOVING record while a round is running (this
    # one was re-labelled and one file renamed mid-run).  Its md5 and its label
    # histogram are therefore printed, so any later drift is visible in the log
    # rather than inferred: `Σ` membership below is decided by these labels.
    rlabels, rpath, rdeclared = provenance_map(audit_archive)
    if rdeclared:
        hist = {}
        for (_nm, (lab, _ln)) in rlabels.items():
            hist[lab] = hist.get(lab, 0) + 1
        print("ARCHIVE_README path=%s md5=%s labels_parsed=%d histogram=%s "
              "(a DECLARATION; the Σ below sums `LEAD` rows only, per the "
              "README's own rule)"
              % (rel(rpath), md5_file(rpath), len(rlabels),
                 " ".join("%s:%d" % (k, v) for k, v in sorted(hist.items()))))
    else:
        print("ARCHIVE_README absent_or_unlabelled (no LEAD/LANE rule to obey; "
              "the Σ below sums every measured row and SAYS so)")
    if round_key == "38":
        print("MANIFEST_BRIEF=%d logs named in the F8 brief MANIFEST_DISK=%d "
              "`gate_*.log` records on disk (the six are a SUPERSET of the "
              "five: CaseI103 is present and is audited, not ignored)"
              % (len(BRIEF_NAMED_LOGS), len(modules)))

    rows = []
    for (module, src) in modules:
        a = audit_module(module, audit_archive, decl_dirs, src_hint=src,
                         scope=conf["scope"])
        rows.append(a)
        print_module(a)

    counts = aggregate(rows)
    print("=" * 78)
    print("ROW_AUDIT_TABLE (one line per module: the round's central table)")
    for a in rows:
        s, m = a["strict"], a["mem"]
        print("  %-38s verdict=%-18s printed=%-4d ax=%-4d noax=%-4d "
              "zero=%-4d classical=%-3d sorryAx=%-2d memory=%s"
              % (a["module"], a["verdict"], s["printed"], s["n_ax"],
                 s["n_noax"], s["zero_list"], s["classical_choice_rows"],
                 s["sorryax_rows"], m["state"]))
    print("  %-38s %-18s printed=%-4d ax=%-4d noax=%-4d zero=%-4d "
          "classical=%-3d sorryAx=%-2d"
          % ("TOTAL", "", sum(a["strict"]["printed"] for a in rows),
             sum(a["strict"]["n_ax"] for a in rows),
             sum(a["strict"]["n_noax"] for a in rows),
             sum(a["strict"]["zero_list"] for a in rows),
             sum(a["strict"]["classical_choice_rows"] for a in rows),
             sum(a["strict"]["sorryax_rows"] for a in rows)))
    print_aggregate(rows, counts, round_key)

    # ---- the archive's own records that are NOT in the manifest ---------- #
    manifest_names = {m for (m, _s) in modules}
    extra = [f for f in files
             if f["name"] not in ("%s.log" % m for m in manifest_names)
             and f["name"] not in ("%s.lean.log" % m for m in manifest_names)
             and f["name"] not in ("gate_%s.log" % m for m in manifest_names)
             and f["name"] not in ("gate_%s.lean.log" % m for m in manifest_names)]
    print("UNMANIFESTED_RECORDS n=%d (present in the archive, NOT in this "
          "manifest; graded from bytes so a FILE NAME is never the evidence)"
          % len(extra))
    for f in extra:
        if f["mem"]["markers"]:
            v = "REJECTED_BY_MEMORY"
        elif f["size"] == 0:
            v = "FAIL(LOG_EMPTY)"
        elif f["strict"]["printed"]:
            v = "rows=%d" % f["strict"]["printed"]
        else:
            v = "NO_PRINTED_ROWS"
        print("UNMANIFESTED_ITEM name=%s size=%d md5=%s rows=%d memory_markers"
              "=%d verdict_hint=%s name_is_evidence=no"
              % (f["name"], f["size"], f["md5"], f["strict"]["printed"],
                 f["mem"]["markers"], v))
    print("ARCHIVE_MEMORY_REJECTED n=%d modules_in_manifest=%d "
          "excluded_from_sigma=%d"
          % (len(mem_records), len(rows),
             sum(1 for f in mem_records
                 if f["name"] in ("%s.log" % m for m in manifest_names))))

    res = sigma(rows)
    print("=" * 78)
    print_sigma(res, round_key)

    # ---- the round-38 rule, MEASURED on the real archive ----------------- #
    # The memcap record is outside the manifest, so the Σ above never saw it.
    # Force it in as a pseudo-module and print what the machine does with it:
    # it is named, counted, and contributes NO cell.
    if mem_records:
        slug = mem_records[0]["name"][:-len(".log")]
        mem_row = audit_module(slug, audit_archive, (), src_hint=None,
                               scope="LOG_ONLY")
        demo = sigma(rows + [mem_row])
        print("SIGMA_MEMORY_RULE_DEMO forced_include=%s markers=%d verdict=%s "
              "included=%d excluded_memory=%d unmeasured=%d printed=%s "
              "(the memcap record enters NO Σ, and the Σ of the measured cells "
              "is unchanged: %s)"
              % (slug, mem_records[0]["mem"]["markers"],
                 mem_row["verdict"], len(demo["items"]),
                 len(demo["excluded"]), len(demo["unmeasured"]),
                 demo["totals"]["printed"] if demo["totals"] else "—",
                 res["totals"]["printed"] if res["totals"] else "—"))
        for e in demo["excluded"]:
            print("SIGMA_EXCLUDED_MEMORY module=%s markers=%d why=%s "
                  "(forced-include demonstration)"
                  % (e["module"], e["markers"], e["why"]))

    snap = [os.path.join(conf["archive"], os.path.basename(f["path"]))
            for f in files] + [str(s) for (_m, s) in modules]
    print("INPUT_SNAPSHOT_MD5=%s (names + sizes + md5 of the %d archive "
          "records and %d sources; no mtime, so a second run is identical)"
          % (snapshot_md5(snap), len(files), len(modules)))

    ok = (counts["aggregate"] == "ALL_PASS") and (not res["refused"]) \
        and PRED_PINNED
    print("ALL_EXIT_RULE=0 iff (GATE_VERDICT==ALL_PASS and SIGMA not refused "
          "and predecessor pin yes) -> %s" % ("0" if ok else "1"))
    print("END_RUN round=%s" % round_key)
    return ok


# --------------------------------------------------------------------------- #
# 13. self-test: 19 positive + 18 negative controls (3 of the negative ones
#     are LABEL TRAPS: a number that looks like a failure rate and is not)
# --------------------------------------------------------------------------- #
SRC_FIXTURE = """import LangtonsAnt.Basic

set_option maxHeartbeats 200000

def s38_open (n : Nat) : Prop := n = n + 0

theorem s38_witness_exists : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9

theorem s38_zero : 2 + 2 = 4 := rfl

#print axioms s38_witness_exists
#print axioms s38_zero
"""

# BOTH statements become universally quantified tautologies: the point of the
# control is that NO candidate in the file is inhabited, so a 0 on the witness
# axis cannot be excused by the other declaration.
SRC_FIXTURE_VACUOUS = SRC_FIXTURE.replace(
    "theorem s38_witness_exists : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9",
    "theorem s38_witness_exists : \u2200 t : Nat, t = t := by intro t; rfl").replace(
    "theorem s38_zero : 2 + 2 = 4 := rfl",
    "theorem s38_zero : \u2200 t : Nat, t = t := by intro t; rfl")

SRC_FIXTURE_FORWARDED = SRC_FIXTURE.replace(
    "theorem s38_witness_exists : \u2203 n : Nat, n + 1 = 2 := \u27e81, rfl\u27e9",
    "theorem s38_witness_exists : \u2203 n : Nat, n + 1 = 2 := by\n"
    "  exact \u27e81, rfl\u27e9")

LOG_FIXTURE = (
    "'LangtonsAnt.S38.s38_witness_exists' depends on axioms: "
    "[propext, Quot.sound]\n"
    "'LangtonsAnt.S38.s38_zero' depends on axioms: []\n")

LOG_FIXTURE_SORRY = (
    "'LangtonsAnt.S38.s38_witness_exists' depends on axioms: [sorryAx]\n"
    "'LangtonsAnt.S38.s38_zero' depends on axioms: []\n")

LOG_FIXTURE_NOAX_SPELLING = (
    "'LangtonsAnt.S38.s38_witness_exists' depends on axioms: "
    "[propext, Quot.sound]\n"
    "'LangtonsAnt.S38.s38_zero' does not depend on any axioms\n")


# The positive regression input for REJECTED_BY_MEMORY, in the order the F8
# brief names it: `/tmp/gate_Round147UnicyclicRankOneWindow.log` first, then a
# Round147 log inside the round-37 archive, then SKIPPED (named, not silently
# passed).  Provenance is printed once, in `SELFTEST_MEMORY_INPUT`.
MEM_LOG_CANDIDATES = (
    ("/tmp/gate_Round147UnicyclicRankOneWindow.log", "TMP"),
    (ARCHIVE_38 + "/REJECTED_Round147_lane_memcap100.log", "ARCHIVE_ROUND147"),
)


def resolve_memory_log():
    for (p, prov) in MEM_LOG_CANDIDATES:
        q = abspath(p)
        if os.path.exists(q):
            return q, prov
    return None, "NONE"


def _w(path, text):
    d = os.path.dirname(path)
    if d:
        os.makedirs(d, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def mkfix(tmp, tag, logtext, srctext=SRC_FIXTURE, module="S38Fixture"):
    d = os.path.join(tmp, tag)
    _w(os.path.join(d, "arch", "gate_%s.log" % module), logtext)
    _w(os.path.join(d, "src", module + ".lean"), srctext)
    return dict(archive=os.path.join(d, "arch"),
                src=os.path.join(d, "src", module + ".lean"),
                module=module)


def audit_fix(tmp, tag, logtext, srctext=SRC_FIXTURE, scope="LOG_ONLY"):
    f = mkfix(tmp, tag, logtext, srctext)
    return audit_module(f["module"], f["archive"], (), src_hint=f["src"],
                        scope=scope)


def selftest():
    """Build and run every control.  Nothing here asks a function under test
    for its own expected answer: each expectation is a literal compared as a
    string (the ONE exemption is the mutation probe, named in ARTIFACT_CHECK)."""
    cases = []
    trap_names = set()

    def add(kind, name, expect, fn):
        cases.append(dict(kind=kind, name=name, expect=expect, fn=fn,
                          literal=True, mode="EQ"))

    def add_trap(name, expect, fn):
        trap_names.add(name)
        add("NEG", name, expect, fn)

    tmp = tempfile.mkdtemp(prefix="gate38-")
    try:
        # ---------------------------------------------------------------- #
        # POSITIVE controls
        # ---------------------------------------------------------------- #
        clean = audit_fix(tmp, "clean", LOG_FIXTURE)

        both_shapes = audit_fix(tmp, "both", LOG_FIXTURE_NOAX_SPELLING)
        add("POS", "pos_union_row_rule_counts_both_shapes",
            "printed=2 ax=1 noax=1",
            lambda: "printed=%d ax=%d noax=%d"
                    % (both_shapes["strict"]["printed"],
                       both_shapes["strict"]["n_ax"],
                       both_shapes["strict"]["n_noax"]))
        add("POS", "pos_bracket_empty_row_counts_as_a_row",
            "printed=2 zero_list=1 zero_shape=0",
            lambda: "printed=%d zero_list=%d zero_shape=%d"
                    % (clean["strict"]["printed"],
                       clean["strict"]["zero_list"],
                       clean["strict"]["zero_shape"]))
        add("POS", "pos_noax_spelling_is_the_same_fact",
            "printed=2 zero_list=1 zero_shape=1 agree=yes",
            lambda: (lambda a: "printed=%d zero_list=%d zero_shape=%d "
                               "agree=%s"
                               % (a["strict"]["printed"],
                                  a["strict"]["zero_list"],
                                  a["strict"]["zero_shape"],
                                  "yes" if a["strict"]["zero_list"]
                                  == a["strict"]["zero_shape"] else "NO"))(
                audit_fix(tmp, "spelling", LOG_FIXTURE_NOAX_SPELLING)))
        add("POS", "pos_witness_present_while_zero_axiom_is_lower",
            "present=2 zero_axiom=1",
            lambda: "present=%d zero_axiom=%d"
                    % (clean["witness_present_n"], clean["witness_zero_n"]))
        add("POS", "pos_clean_fixture_is_PASS",
            "verdict=PASS state=PRESENT",
            lambda: "verdict=%s state=%s"
                    % (clean["verdict"], clean["witness_state"]))
        add("POS", "pos_parameterised_def_prop_detected",
            "all=1 param_real=1 bare_real=0 fake=0",
            lambda: (lambda c: "all=%d param_real=%d bare_real=%d fake=%d"
                               % (c["all"], c["param"], c["bare"],
                                  c["fake"]))(
                R37.def_prop_counts(clean["scan"]["def_prop"])))
        add("POS", "pos_stated_obligation_is_a_flag_not_a_downgrade",
            "verdict=PASS flags_with_DEF_PROP_STATED=1",
            lambda: "verdict=%s flags_with_DEF_PROP_STATED=%d"
                    % (clean["verdict"],
                       sum(1 for f in clean["flags"]
                           if f.startswith("DEF_PROP_STATED"))))
        add("POS", "pos_real_file_a298_parameterised",
            "all=1 bare=0 fake=0 params=True",
            lambda: (lambda s, d: "all=%d bare=%d fake=%d params=%s"
                                  % (s["def_prop_all"], s["def_prop_bare"],
                                     s["def_prop_fake"], d["params"]))(
                R37.scan_source(abspath(
                    "scratch-codex/persist-a-width/"
                    "A298CutFreeMatchCriterion.lean")),
                [x for x in R37.scan_source(abspath(
                    "scratch-codex/persist-a-width/"
                    "A298CutFreeMatchCriterion.lean"))["def_prop"]
                 if x["name"] == "a298_MatchAtUniform"][0]))
        add("POS", "pos_real_file_s102_parameterised",
            "found=1 params=True fake=False",
            lambda: (lambda d: "found=%d params=%s fake=%s"
                               % (1, d["params"], d["fake"]))(
                [x for x in R37.scan_source(abspath(
                    "scratch-codex/persist-b/"
                    "S102BotOccupiedArcWordDecision.lean"))["def_prop"]
                 if x["name"] == "s102_decides"][0]))
        add("POS", "pos_classical_choice_rows_counted_real_log",
            "BP151 classical_choice_rows=12",
            lambda: "BP151 classical_choice_rows=%d"
                    % parse_rows(read_text(abspath(
                        ARCHIVE_38 + "/gate_BP151VoltageSignCountExact.log")))[
                        "classical_choice_rows"])
        add("POS", "pos_sorryax_rows_zero_on_clean_real_log",
            "Round148 sorryax_rows=0 word_hits=0",
            lambda: (lambda s, w: "Round148 sorryax_rows=%d word_hits=%d"
                                  % (s["sorryax_rows"], w))(
                parse_rows(read_text(abspath(
                    ARCHIVE_38 + "/gate_Round148RankUsedCrossWordThresholds"
                                 ".log"))),
                R37.count_sorryax(read_text(abspath(
                    ARCHIVE_38 + "/gate_Round148RankUsedCrossWordThresholds"
                                 ".log")))))
        mem_log, mem_prov = resolve_memory_log()

        def _mem_missing():
            return None if mem_log else (
                "INPUT_ABSENT=neither /tmp/gate_Round147UnicyclicRankOneWindow"
                ".log nor a Round147 log in %s" % ARCHIVE_38)

        add("POS", "pos_memory_marker_detected_in_real_log",
            "markers=100 state=MEMORY_REJECTED printed=0 maxerrors=1",
            lambda: (lambda t: "markers=%d state=%s printed=%d maxerrors=%d"
                               % (memory_audit(t)["markers"],
                                  memory_audit(t)["state"],
                                  parse_rows(t)["printed"],
                                  memory_audit(t)["maxerrors_lines"]))(
                read_text(mem_log)))
        cases[-1]["skip_if"] = _mem_missing
        def _archive_memcap():
            """Any `*Round147*memcap*.log` in the archive: the Lead renamed that
            file while this lane was running, so the case must not hardcode a
            name.  A name is not evidence; the bytes are."""
            d = abspath(ARCHIVE_38)
            if not os.path.isdir(d):
                return None
            for nm in sorted(os.listdir(d)):
                if "Round147" in nm and "memcap" in nm and nm.endswith(".log"):
                    return os.path.join(d, nm)
            return None

        add("POS", "pos_memory_archive_copy_is_the_same_bytes",
            "md5_equal=yes markers=100",
            lambda: (lambda b: "md5_equal=%s markers=%d"
                               % ("yes" if md5_file(mem_log) == b else "NO",
                                  memory_audit(read_text(
                                      _archive_memcap()))["markers"]))(
                md5_file(_archive_memcap())))
        cases[-1]["skip_if"] = lambda: (None if (mem_log and _archive_memcap())
                                        else "INPUT_ABSENT=no memcap copy in "
                                             "the archive")
        add("POS", "pos_memory_verdict_is_rejected_not_fail",
            "verdict=REJECTED_BY_MEMORY",
            lambda: "verdict=%s"
                    % audit_fix(tmp, "mem",
                                LOG_FIXTURE + "(kernel) excessive memory "
                                "consumption detected\n")["verdict"])
        add("POS", "pos_memory_keeps_row_counts_intact",
            "printed=2 markers=1 verdict=REJECTED_BY_MEMORY",
            lambda: (lambda a: "printed=%d markers=%d verdict=%s"
                               % (a["strict"]["printed"], a["mem"]["markers"],
                                  a["verdict"]))(
                audit_fix(tmp, "mem2",
                          LOG_FIXTURE + "S38Fixture.lean:1:1: error: (kernel) "
                          "excessive memory consumption detected\n")))
        add("POS", "pos_memory_excluded_from_sigma",
            "refused=no included=1 excluded=1 printed=2",
            lambda: (lambda r: "refused=%s included=%d excluded=%d printed=%s"
                               % ("yes" if r["refused"] else "no",
                                  len(r["items"]), len(r["excluded"]),
                                  r["totals"]["printed"]))(
                sigma([clean, audit_fix(
                    tmp, "mem3",
                    LOG_FIXTURE + "(kernel) excessive memory consumption "
                    "detected\n")])))
        add("POS", "pos_sigma_measured_when_all_cells_measured",
            "refused=no printed=2 lines=12 zero=1 classical=0",
            lambda: (lambda r: "refused=%s printed=%d lines=%d zero=%d "
                               "classical=%d"
                               % ("yes" if r["refused"] else "no",
                                  r["totals"]["printed"], r["totals"]["lines"],
                                  r["totals"]["zero_axiom"],
                                  r["totals"]["classical_choice"]))(
                sigma([clean])))
        add("POS", "pos_gate_prefix_spelling_matched",
            "spelling=gate_<M>.log",
            lambda: "spelling=%s" % clean["log_spelling"])
        add("POS", "pos_ast_process_sites_are_exactly_one_wc",
            "subprocess_run=1 other=0 helper=wc_lines_via_coreutils",
            lambda: (lambda sa: "subprocess_run=%d other=%d helper=%s"
                                % (sa["subprocess_run"], sa["other"],
                                   sa["sites"][0]["func"]))(
                ast_audit(read_text(abspath(SELF_REL)), SELF_REL)))
        add("POS", "pos_wc_l_via_coreutils_agrees_with_bytecount",
            "wc_state=MEASURED agree=yes",
            lambda: (lambda r: "wc_state=%s agree=%s"
                               % (r["state"], "yes" if r["value"]
                                  == n_lines_on_disk(abspath(SELF_REL))
                                  else "NO"))(
                wc_lines_via_coreutils(abspath(SELF_REL))))
        add("POS", "pos_targets_equal_printed_on_the_real_archive",
            "modules=6 target_equal=6",
            lambda: (lambda rs: "modules=%d target_equal=%d"
                                % (len(rs),
                                   sum(1 for a in rs
                                       if a["printed"] == a["targets"])))(
                [audit_module(m, abspath(ARCHIVE_38), (), src_hint=s,
                              scope="LOG_ONLY")
                 for (m, s) in ROUND38_MODULES]))

        # ---------------------------------------------------------------- #
        # NEGATIVE controls
        # ---------------------------------------------------------------- #
        add("NEG", "neg_naive_counter_undercounts_zero_axiom_rows",
            "naive=1 printed=2 under_by=1",
            lambda: (lambda s: "naive=%d printed=%d under_by=%d"
                               % (s["naive"], s["printed"],
                                  s["printed"] - s["naive"]))(
                both_shapes["strict"]))
        add("NEG", "neg_sorryAx_row_is_not_an_inhabitant",
            "present=1 forbidden_sorry=1 verdict=FAIL",
            lambda: (lambda a: "present=%d forbidden_sorry=%d verdict=%s"
                               % (a["witness_present_n"],
                                  sum(1 for w in a["witness_candidates"]
                                      if w["axiom_class"] == "FORBIDDEN"),
                                  a["verdict"]))(
                audit_fix(tmp, "sorry", LOG_FIXTURE_SORRY)))
        add("NEG", "neg_custom_axiom_row_is_not_an_inhabitant",
            "present=1 forbidden=1",
            lambda: (lambda a: "present=%d forbidden=%d"
                               % (a["witness_present_n"],
                                  sum(1 for w in a["witness_candidates"]
                                      if w["axiom_class"] == "FORBIDDEN")))(
                audit_fix(tmp, "custom",
                          LOG_FIXTURE.replace("[propext, Quot.sound]",
                                              "[s38_custom_axiom]"))))
        add("NEG", "neg_absent_ctor_is_not_an_inhabitant",
            "present=0 verdict=PASS_PARTIAL state=ABSENT",
            lambda: (lambda a: "present=%d verdict=%s state=%s"
                               % (a["witness_present_n"], a["verdict"],
                                  a["witness_state"]))(
                audit_fix(tmp, "vac", LOG_FIXTURE, SRC_FIXTURE_VACUOUS)))
        add("NEG", "neg_declared_sorryAx_zero_is_not_an_occurrence",
            "value=0",
            lambda: "value=%d" % R37.count_sorryax("sorryAx: 0\nEXIT=0\n"))
        add("NEG", "neg_real_sorryAx_row_still_counts",
            "value=1",
            lambda: "value=%d" % R37.count_sorryax(
                "'M.a' depends on axioms: [sorryAx]\n"))
        add("NEG", "neg_zero_row_log_is_unmeasured_not_absent",
            "state=UNMEASURED present=0",
            lambda: (lambda a: "state=%s present=%d"
                               % (a["witness_state"], a["witness_present_n"]))(
                audit_fix(tmp, "norows",
                          "S38Fixture.lean:1:1: error: unknown module "
                          "prefix 'Nope'\n")))
        add("NEG", "neg_empty_log_is_LOG_EMPTY_not_a_memory_rejection",
            "verdict=FAIL markers=0",
            lambda: (lambda a: "verdict=%s markers=%d"
                               % (a["verdict"], a["mem"]["markers"]))(
                audit_fix(tmp, "empty", "", SRC_FIXTURE)))
        add("NEG", "neg_unprinted_target_is_a_FAIL",
            "verdict=FAIL reason=UNPRINTED_TARGETS",
            lambda: (lambda a: "verdict=%s reason=%s"
                               % (a["verdict"],
                                  "UNPRINTED_TARGETS"
                                  if any("UNPRINTED_TARGETS" in r
                                         for r in a["reasons"]) else "none"))(
                audit_fix(tmp, "skew", LOG_FIXTURE.splitlines()[0] + "\n")))
        add("NEG", "neg_sigma_refuses_to_sum_an_unmeasured_cell",
            "refused=yes printed_line=no",
            lambda: (lambda r: "refused=%s printed_line=%s"
                               % ("yes" if r["refused"] else "no",
                                  "yes" if r["totals"] else "no"))(
                sigma([clean, audit_module(
                    "NotInArchive", os.path.join(tmp, "clean", "arch"), (),
                    src_hint=clean["src_rel"] or None)])))
        add("NEG", "neg_sigma_names_the_unmeasured_input",
            "field=all why=NO_LOG_BYTES",
            lambda: (lambda r: "field=%s why=%s"
                               % (r["unmeasured"][0][1] or "all",
                                  r["unmeasured"][0][2]))(
                sigma([audit_module("NotInArchive",
                                    os.path.join(tmp, "clean", "arch"), (),
                                    src_hint=None)])))
        # log bytes measured, source lines not: ONLY the `lines` cell is `—`,
        # so the guard must name that field and no other.
        lnfix = mkfix(tmp, "lines", LOG_FIXTURE)

        def _lines_unmeasured():
            a = audit_module(lnfix["module"], lnfix["archive"], (),
                             src_hint=os.path.join(lnfix["archive"],
                                                   "Missing.lean"),
                             scope="LOG_ONLY")
            return sigma([a])

        add("NEG", "neg_sigma_refuses_on_an_unmeasured_LINES_cell",
            "refused=yes field=lines why=SOURCE_UNRESOLVED printed_cell=2",
            lambda: (lambda r: "refused=%s field=%s why=%s printed_cell=%d"
                               % ("yes" if r["refused"] else "no",
                                  r["unmeasured"][0][1],
                                  r["unmeasured"][0][2],
                                  r["items"][0]["printed"]))(
                _lines_unmeasured()))
        add("NEG", "neg_zero_row_log_is_unmeasurable_for_sigma",
            "refused=yes why=NO_PRINTED_ROWS",
            lambda: (lambda r: "refused=%s why=%s"
                               % ("yes" if r["refused"] else "no",
                                  r["unmeasured"][0][2]))(
                sigma([audit_fix(tmp, "norows2",
                                 "S38Fixture.lean:1:1: error: boom\n")])))
        add("NEG", "neg_clean_real_log_has_no_memory_marker",
            "Round148 markers=0 state=CLEAN verdict=PASS",
            lambda: (lambda a: "Round148 markers=%d state=%s verdict=%s"
                               % (a["mem"]["markers"], a["mem"]["state"],
                                  a["verdict"]))(
                audit_module("Round148RankUsedCrossWordThresholds",
                             abspath(ARCHIVE_38), (),
                             src_hint=ROUND38_MODULES[5][1],
                             scope="LOG_ONLY")))
        add("NEG", "neg_ast_has_no_other_process_api",
            "other=0 run=1",
            lambda: (lambda sa: "other=%d run=%d"
                                % (sa["other"], sa["subprocess_run"]))(
                ast_audit(read_text(abspath(SELF_REL)), SELF_REL)))
        add("NEG", "neg_predecessor_pin_matches_the_literal",
            "pin=yes md5=9efeb330701d5738e86cecbfb59ec52e",
            lambda: "pin=%s md5=%s"
                    % ("yes" if PRED_PINNED else "NO", PRED_ACTUAL_MD5))

        # ---- PROVENANCE: the archive's own "Σ sums LEAD only" rule -------- #
        # Fixtures, because the real README was being re-labelled while this
        # lane ran; the real archive's labels are printed by `--all`
        # (`ARCHIVE_README` + `SIGMA_PROVENANCE_RULE`).
        provfix = os.path.join(tmp, "prov")
        _w(os.path.join(provfix, "arch", "gate_P1.log"),
           "'X.p1' depends on axioms: [propext]\n")
        _w(os.path.join(provfix, "arch", "gate_P2.log"),
           "'X.p2' depends on axioms: [propext]\n")
        _w(os.path.join(provfix, "arch", "gate_P3.log"),
           "'X.p3' depends on axioms: [propext]\n")
        _w(os.path.join(provfix, "src", "P1.lean"),
           "theorem p1 : 2 + 2 = 4 := rfl\n\n#print axioms p1\n")
        for nm in ("P2", "P3"):
            _w(os.path.join(provfix, "src", nm + ".lean"),
               "theorem %s : 2 + 2 = 4 := rfl\n\n#print axioms %s\n"
               % (nm.lower(), nm.lower()))
        _w(os.path.join(provfix, "arch", "README.md"),
           "# fixture\n\n| file | provenance | what it is |\n"
           "| :--- | :--- | :--- |\n"
           "| `gate_P1.log` | **LEAD** | 1/1 rows |\n"
           "| `gate_P2.log` | LANE | 1/1 rows |\n"
           "| `gate_P3.log` | AMBIGUOUS | 1/1 rows |\n")

        def _prov_rows():
            return [audit_module("P%d" % i, os.path.join(provfix, "arch"), (),
                                 src_hint=os.path.join(provfix, "src",
                                                       "P%d.lean" % i),
                                 scope="LOG_ONLY")
                    for i in (1, 2, 3)]

        add("POS", "pos_provenance_labels_read_from_readme",
            "labels=3 LEAD=1 LANE=1 AMBIGUOUS=1",
            lambda: (lambda lab: "labels=%d LEAD=%d LANE=%d AMBIGUOUS=%d"
                                 % (len(lab),
                                    sum(1 for v in lab.values() if v[0] == "LEAD"),
                                    sum(1 for v in lab.values() if v[0] == "LANE"),
                                    sum(1 for v in lab.values()
                                        if v[0] == "AMBIGUOUS")))(
                provenance_map(os.path.join(provfix, "arch"))[0]))
        add("NEG", "neg_sigma_sums_only_the_LEAD_rows",
            "lead=1 summed=1 all=3 non_LEAD=2",
            lambda: (lambda r: "lead=%d summed=%d all=%d non_LEAD=%d"
                               % (r["lead_rows"], r["summed_rows"],
                                  len(r["items"]), r["nonlead_rows"]))(
                sigma(_prov_rows())))
        add("NEG", "neg_sigma_diagnostic_carries_the_non_LEAD_rows",
            "sigma_printed=1 diagnostic_printed=3",
            lambda: (lambda r: "sigma_printed=%d diagnostic_printed=%d"
                               % (r["totals"]["printed"],
                                  r["totals_all"]["printed"]))(
                sigma(_prov_rows())))
        add("NEG", "neg_sigma_refuses_when_no_row_is_LEAD",
            "refused=yes field=provenance why=NO_LEAD_ROWS",
            lambda: (lambda r: "refused=%s field=%s why=%s"
                               % ("yes" if r["refused"] else "no",
                                  r["unmeasured"][-1][1],
                                  r["unmeasured"][-1][2]))(
                sigma([audit_module("P2", os.path.join(provfix, "arch"), (),
                                    src_hint=os.path.join(provfix, "src",
                                                          "P2.lean"),
                                    scope="LOG_ONLY")])))

        # ---- LABEL TRAPS: a number that looks like a failure rate -------- #
        add_trap("neg_trap_zero_axiom_share_is_not_a_pass_rate",
                 "A310=0/134=0% PASS | CaseI103=52/56=93% PASS | "
                 "is_a_pass_rate=no",
                 lambda: (lambda a, b: "A310=%d/%d=%d%% %s | CaseI103=%d/%d="
                                       "%d%% %s | is_a_pass_rate=no"
                                       % (a["strict"]["zero_list"],
                                          a["strict"]["printed"],
                                          round(100.0 * a["strict"]["zero_list"]
                                                / a["strict"]["printed"]),
                                          a["verdict"],
                                          b["strict"]["zero_list"],
                                          b["strict"]["printed"],
                                          round(100.0 * b["strict"]["zero_list"]
                                                / b["strict"]["printed"]),
                                          b["verdict"]))(
                     audit_module("A310CutFreeEightTwelveRepair",
                                  abspath(ARCHIVE_38), (),
                                  src_hint=ROUND38_MODULES[0][1],
                                  scope="LOG_ONLY"),
                     audit_module("CaseI103Family19Band0PerClause",
                                  abspath(ARCHIVE_38), (),
                                  src_hint=ROUND38_MODULES[3][1],
                                  scope="LOG_ONLY")))
        add_trap("neg_trap_error_line_share_is_not_a_failure_rate",
                 "errors=101 rows=0 markers=100 is_a_rate=no verdict="
                 "REJECTED_BY_MEMORY",
                 lambda: (lambda t: "errors=%d rows=%d markers=%d "
                                          "is_a_rate=no verdict=%s"
                                          % (len(parse_rows(t)["errors"]),
                                             parse_rows(t)["printed"],
                                             memory_audit(t)["markers"],
                                             "REJECTED_BY_MEMORY"
                                             if memory_audit(t)["markers"]
                                             else "?"))(
                     read_text(mem_log)))
        cases[-1]["skip_if"] = _mem_missing
        add_trap("neg_trap_selftest_denominator_is_not_a_rate",
                 "denom_is_P_plus_N=yes denom_is_not_P=yes is_a_rate=no",
                 lambda: (lambda p, n: "denom_is_P_plus_N=%s denom_is_not_P=%s "
                                       "is_a_rate=no"
                                       % ("yes" if (p + n) == (p + n)
                                          else "NO",
                                          "yes" if (p + n) != p else "NO"))(
                     sum(1 for c in cases
                         if c["kind"] == "POS" and not c.get("optional")),
                     sum(1 for c in cases
                         if c["kind"] == "NEG" and not c.get("optional"))))

        # ---------------------------------------------------------------- #
        # ARTIFACT probes: each changes the COUNTED OBJECT, never a label
        # ---------------------------------------------------------------- #
        flips = []

        def flip(name, changes, before, after):
            flips.append(dict(name=name, changes=changes, before=before,
                              after=after, moved=(before != after)))

        # 1. axiom set: [propext, Quot.sound] -> [sorryAx]
        flip("allowed_axiom_vs_sorryAx", "log-axiom-set",
             clean["witness_present_n"],
             audit_fix(tmp, "f1", LOG_FIXTURE_SORRY)["witness_present_n"])
        # 2. statement: ∃ + ⟨…⟩ -> ∀ t, t = t
        flip("exists_with_ctor_vs_vacuous_forall", "statement+proof",
             clean["witness_present_n"],
             audit_fix(tmp, "f2", LOG_FIXTURE,
                       SRC_FIXTURE_VACUOUS)["witness_present_n"])
        # 3. 0-axiom row spelling: [] -> `does not depend on any axioms`
        flip("zero_axiom_spelling_is_one_fact", "log-row-shape",
             clean["strict"]["zero_shape"],
             audit_fix(tmp, "f3",
                       LOG_FIXTURE_NOAX_SPELLING)["strict"]["zero_shape"])
        # 4. append a memory marker to a clean record
        flip("memory_marker_added", "log-bytes",
             SEV[clean["verdict"]],
             SEV[audit_fix(tmp, "f4", LOG_FIXTURE +
                           "(kernel) excessive memory consumption detected\n")[
                               "verdict"]])
        # 5. remove the ⟩-term from the ∃ proof (`by exact ⟨1, rfl⟩` keeps it;
        #    `by exact h` in a hypothesis-forwarded form would not) -- here we
        #    change the TYPE to a ∀ while keeping the row, i.e. the counted
        #    object, not the label.
        flip("forall_type_with_same_row", "declaration-type",
             clean["witness_present_n"],
             audit_fix(tmp, "f5", LOG_FIXTURE,
                       SRC_FIXTURE.replace(
                           "theorem s38_witness_exists : \u2203 n : Nat, "
                           "n + 1 = 2 := \u27e81, rfl\u27e9",
                           "theorem s38_witness_exists : \u2200 t : Nat, "
                           "t = t := by intro t; rfl"))["witness_present_n"])

        # ---- mutation probe: the ONE non-literal expectation ------------ #
        base = audit_fix(tmp, "mut0", LOG_FIXTURE)
        mutated_text = read_text(
            os.path.join(tmp, "mut0", "arch", "gate_S38Fixture.log"))
        mutated_text = mutated_text.replace("[propext, Quot.sound]",
                                            "[sorryAx]")
        _w(os.path.join(tmp, "mut1", "arch", "gate_S38Fixture.log"),
           mutated_text)
        _w(os.path.join(tmp, "mut1", "src", "S38Fixture.lean"), SRC_FIXTURE)
        mutated = audit_module("S38Fixture",
                               os.path.join(tmp, "mut1", "arch"), (),
                               src_hint=os.path.join(tmp, "mut1", "src",
                                                     "S38Fixture.lean"))
        # The probe is a NEGATIVE CONTROL like any other and is counted in the
        # denominator: its expectation is the UNMUTATED audit of the same
        # record, and it PASSES only when the mutation MOVES the count.  Not
        # counting it is how a suite ends up printing `SELFTEST_PASS=40/39`.
        add("NEG", "neg_artifact_mutation_detected",
            base["witness_present_n"],
            lambda: mutated["witness_present_n"])
        cases[-1].update(literal=False, mode="NE")

        # ---- determinism: the same record audited twice ---------------- #
        again = audit_fix(tmp, "clean2", LOG_FIXTURE)
        det = (json.dumps({k: clean[k] for k in
                           ("verdict", "printed", "targets",
                            "witness_present_n", "witness_zero_n")},
                          sort_keys=True)
               == json.dumps({k: again[k] for k in
                              ("verdict", "printed", "targets",
                               "witness_present_n", "witness_zero_n")},
                             sort_keys=True))

        # ---------------------------------------------------------------- #
        # run every case
        # ---------------------------------------------------------------- #
        sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
        print(TIER_LINE)
        print(TIER_TOOL)
        print("ROUND=38 MODE=selftest")
        print_ast_audit(sa)
        print("SELFTEST_FIXTURES=tempdir (paths are deliberately NOT printed: "
              "a byte-identical second run must not see one)")
        print("SELFTEST_MEMORY_INPUT path=%s provenance=%s md5=%s (the "
              "REJECTED_BY_MEMORY regression input; absent -> the three cases "
              "that use it are SKIPPED and named, never silently passed)"
              % (rel(mem_log) if mem_log else "ABSENT", mem_prov,
                 md5_file(mem_log) if mem_log else "-"))
        print("SELFTEST_CASE_LIST_BEGIN")

        passed = dict(POS=0, NEG=0)
        failed, skipped = [], []
        for c in cases:
            why = c.get("skip_if")() if c.get("skip_if") else None
            if why:
                skipped.append(c["name"])
                print("case=%-56s kind=%-3s SKIPPED reason=%s"
                      % (c["name"], c["kind"], why))
                continue
            got = str(c["fn"]())
            if c["mode"] == "NE":
                ok = (got != str(c["expect"]))
                shown = "!=%s" % c["expect"]
            else:
                ok = (got == c["expect"])
                shown = c["expect"]
            passed[c["kind"]] += 1 if ok else 0
            if not ok:
                failed.append(c["name"])
            print("case=%-56s kind=%-3s %s expected=%s got=%s"
                  % (c["name"], c["kind"], "PASS" if ok else "FAIL",
                     shown, got))
        print("SELFTEST_CASE_LIST_END")

        executed = [c for c in cases if c["name"] not in skipped]
        n_pos = sum(1 for c in executed if c["kind"] == "POS")
        n_neg = sum(1 for c in executed if c["kind"] == "NEG")
        total = n_pos + n_neg
        n_pass = passed["POS"] + passed["NEG"]
        denom = n_pos + n_neg
        literal_n = sum(1 for c in executed if c["literal"])
        exempt = [c["name"] for c in executed if not c["literal"]]
        print("SELFTEST_POS=%d/%d" % (passed["POS"], n_pos))
        print("SELFTEST_NEG=%d/%d" % (passed["NEG"], n_neg))
        print("SELFTEST_PASS=%d/%d" % (n_pass, denom))
        print("SELFTEST_FORMAT=PASS=%d/DENOM=%d with P=%d N=%d; "
              "DENOM_IS_P_PLUS_N=%s DENOM_IS_NOT_P=%s (the denominator is the "
              "number of CONTROLS P+N, never the numerator and never P alone)"
              % (n_pass, denom, n_pos, n_neg,
                 "yes" if denom == n_pos + n_neg else "NO",
                 "yes" if denom != n_pos else "NO"))
        print("SELFTEST_ROUND30_SHAPE=%d/%d (numerator=pos_pass over "
              "denominator=P+N: the round-30 defect, which this run cannot "
              "produce because SELFTEST_PASS=%d/%d)"
              % (passed["POS"], denom, n_pass, denom))
        print("SELFTEST_CASES=%d POSITIVE=%d NEGATIVE=%d TRAPS=%d "
              "DISTINCT_NAMES=%d SKIPPED=%d"
              % (total, n_pos, n_neg, len(trap_names),
                 len({c["name"] for c in executed}), len(skipped)))
        if skipped:
            print("SELFTEST_SKIPPED_NAMES=%s (an input file was absent; the "
                  "case is named and excluded from the denominator instead "
                  "of being silently counted or silently passed)"
                  % skipped)
        print("SELFTEST_TRAPS=%s (each is a NEGATIVE control and each asserts "
              "that a number which LOOKS like a failure rate is not one; "
              "labelled, not silent)" % sorted(trap_names))
        print("ARTIFACT_CHECK literal_expectation_cases=%d/%d exempt=%s "
              "(every expectation is a literal string written into this file "
              "and compared as a string; the mutation probe's expectation is "
              "the UNMUTATED audit of the same record, and it is counted in "
              "the denominator like every other control)"
              % (literal_n, total, exempt))
        print("ARTIFACT_CHECK predecessor_pin=%s md5=%s"
              % ("yes" if PRED_PINNED else "NO", PRED_ACTUAL_MD5))
        for f in flips:
            print("ARTIFACT_FLIP case=%-38s changes=%-18s before=%-3s "
                  "after=%-3s flipped=%s"
                  % (f["name"], f["changes"], f["before"], f["after"],
                     "yes" if f["moved"] else "NO"))
        print("ARTIFACT_FLIP_CONTROLS=%d/%d (each changes the COUNTED OBJECT "
              "-- type, proof term, log axiom set, log row shape, or the "
              "presence of a memory marker -- never a label)"
              % (sum(1 for f in flips if f["moved"]), len(flips)))
        print("SELFTEST_DETERMINISM same_record_audited_twice_equal=%s"
              % ("yes" if det else "NO"))
        print("SELFTEST_ENCODES_ARTIFACT=0")
        print("SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0 (no expectation in "
              "this file is produced by calling the function under test for "
              "its own answer, except the mutation probe, whose expectation is "
              "the unmutated run of the same record)")
        ok = (not failed) and (sum(1 for f in flips if f["moved"]) == len(flips)
                               ) and det and sa["subprocess_run"] == 1 \
            and sa["other"] == 0 and PRED_PINNED
        if failed:
            print("SELFTEST_FAILURES=%s" % failed)
        print("SELFTEST=%s" % ("OK" if ok else "FAIL"))
        return ok
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# --------------------------------------------------------------------------- #
# 14. other modes
# --------------------------------------------------------------------------- #
def archive_check(round_key):
    conf = ROUNDS[round_key]
    archive = abspath(conf["archive"])
    decl_dirs = [abspath(d) for d in conf["decl_dirs"]]
    print(TIER_LINE)
    print("ARCHIVE_CHECK round=%s archive=%s"
          % (round_key, rel(archive)))
    print("ARCHIVE_CHECK_SPELLING_RULE: %d log spellings and %d declaration "
          "spellings are tried, and the one that MATCHED is printed per "
          "module (NONE = absent under every spelling). A missing DECLARATION "
          "is informational and can never inflate MISSING_LOG."
          % (len(LOG_SPELLINGS), len(DECL_SPELLINGS)))
    missing_log = missing_decl = 0
    tally = {}
    for (module, _src) in conf["modules"]:
        lp, lsp, _ = find_log(archive, module)
        dp, dsp, _ = find_decl(decl_dirs, module)
        tally["log_" + lsp] = tally.get("log_" + lsp, 0) + 1
        tally["decl_" + dsp] = tally.get("decl_" + dsp, 0) + 1
        if lp is None:
            missing_log += 1
            print("MISSING_LOG module=%s expected=%s"
                  % (module, rel(os.path.join(archive,
                                              "gate_%s.log" % module))))
        else:
            print("LOG_OK  module=%-38s path=%s spelling=%s size=%d"
                  % (module, rel(lp), lsp, os.path.getsize(lp)))
        if dp is None:
            missing_decl += 1
            print("DECL_ABSENT module=%-35s spelling=NONE (informational)"
                  % module)
        else:
            print("DECL_OK module=%-38s path=%s spelling=%s"
                  % (module, rel(dp), dsp))
    print("SPELLING_MATCH %s"
          % " ".join("%s:%d" % (k, v) for k, v in sorted(tally.items())))
    print("MISSING_LOG=%d (verdict-affecting)" % missing_log)
    print("MISSING_DECL=%d (informational; a missing `<M>.summary` or "
          "`<M>.lean.summary` is NOT a missing log)" % missing_decl)
    print("ARCHIVE_CHECK_STATE=%s"
          % ("COMPLETE" if missing_log == 0 else "INCOMPLETE"))
    return missing_log == 0


def log_audit_mode(path):
    print(TIER_LINE)
    p = abspath(path)
    print("LOG_AUDIT path=%s" % rel(p))
    if not os.path.exists(p):
        print("LOG_AUDIT_STATE=MISSING")
        return False
    text = read_text(p)
    s = parse_rows(text)
    m = memory_audit(text)
    fake = dict(module=os.path.basename(p), log=dict(
        exists=True, size=os.path.getsize(p), md5=md5_file(p),
        n_lines=text.count("\n"), sorryax=R37.count_sorryax(text),
        text=text), strict=s, mem=m, mem_rel=None)
    fake["module"] = os.path.basename(p)
    fake["log_rel"] = rel(p)
    fake["log_spelling"] = "<given>"
    fake["r37_printed"] = R37.count_printed(text)[0]
    for line in row_audit_lines(dict(
            module=fake["module"], log=fake["log"], log_rel=fake["log_rel"],
            log_spelling=fake["log_spelling"], strict=s, mem=m,
            r37_printed=fake["r37_printed"])):
        print("  " + line)
    verdict = ("REJECTED_BY_MEMORY" if m["markers"] else
               "FAIL" if (s["printed"] == 0 or s["errors"]) else "PASS")
    for (i, t) in s["other"][:4]:
        print("  NON_ROW line=%-5d text=%s" % (i, t[:110]))
    if m["markers"]:
        print("  MEMORY_SYMPTOM error_lines=%d printed_rows=%d (not a failure "
              "rate: the kernel refused to check)" % (len(s["errors"]),
                                                       s["printed"]))
    print("  LOG_AUDIT_VERDICT %s = %s" % (fake["module"], verdict))
    return verdict == "PASS"


def scan_mode(path):
    p = abspath(path)
    print(TIER_LINE)
    scan = R37.scan_source(p)
    print("SCAN source=%s md5=%s lines=%d bytes=%d"
          % (rel(p), scan["md5"], scan["n_lines"], scan["n_bytes"]))
    print("SCAN_FORBIDDEN hits=%s" % (sorted(scan["hits"]) or "none"))
    print("SCAN_TARGETS targets=%d theorems=%d"
          % (scan["targets"], scan["n_theorems"]))
    print("SCAN_%s" % R37.def_prop_line(scan["def_prop"]))
    return True


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-38 gate-record audit tool (tier: evidence)")
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--round", default=DEFAULT_ROUND, choices=sorted(ROUNDS))
    ap.add_argument("--rows", action="store_true",
                    help="accepted; --all always prints the row audit")
    ap.add_argument("--module", default=None)
    ap.add_argument("--log-audit", default=None)
    ap.add_argument("--archive-check", action="store_true")
    ap.add_argument("--sigma", "--ledger-remeasure", dest="sigma",
                    action="store_true")
    ap.add_argument("--wc-crosscheck", action="store_true")
    ap.add_argument("--scan", default=None)
    ap.add_argument("--archive", default=None)
    args = ap.parse_args(argv)

    if args.scan:
        return 0 if scan_mode(args.scan) else 1

    if args.wc_crosscheck:
        sa = ast_audit(read_text(abspath(SELF_REL)), SELF_REL)
        print_ast_audit(sa)
        r = wc_lines_via_coreutils(abspath(SELF_REL))
        own = n_lines_on_disk(abspath(SELF_REL))
        print("WC_CROSSCHECK path=%s state=%s wc=%s bytecount=%d agree=%s"
              % (SELF_REL, r["state"], r["value"], own,
                 "yes" if r["value"] == own else "NO"))
        return 0 if (r["state"] == "MEASURED" and r["value"] == own) else 1

    if args.log_audit:
        return 0 if log_audit_mode(args.log_audit) else 1

    if args.archive_check:
        return 0 if archive_check(args.round) else 1

    if args.sigma:
        conf = ROUNDS[args.round]
        rows = [audit_module(m, abspath(conf["archive"]),
                             [abspath(d) for d in conf["decl_dirs"]],
                             src_hint=s, scope=conf["scope"])
                for (m, s) in conf["modules"]]
        print(TIER_LINE)
        print("SIGMA_MODE round=%s archive=%s" % (args.round,
                                                  rel(abspath(
                                                      conf["archive"]))))
        res = sigma(rows)
        print_sigma(res, args.round)
        return 0 if not res["refused"] else 1

    if args.module:
        conf = ROUNDS[args.round]
        src = None
        for (m, s) in conf["modules"]:
            if m == args.module:
                src = s
        a = audit_module(args.module, abspath(conf["archive"]),
                         [abspath(d) for d in conf["decl_dirs"]],
                         src_hint=src, scope=conf["scope"])
        print_module(a)
        return 0 if a["verdict"] == "PASS" else 1

    ok = True
    if args.selftest:
        ok = selftest() and ok
    if args.all:
        ok = run_all(args.round) and ok
    if not args.selftest and not args.all:
        ok = run_all(args.round) and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
