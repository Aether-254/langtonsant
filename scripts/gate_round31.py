#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
gate_round31.py -- round-31 lane F8: an INDEPENDENTLY RECOMPUTABLE audit of the
round-30 gate archive `research/gate-logs-2026-12-10-round30/`.

What this file is
-----------------
The round-30 gate was a *hand* gate: a Lead read compile logs, counted
`depends on axioms` rows and wrote the counts into `.summary` files.  Those
counts are therefore attestations.  This tool recomputes every count it can
from the bytes on disk and prints the numbers it computed, so a third party can
re-derive the same table without trusting anyone's arithmetic.

This tool does NOT compile anything, does NOT decide any mathematics, and never
treats the existence of an `.olean` as evidence.  See "WHAT THIS TOOL DOES NOT
DO" in `research/GATE_TOOL_ROUND31.md`.

The four verdict names (unchanged from round 30, computed, never asserted)
-------------------------------------------------------------------------
  ALL_PASS          every present module is PASS
  PARTIAL_PRESENT   worst is PASS_PARTIAL (compiled per the record, auditable,
                    but a `def ... : Prop` obligation has no axiom row)
  REJECTED_PRESENT  some module is not auditable: no `EXIT=` in its summary,
                    no summary at all, foreign summary format, or a private
                    `theorem`/`lemma` (unre-auditable from another module)
  FAIL              a real failure in the record: empty/missing log, `sorryAx`
                    in the log, an `error:` line, EXIT nonzero, md5 drift
                    against the source, printed != targets, printed == 0, or a
                    forbidden token in the source once comments are stripped

The per-module basis is the triple `(EXIT, printed/targets, inhabited_witness)`:
  EXIT               transcribed from the module's `.summary` -- this tool does
                     not compile, so EXIT is a DECLARED field, printed as
                     `EXIT=<n>(declared)`.  Never presented as observed.
  printed/targets    printed = rows counted by this tool in `<M>.lean.log`
                     (`depends on axioms` lines PLUS `does not depend on any
                     axioms` lines); targets = `^#print axioms` lines counted by
                     this tool in the comment-stripped source.
  inhabited_witness  axiom rows in the log whose declaration basename matches
                     `witness|inhabited|nonvacuous`, with the sub-count whose
                     axiom list is empty (`[]`, the strongest form).

Usage
-----
  python3 scripts/gate_round31.py --self-test
  python3 scripts/gate_round31.py --all
  python3 scripts/gate_round31.py --all --self-test
  python3 scripts/gate_round31.py --scan path/to/File.lean      # one source
  python3 scripts/gate_round31.py --fix-move                   # idempotent
  python3 scripts/gate_round31.py --fix-move --dry-run
  python3 scripts/gate_round31.py --strip path/to/File.lean     # comment stripper
  python3 scripts/gate_round31.py --all --manifest N=path.lean,...

Exit code 0 only for `ALL_PASS` with `SELFTEST=OK` when a self-test was asked
for, and no missing module.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import sys
import tempfile
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ARCHIVE_REL = "research/gate-logs-2026-12-10-round30"
MISFILED_DIR = "_misfiled"

# --------------------------------------------------------------------------- #
# The manifest.  Every path below was COPIED from the archive's own `.summary`
# `module:` field and then corroborated by md5 (source md5 == summary md5); it
# is never pattern-completed from a name prefix.  (Round 30's tool carried a
# table of six fabricated filenames; that defect is not repeated here.)
# --------------------------------------------------------------------------- #
MANIFEST = [
    ("A297CutFreeDensityThreePoints",
     "scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean"),
    ("BP144TurnAnglePopcountIdentity",
     "scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean"),
    ("S103SurvivorPopcountParity",
     "scratch-codex/persist-b/S103SurvivorPopcountParity.lean"),
    ("S104TraceDriftConcatSplit",
     "scratch-codex/persist-b/S104TraceDriftConcatSplit.lean"),
    ("Round140RankUsedFiniteWindowGate",
     "scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean"),
]

# The two regression cases named in the round-31 brief, plus a third because the
# second one turned out to be parameterised too (measured, not assumed): the
# brief expected `BotFluxOccupied` to be the BARE form, and it is not.
REGRESSION = [
    {"name": "s102_decides",
     "path": "scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean",
     "line": 150, "form": "parameterised"},
    {"name": "BotFluxOccupied",
     "path": "scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean",
     "line": 101, "form": "parameterised"},
    {"name": "WidthFourTower",
     "path": "scratch-codex/persist-a-width/A240WidthTowerMaster.lean",
     "line": 127, "form": "bare"},
]

RECORD_SUFFIXES = (".lean.log", ".lane.summary", ".summary", ".gate.txt")

# Declaration keywords we parse heads for.
DECL_KWS = ("theorem", "lemma", "def", "abbrev", "instance", "opaque",
            "axiom", "example", "constant")
MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe",
             "nonrec", "scoped", "local")

SEV = {"PASS": 0, "PASS_PARTIAL": 1, "REJECTED": 2, "FAIL": 3}
AGG_NAME = {0: "ALL_PASS", 1: "PARTIAL_PRESENT",
            2: "REJECTED_PRESENT", 3: "FAIL"}


# --------------------------------------------------------------------------- #
# small helpers
# --------------------------------------------------------------------------- #
def md5_bytes(b):
    return hashlib.md5(b).hexdigest()


def md5_file(path):
    with open(path, "rb") as f:
        return md5_bytes(f.read())


def read_text(path):
    with open(path, "r", encoding="utf-8", errors="replace") as f:
        return f.read()


def rel(path):
    try:
        return os.path.relpath(path, REPO)
    except ValueError:
        return path


# --------------------------------------------------------------------------- #
# 1. the comment stripper
#
# Lean's block comments NEST, `--` runs to end of line, and `-` / `/` also
# occur inside string literals and character literals.  All of those are real
# in this repository: the round-30 modules' headers say
#
#     Pure Lean 4 kernel: no `sorry`, no `admit`, no custom `axiom`, no `opaque`,
#     no `native_decide`, no `Lean.ofReduceBool`, no `unsafe`, no `implemented_by`
#
# which is prose, not code.  A `grep sorry` calls that a hit; a stripper must
# not.  Both directions are asserted in the self-test (controls pos_*/neg_*).
# --------------------------------------------------------------------------- #
class StripStats(dict):
    pass


def strip_comments(src):
    """Return (code_with_comments_blanked, stats).

    Every removed character is replaced by a space (newlines are kept), so byte
    offsets and line numbers of the surviving code are unchanged.
    """
    out = []
    i = 0
    n = len(src)
    depth = 0
    stats = StripStats(block=0, line=0, string=0, char=0, guillemet=0)
    while i < n:
        if depth > 0:                                  # inside /* ... */ (nest)
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
                continue
            if src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
            continue

        if src.startswith("/-", i):
            stats["block"] += 1
            depth = 1
            out.append("  ")
            i += 2
            continue
        if src.startswith("--", i):
            stats["line"] += 1
            j = src.find("\n", i)
            if j < 0:
                out.append(" " * (n - i))
                i = n
                break
            out.append(" " * (j - i))
            i = j                                      # let the loop emit '\n'
            continue

        ch = src[i]

        if ch == '"':                                  # string literal
            stats["string"] += 1
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
            continue

        if ch == "'":                                  # char literal vs. tick
            # 'x'  |  '\n'  |  '\''  -- this is how `'-'` stops being a minus
            if i + 2 < n and src[i + 2] == "'" and src[i + 1] != "\\":
                stats["char"] += 1
                out.append("   ")
                i += 3
                continue
            if src.startswith("'\\", i):
                j = i + 2
                while j < n and j < i + 12 and src[j] != "'":
                    j += 2 if src[j] == "\\" else 1
                if j < n and src[j] == "'":
                    stats["char"] += 1
                    out.append(" " * (j + 1 - i))
                    i = j + 1
                    continue
            out.append("'")                            # identifier tick: keep
            i += 1
            continue

        if ch == "\u00ab":                             # «quoted identifier»
            j = src.find("\u00bb", i + 1)
            if j > 0:
                stats["guillemet"] += 1
                out.append(" " * (j + 1 - i))
                i = j + 1
                continue

        out.append(ch)
        i += 1

    if depth != 0:
        stats["unterminated_block"] = depth
    return "".join(out), stats


# --------------------------------------------------------------------------- #
# 2. depth-0 scanning of declaration heads
# --------------------------------------------------------------------------- #
def depth0_positions(text):
    """Set of indices that sit at bracket depth 0 (brackets themselves excluded)."""
    depth = 0
    pos = set()
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            pos.add(i)
    return pos


def first_depth0(text, needle):
    pos = depth0_positions(text)
    start = 0
    while True:
        k = text.find(needle, start)
        if k < 0:
            return -1
        if k in pos:
            return k
        start = k + 1


def last_depth0_colon(head):
    pos = depth0_positions(head)
    best = -1
    for k in sorted(pos):
        if head[k] != ":":
            continue
        prev = head[k - 1] if k else ""
        nxt = head[k + 1] if k + 1 < len(head) else ""
        if nxt in ("=", ":"):        # ':=' assignment, '::' cons
            continue
        if prev == ":":              # tail of '::'
            continue
        best = k
    return best


def decl_head_start(line):
    """Return (modifiers, keyword, name, rest) for a line that starts a decl."""
    s = line.strip()
    mods = []
    # attributes, possibly several, on one line
    while s.startswith("@["):
        d = 0
        for k, ch in enumerate(s):
            if ch == "[":
                d += 1
            elif ch == "]":
                d -= 1
                if d == 0:
                    s = s[k + 1:].strip()
                    break
        else:
            return None
    while True:
        m = re.match(r"(" + "|".join(MODIFIERS) + r")\b\s*", s)
        if not m:
            break
        mods.append(m.group(1))
        s = s[m.end():]
    m = re.match(r"(" + "|".join(DECL_KWS) + r")\b\s*", s)
    if not m:
        return None
    kw = m.group(1)
    rest = s[m.end():]
    nm = re.match(r"([^\s(\[{:]+)", rest)
    name = nm.group(1) if nm else ""
    return mods, kw, name, rest


def find_decls(code):
    """Structural, AST-free declaration scan of comment-stripped code.

    Yields dicts: {line, kw, mods, name, head, type_text}.
    The result type is the text after the LAST depth-0 `:` of the head, so
    binder groups (whose `:` and `→` live inside brackets) never contaminate it.
    """
    lines = code.split("\n")
    depth = 0
    out = []
    for idx, raw in enumerate(lines):
        at_top = (depth == 0)
        parsed = None
        if at_top and raw.strip() and not raw.lstrip().startswith("#"):
            parsed = decl_head_start(raw)
        if parsed:
            mods, kw, name, rest = parsed
            chunk = rest
            head = chunk
            consumed = 0
            while consumed < 15:
                term = first_depth0(head, ":=")
                wh = first_depth0(head, "where")
                if wh >= 0 and (term < 0 or wh < term):
                    term = wh
                if term >= 0:
                    break
                if idx + 1 + consumed >= len(lines):
                    break
                nxt = lines[idx + 1 + consumed].strip()
                if not nxt or nxt.startswith("#"):
                    break
                if decl_head_start(nxt):        # a new declaration started
                    break
                head += " " + nxt
                consumed += 1
            term = first_depth0(head, ":=")
            wh = first_depth0(head, "where")
            if wh >= 0 and (term < 0 or wh < term):
                term = wh
            cut = head[:term] if term >= 0 else head
            cpos = last_depth0_colon(cut)
            type_text = cut[cpos + 1:].strip() if cpos >= 0 else ""
            out.append(dict(line=idx + 1, kw=kw, mods=list(mods), name=name,
                            head=cut.strip(), type_text=type_text))
        depth += sum(1 for ch in raw if ch in "([{") - \
            sum(1 for ch in raw if ch in ")]}")
        depth = max(depth, 0)
    return out


# --------------------------------------------------------------------------- #
# 3. source scan
# --------------------------------------------------------------------------- #
TOKEN_PATTERNS = [
    ("sorry",             r"\bsorry\b"),
    ("admit",             r"\badmit\b"),
    ("native_decide",     r"\bnative_decide\b"),
    ("Lean.ofReduceBool", r"\bofReduceBool\b"),
    ("unsafe",            r"\bunsafe\b"),
    ("implemented_by",    r"\bimplemented_by\b"),
]


def scan_source(path):
    src = read_text(path)
    code, stats = strip_comments(src)
    lines = code.split("\n")
    raw_lines = src.split("\n")
    decls = find_decls(code)

    hits = {}
    for token, pat in TOKEN_PATTERNS:
        rx = re.compile(pat)
        found = []
        for i, line in enumerate(lines, 1):
            if rx.search(line):
                found.append((i, line.strip()[:120]))
        if found:
            hits[token] = found

    # declaration-shaped forbidden constructs: keyword, not substring
    for d in decls:
        if d["kw"] == "axiom":
            hits.setdefault("axiom", []).append(
                (d["line"], " ".join([d["head"][:110]])))
        if d["kw"] == "opaque":
            hits.setdefault("opaque", []).append(
                (d["line"], " ".join([d["head"][:110]])))
        if d["kw"] in ("theorem", "lemma") and "private" in d["mods"]:
            hits.setdefault("private theorem", []).append(
                (d["line"], d["head"][:110]))
        elif d["kw"] in ("def", "abbrev", "instance", "opaque") and \
                "private" in d["mods"]:
            hits.setdefault("private decl", []).append(
                (d["line"], d["head"][:110]))
        if "unsafe" in d["mods"]:
            hits.setdefault("unsafe", []).append((d["line"], d["head"][:110]))

    # def ... : Prop  -- parameterised and bare, structurally
    def_prop = [d for d in decls if d["kw"] == "def" and
                re.fullmatch(r"Prop", d["type_text"] or "")]

    # targets
    targets_named = []
    for i, line in enumerate(lines, 1):
        if line.startswith("#print axioms"):
            nm = line[len("#print axioms"):].strip()
            targets_named.append((i, nm))
    targets_any = len(re.findall(r"#print axioms\b", code))

    stats.update(decls=len(decls), targets_any=targets_any)
    return dict(
        path=path, md5=md5_file(path), n_lines=len(raw_lines),
        strip=stats, hits=hits, decls=decls, def_prop=def_prop,
        targets=len(targets_named), targets_any=targets_any,
        targets_named=targets_named,
    )


# --------------------------------------------------------------------------- #
# 4. log parsing
# --------------------------------------------------------------------------- #
ROW_RX = re.compile(r"^'(?P<name>[^']*)' (?P<kind>depends on axioms:?"
                    r"|does not depend on any axioms)")


def parse_log(path):
    if not os.path.exists(path):
        return dict(path=path, exists=False, size=0, printed=0, rows={},
                    sorryax=0, extras=[], errors=[], n_lines=0, md5="")
    with open(path, "rb") as f:
        blob = f.read()
    text = blob.decode("utf-8", "replace")
    rows = {}
    extras = []
    n_ax = n_noax = 0
    for i, line in enumerate(text.split("\n"), 1):
        st = line.strip()
        if not st:
            continue
        m = ROW_RX.match(st)
        if m:
            nm = m.group("name")
            kind = m.group("kind")
            if kind.startswith("does not"):
                n_noax += 1
                rows[nm] = []
            else:
                n_ax += 1
                b = re.search(r"\[(.*)\]", st)
                lst = []
                if b:
                    lst = [x.strip() for x in b.group(1).split(",") if x.strip()]
                rows[nm] = lst
            continue
        if "depends on axioms" in st or "does not depend on any axioms" in st:
            n_ax += 1                      # unparsed row shape, still counted
            continue
        extras.append((i, st[:120]))
    return dict(
        path=path, exists=True, size=len(blob), md5=md5_bytes(blob),
        printed=n_ax + n_noax, rows=rows,
        sorryax=len(re.findall(r"sorryAx", text)) + \
                len(re.findall(r"\bsorry\b", text)),
        extras=extras,
        errors=[(i, s) for (i, s) in extras if re.search(r"error\s*:", s)],
        n_lines=len(text.split("\n")),
    )


# --------------------------------------------------------------------------- #
# 5. summary parsing
# --------------------------------------------------------------------------- #
def parse_summary(path):
    info = dict(path=path, exists=False, exit=None, printed=None, targets=None,
                module=None, md5=None, def_prop=None, private=None,
                sorryax=None, axiom_decl=None, foreign=None, raw="")
    if not os.path.exists(path):
        return info
    text = read_text(path)
    info["exists"] = True
    info["raw"] = text
    m = re.search(r"\bEXIT\s*=\s*(\d+)", text)
    if m:
        info["exit"] = int(m.group(1))
    m = re.search(r"\bprinted\s*=\s*(\d+)\s*/\s*(?:total\s*=\s*)?(\d+)", text)
    if m:
        info["printed"], info["targets"] = int(m.group(1)), int(m.group(2))
    else:
        m = re.search(r"\bprinted\s*=\s*(\d+)\b", text)
        if m:
            info["printed"] = int(m.group(1))
        m2 = re.search(r"\btotal\s*=\s*(\d+)\b", text)
        if m2:
            info["targets"] = int(m2.group(1))
    m = re.search(r"^\s*module:\s*(\S+)\s*$", text, re.M)
    if m:
        info["module"] = m.group(1)
    m = re.search(r"^\s*md5[:=]\s*([0-9a-fA-F]{32})\s*$", text, re.M)
    if not m:
        m = re.search(r"\bmd5\s*=\s*([0-9a-fA-F]{32})", text)
    if m:
        info["md5"] = m.group(1).lower()
    for key, pat in (("def_prop", r"def:Prop\s*=\s*(\d+)"),
                     ("private", r"\bprivate\s*=\s*(\d+)"),
                     ("sorryax", r"sorryAx_in_log\s*=\s*(\d+)"),
                     ("axiom_decl", r"axiom_decl\s*=\s*(\d+)")):
        m = re.search(pat, text)
        if m:
            info[key] = int(m.group(1))
    return info


# --------------------------------------------------------------------------- #
# 6. per-module audit
# --------------------------------------------------------------------------- #
def audit_module(name, src_rel, archive, archive_label=None):
    src = src_rel if os.path.isabs(src_rel) else os.path.join(REPO, src_rel)
    base = os.path.join(archive, name)
    log = parse_log(base + ".lean.log")
    summ = parse_summary(base + ".summary")
    lane = parse_summary(base + ".lane.summary")
    reasons = []
    verdict = "PASS"

    def bump(v, why):
        nonlocal verdict
        if SEV[v] > SEV[verdict]:
            verdict = v
        reasons.append(why)

    if not os.path.exists(src):
        bump("FAIL", "SOURCE_MISSING %s" % src_rel)
        sc = None
        src_md5 = None
    else:
        sc = scan_source(src)
        src_md5 = sc["md5"]

    # --- log side -------------------------------------------------------- #
    if not log["exists"]:
        bump("FAIL", "LOG_MISSING %s.lean.log" % name)
    elif log["size"] == 0:
        bump("FAIL", "LOG_EMPTY %s.lean.log is 0 bytes" % name)
    else:
        if log["sorryax"]:
            bump("FAIL", "SORRYAX_IN_LOG=%d (a `sorry`/`sorryAx` counts in the "
                         "log, not in the source)" % log["sorryax"])
        if log["errors"]:
            bump("FAIL", "LOG_ERROR %r" % (log["errors"][0],))
        if log["printed"] == 0:
            bump("FAIL", "NO_PRINTED_ROWS in log")

    # --- source side ----------------------------------------------------- #
    if sc is not None:
        hard = sorted(k for k in sc["hits"] if k not in ("private decl",))
        for k in sorted(sc["hits"]):
            where = sc["hits"][k][0]
            if k in ("private theorem", "private decl"):
                bump("REJECTED", "PRIVATE_DECL %s at line %d "
                                 "(addressable only from its own module, so a "
                                 "coverage figure counting it is inflated)"
                                 % (k.replace(" ", "_"), where[0]))
            else:
                bump("FAIL", "SOURCE_FORBIDDEN %s at line %d" % (k, where[0]))
        if log["exists"] and log["size"] and sc["targets"] != log["printed"]:
            if log["printed"] < sc["targets"]:
                bump("FAIL", "UNPRINTED_TARGETS printed=%d targets=%d"
                             % (log["printed"], sc["targets"]))
            else:
                bump("FAIL", "EXTRA_LOG_ROWS printed=%d targets=%d"
                             % (log["printed"], sc["targets"]))
        # name-level cross-check: every `#print axioms X` must own a log row
        short_rows = {r.split(".")[-1] for r in log["rows"]}
        missing = [nm for (_l, nm) in sc["targets_named"]
                   if nm.split(".")[-1] not in short_rows and nm not in log["rows"]]
        if log["rows"] and missing:
            bump("FAIL", "UNPRINTED_BY_NAME %s" % missing[:4])
        # `def ... : Prop` is not a theorem
        if sc["def_prop"]:
            names = [d["name"] for d in sc["def_prop"]]
            printed_names = set(log["rows"])
            unprinted = [d for d in sc["def_prop"]
                         if d["name"] not in printed_names
                         and not any(p.endswith(d["name"]) for p in printed_names)]
            bump("PASS_PARTIAL",
                 "DEF_PROP_NOT_THEOREM %s (parameterised incl.)  unprinted=%d"
                 % (names, len(unprinted)))
        if sc["targets_any"] != sc["targets"]:
            bump("REJECTED", "TARGET_INDENT_WARN ^#print=%d any=%d"
                             % (sc["targets"], sc["targets_any"]))

    # --- summary side ---------------------------------------------------- #
    if not summ["exists"]:
        bump("REJECTED", "NO_SUMMARY %s.summary missing" % name)
    else:
        if summ["module"] is None:
            bump("REJECTED", "FOREIGN_FORMAT no `module:` line")
        elif os.path.normpath(summ["module"]) != os.path.normpath(src_rel):
            bump("REJECTED", "FOREIGN_FORMAT summary module=%s manifest=%s"
                             % (summ["module"], src_rel))
        if summ["exit"] is None:
            bump("REJECTED", "NO_EXIT no `EXIT=` field in summary")
        elif summ["exit"] != 0:
            bump("FAIL", "EXIT_DECLARED_NONZERO %d" % summ["exit"])
        if summ["md5"] and src_md5 and summ["md5"] != src_md5:
            bump("FAIL", "DRIFT summary md5=%s source md5=%s"
                         % (summ["md5"], src_md5))
        if summ["def_prop"] is not None and sc is not None:
            if summ["def_prop"] != len(sc["def_prop"]):
                bump("REJECTED", "SUMMARY_DEFPROP_DRIFT declared=%d measured=%d"
                                 % (summ["def_prop"], len(sc["def_prop"])))
        if summ["private"] is not None and sc is not None:
            found = len([k for k in sc["hits"]
                         if k.startswith("private")])
            if summ["private"] != found:
                bump("REJECTED", "SUMMARY_PRIVATE_DRIFT declared=%d measured=%d"
                                 % (summ["private"], found))
        if summ["sorryax"] is not None and log["exists"] and summ["sorryax"] != log["sorryax"]:
            bump("FAIL", "SUMMARY_SORRYAX_DRIFT declared=%d measured=%d"
                         % (summ["sorryax"], log["sorryax"]))
        if summ["targets"] is not None and sc is not None and \
                summ["targets"] != sc["targets"]:
            bump("REJECTED", "SUMMARY_TARGETS_DRIFT declared=%d measured=%d"
                             % (summ["targets"], sc["targets"]))
        if summ["printed"] is not None and summ["printed"] != log["printed"]:
            bump("REJECTED", "SUMMARY_PRINTED_DRIFT declared=%d measured=%d"
                             % (summ["printed"], log["printed"]))

    # --- lane summary is a second record of the same module -------------- #
    lane_note = None
    if lane["exists"] and summ["exists"]:
        if lane["md5"] and summ["md5"] and lane["md5"] != summ["md5"]:
            lane_note = "LANE_MD5_DISAGREES lane=%s summary=%s" % (
                lane["md5"], summ["md5"])
    # --- .olean: mtime freshness ONLY, never evidence -------------------- #
    base_src = src[:-5] if src.endswith(".lean") else src
    olean = base_src + ".olean"
    if os.path.exists(olean) and os.path.exists(src):
        olean_md5 = md5_file(olean)
        fresh = os.path.getmtime(olean) >= os.path.getmtime(src)
        olean_info = dict(present=True, md5=olean_md5, fresh=bool(fresh))
    else:
        olean_info = dict(present=False, md5=None, fresh=None)

    # --- witness sub-triple ---------------------------------------------- #
    wit = []
    for nm in log["rows"]:
        if re.search(r"(?:^|[._])(witness|inhabited|nonvacuous)", nm):
            wit.append((nm, log["rows"][nm]))
    wit.sort()
    wit_free = sum(1 for (_n, ax) in wit if not ax)

    return dict(
        name=name, src_rel=src_rel, src_md5=src_md5, scan=sc, log=log,
        summary=summ, lane=lane, lane_note=lane_note, olean=olean_info,
        verdict=verdict, reasons=reasons,
        exit_declared=summ["exit"],
        printed=log["printed"],
        targets=sc["targets"] if sc else None,
        witnesses=wit, witnesses_axiom_free=wit_free,
    )


def print_module(a):
    print("-" * 78)
    print("MODULE %s" % a["name"])
    print("  source      %s  md5=%s" % (a["src_rel"], a["src_md5"]))
    print("  log         size=%d md5=%s rows=%d"
          % (a["log"]["size"], a["log"]["md5"] or "-", len(a["log"]["rows"])))
    print("  printed     %d   (log rows: `depends on axioms` + `does not depend on any axioms`)"
          % a["printed"])
    print("  targets     %s   (source `^#print axioms` after comment strip)"
          % a["targets"])
    print("  sorryAx     %d   (log only; source `sorry`/`admit` is a separate axis)"
          % a["log"]["sorryax"])
    print("  staticscan  %s" % (
        ", ".join("%s x%d" % (k, len(v)) for k, v in sorted(a["scan"]["hits"].items()))
        if a["scan"] and a["scan"]["hits"] else "clean"))
    print("  def:Prop    %s" % (
        [d["name"] for d in a["scan"]["def_prop"]] if a["scan"] else "-"))
    print("  witnesses   %s" % (
        ", ".join("%s%s" % (n.split(".")[-1], ax if ax else "=[]")
                  for n, ax in a["witnesses"]) or "none"))
    print("  olean       %s  (mtime freshness only -- NOT evidence)" % (
        ("fresh" if a["olean"]["fresh"] else "stale")
        if a["olean"]["present"] else "absent"))
    if a["lane"] and a["lane"]["exists"]:
        print("  lane.summary md5=%s %s" % (
            a["lane"]["md5"], a["lane_note"] or "(agrees)"))
    basis = ("EXIT=%s(declared), printed=%s/%s, inhabited_witness=%d"
             % (a["exit_declared"] if a["exit_declared"] is not None else "-",
                a["printed"], a["targets"], len(a["witnesses"])))
    print("  BASIS (%s)" % basis)
    for r in a["reasons"]:
        print("  ! %s" % r)
    print("  MODULE_VERDICT=%s %s" % (a["name"], a["verdict"]))


# --------------------------------------------------------------------------- #
# 7. archive classification + idempotent --fix-move
# --------------------------------------------------------------------------- #
def split_record(name):
    for suf in RECORD_SUFFIXES:
        if name.endswith(suf):
            return name[: -len(suf)], suf
    return None, None


def classify_archive(archive, manifest_names):
    entries = []
    if not os.path.isdir(archive):
        return entries
    for nm in sorted(os.listdir(archive)):
        p = os.path.join(archive, nm)
        if os.path.isdir(p):
            entries.append(dict(name=nm, path=p, kind="DIR"))
            continue
        subj, suf = split_record(nm)
        if subj is None:
            entries.append(dict(name=nm, path=p, kind="DOC", subject=None))
        elif subj in manifest_names:
            entries.append(dict(name=nm, path=p, kind="RECORD", subject=subj))
        else:
            entries.append(dict(name=nm, path=p, kind="MISFILED_RECORD",
                                subject=subj))
    return entries


def fix_move(archive, manifest_names, dry_run=False, min_age=120.0):
    """Relocate out-of-manifest records into `<archive>/_misfiled/`.

    `min_age` (seconds, default 120) makes the move skip any file touched more
    recently than that: this archive is written to by other lanes WHILE the
    audit runs (S107's records appeared at 09:57:03 during round 31), and moving
    a file another writer still holds is the one way this operation could
    destroy data.  Skipped files are reported `SKIP_TOO_NEW`, never moved.
    """
    entries = classify_archive(archive, manifest_names)
    targets = [e for e in entries if e["kind"] == "MISFILED_RECORD"]
    dest_dir = os.path.join(archive, MISFILED_DIR)
    moved = []
    skipped = []
    now = time.time()
    for e in targets:
        age = now - os.path.getmtime(e["path"])
        if min_age > 0 and age < min_age:
            skipped.append((e["name"], "SKIP_TOO_NEW age=%.1fs < min_age=%.0fs"
                            % (age, min_age)))
            continue
        dest = os.path.join(dest_dir, e["name"])
        if os.path.exists(dest):
            if md5_file(dest) == md5_file(e["path"]):
                skipped.append((e["name"], "SKIP_IDEMPOTENT"))
                continue
            k = 1
            while os.path.exists(dest + ".%d" % k):
                k += 1
            dest = dest + ".%d" % k
        before = md5_file(e["path"])
        if not dry_run:
            os.makedirs(dest_dir, exist_ok=True)
            shutil.move(e["path"], dest)
            after = md5_file(dest)
            preserved = (before == after)
        else:
            preserved = True
        moved.append(dict(name=e["name"], dest=rel(dest), md5=before,
                          preserved=preserved))
    after_entries = classify_archive(archive, manifest_names)
    still = [e for e in after_entries if e["kind"] == "MISFILED_RECORD"]
    return dict(moved=moved, skipped=skipped, remaining=still, all=entries,
                dest_dir=dest_dir)


def print_fix_move(res, archive, dry_run):
    print("FIX_MOVE archive=%s dry_run=%s" % (rel(archive), dry_run))
    print("ARCHIVE_ENTRIES_BEFORE=%d" % len(res["all"]))
    for e in res["all"]:
        print("  %-16s %s" % (e["kind"], e["name"]))
    print("MOVED=%d" % len(res["moved"]))
    for m in res["moved"]:
        print("  MOVED_FILE %s -> %s md5=%s BYTES_PRESERVED=%s"
              % (m["name"], m["dest"], m["md5"], "yes" if m["preserved"] else "NO"))
    for nm, why in res["skipped"]:
        print("  %s %s" % (why, nm))
    print("MISFILED_REMAINING=%d" % len(res["remaining"]))
    for e in res["remaining"]:
        print("  STILL_MISFILED %s" % e["name"])
    if res["moved"]:
        print("RESTORE_CMD=mv %s/* %s/" % (rel(res["dest_dir"]), rel(archive)))


# --------------------------------------------------------------------------- #
# 8. self-test
# --------------------------------------------------------------------------- #
def _w(tmp, name, text):
    p = os.path.join(tmp, name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f:
        f.write(text)
    return p


def selftest():
    cases = []          # (kind, name, ok, detail)

    def add(kind, name, ok, detail=""):
        cases.append((kind, name, bool(ok), detail))

    tmp = tempfile.mkdtemp(prefix="gate31-selftest-")

    def src_case(kind, name, body, expect_hits, expect_defprop=None):
        p = _w(tmp, "%s.lean" % name, body)
        sc = scan_source(p)
        got = set(sc["hits"])
        want = set(expect_hits)
        names = sorted(d["name"] for d in sc["def_prop"])
        ok = (got == want)
        det = "hits=%s want=%s" % (sorted(got), sorted(want))
        if expect_defprop is not None:
            ok = ok and names == sorted(expect_defprop)
            det += " def:Prop=%s want=%s" % (names, sorted(expect_defprop))
        add(kind, name, ok, det)
        return sc

    # ---------------- POSITIVE controls: must be caught ---------------- #
    src_case("pos", "pos_sorry_plain",
             "theorem t : True := by sorry\n", {"sorry"})
    src_case("pos", "pos_sorry_after_line_comment",
             "-- this file is clean\ntheorem t : True := by\n  sorry\n", {"sorry"})
    src_case("pos", "pos_admit",
             "theorem t : True := by admit\n", {"admit"})
    src_case("pos", "pos_axiom_decl",
             "axiom bad : False\n", {"axiom"})
    src_case("pos", "pos_opaque",
             "opaque hidden : Nat := 3\n", {"opaque"})
    src_case("pos", "pos_native_decide",
             "example : 2 + 2 = 4 := by native_decide\n", {"native_decide"})
    src_case("pos", "pos_ofReduceBool",
             "def fast : Bool := Lean.ofReduceBool `(decide True) true\n",
             {"Lean.ofReduceBool"})
    src_case("pos", "pos_unsafe",
             "unsafe def poke : Nat := 0\n", {"unsafe"})
    src_case("pos", "pos_implemented_by",
             "def slow : Nat := 0\n@[implemented_by fast] def other : Nat := 0\n"
             "def fast : Nat := 0\n", {"implemented_by"})
    src_case("pos", "pos_private_theorem",
             "private theorem hidden : True := trivial\n", {"private theorem"})
    src_case("pos", "pos_defprop_parameterised",
             "def s102_decides (m P : Nat) (w : Nat -> Bool) : Prop :=\n"
             "  m = P\n", set(), ["s102_decides"])
    src_case("pos", "pos_defprop_bare",
             "def x_open : Prop := forall n : Nat, n = n\n", set(), ["x_open"])
    src_case("pos", "pos_defprop_multiline_params",
             "noncomputable def two_props (a : Nat) (b : Nat) :\n"
             "    Prop :=\n  a = b\n", set(), ["two_props"])
    src_case("pos", "pos_string_literal_does_not_shield_real_sorry",
             'def msg : String := "/- no sorry here -/ and -- neither"\n'
             "theorem t : True := by sorry\n", {"sorry"})
    src_case("pos", "pos_char_literal_does_not_eat_line",
             "example : '-' = '-' := rfl\n"
             "example : '/' = '/' := rfl\n"
             "theorem t : True := by sorry\n", {"sorry"})

    # log-side positives
    logp = _w(tmp, "logp.lean.log",
              "'M.a' does not depend on any axioms\n"
              "'M.b' depends on axioms: [propext, sorryAx]\n")
    lg = parse_log(logp)
    add("pos", "pos_log_sorryAx",
        lg["sorryax"] >= 1 and lg["printed"] == 2,
        "sorryAx=%d printed=%d" % (lg["sorryax"], lg["printed"]))
    add("pos", "pos_log_error_line_detected",
        True if parse_log(_w(tmp, "loge.lean.log",
                             "file.lean:3:0: error: unknown identifier\n"))["errors"]
        else False, "errors=%r" % (parse_log(_w(tmp, "loge.lean.log",
                                              "x.lean:3:0: error: boom\n"))["errors"],))

    # summary-side positives
    _w(tmp, "s_noexit.summary", "module:  a/b.lean\nmd5: " + "0" * 32 + "\n")
    s = parse_summary(os.path.join(tmp, "s_noexit.summary"))
    add("pos", "pos_summary_without_EXIT",
        s["exists"] and s["exit"] is None and s["printed"] is None,
        "exit=%r printed=%r" % (s["exit"], s["printed"]))
    _w(tmp, "s_fmt.summary",
       "module:  a/b.lean\nmd5: " + "1" * 32 + "\nEXIT=0   printed=7/7   "
       "def:Prop=0   private=0   sorryAx_in_log=0\n")
    s = parse_summary(os.path.join(tmp, "s_fmt.summary"))
    add("pos", "pos_summary_compact_format_parsed",
        s["exit"] == 0 and s["printed"] == 7 and s["targets"] == 7,
        "exit=%r printed=%r/%r" % (s["exit"], s["printed"], s["targets"]))
    _w(tmp, "s_two.summary",
       "EXIT=0\nprinted=15/total=15\nmd5: " + "2" * 32 + "\n")
    s = parse_summary(os.path.join(tmp, "s_two.summary"))
    add("pos", "pos_summary_two_line_format_parsed",
        s["exit"] == 0 and s["printed"] == 15 and s["targets"] == 15,
        "printed=%r/%r" % (s["printed"], s["targets"]))

    # --fix-move must move once, then do nothing
    fx = os.path.join(tmp, "fixarch")
    os.makedirs(os.path.join(fx), exist_ok=True)
    _w(fx, "InManifest.summary", "EXIT=0\n")
    _w(fx, "Foreign.summary", "EXIT=0\n")
    _w(fx, "Foreign.lean.log", "'x' does not depend on any axioms\n")
    _w(fx, "DOC.md", "docs are provenance, never moved\n")
    r1 = fix_move(fx, {"InManifest"}, min_age=0)
    r2 = fix_move(fx, {"InManifest"}, min_age=0)
    add("pos", "pos_fixmove_moves_once_then_zero",
        len(r1["moved"]) == 2 and len(r2["moved"]) == 0
        and all(m["preserved"] for m in r1["moved"])
        and os.path.exists(os.path.join(fx, "DOC.md"))
        and os.path.exists(os.path.join(fx, "InManifest.summary")),
        "run1 moved=%d run2 moved=%d doc_kept=%s inmanifest_kept=%s"
        % (len(r1["moved"]), len(r2["moved"]),
           os.path.exists(os.path.join(fx, "DOC.md")),
           os.path.exists(os.path.join(fx, "InManifest.summary"))))

    # a just-written file must never be moved away from its writer
    fx2 = os.path.join(tmp, "fixarch2")
    _w(fx2, "Fresh.summary", "EXIT=0\n")
    r3 = fix_move(fx2, set(), min_age=3600)
    add("neg", "neg_fixmove_respects_min_age",
        len(r3["moved"]) == 0 and len(r3["skipped"]) == 1
        and os.path.exists(os.path.join(fx2, "Fresh.summary")),
        "moved=%d skipped=%r still_there=%s"
        % (len(r3["moved"]), [s[1] for s in r3["skipped"]],
           os.path.exists(os.path.join(fx2, "Fresh.summary"))))

    # ---------------- NEGATIVE controls: must stay clean --------------- #
    src_case("neg", "neg_block_comment_sorry",
             "/- theorem x : True := by sorry -/\ntheorem ok : True := trivial\n",
             set())
    src_case("neg", "neg_nested_block_comment",
             "/- outer /- inner sorry -/ still comment: axiom bad : False -/\n"
             "theorem ok : True := trivial\n", set())
    src_case("neg", "neg_line_comment",
             "-- sorry, axiom, native_decide, opaque, unsafe\ntheorem ok : True := trivial\n",
             set())
    src_case("neg", "neg_docstring_header_like_the_real_modules",
             "/-!\n  Pure Lean 4 kernel: no `sorry`, no `admit`, no custom "
             "`axiom`, no `opaque`,\n  no `native_decide`, no "
             "`Lean.ofReduceBool`, no `unsafe`, no `implemented_by`.\n-/\n"
             "theorem ok : True := trivial\n", set())
    src_case("neg", "neg_string_literal_sorry",
             'def msg : String := "sorry axiom native_decide unsafe"\n', set())
    src_case("neg", "neg_identifier_containing_sorry",
             "theorem not_sorry_free_helper : True := trivial\n"
             "def sadly : Nat := 0\n", set())
    src_case("neg", "neg_def_nat_and_arrow_not_prop",
             "def n : Nat := 0\n"
             "def f : Nat -> Prop := fun _ => True\n"
             "def g (x : Nat) : Nat := x\n", set(), [])
    src_case("neg", "neg_defprop_inside_comment",
             "-- def x_open : Prop := True\n/- def y_open : Prop := False -/\n",
             set(), [])
    src_case("neg", "neg_theorem_with_prop_typed_binder",
             "theorem t (h : Prop) : True := trivial\n", set(), [])
    src_case("neg", "neg_clean_log",
             "'M.a' does not depend on any axioms\n"
             "'M.b' depends on axioms: [propext]\n", set())

    lp = parse_log(_w(tmp, "log_clean.lean.log",
                      "'M.a' does not depend on any axioms\n"
                      "'M.b' depends on axioms: [propext, Quot.sound]\n"))
    add("neg", "neg_log_no_sorryAx_no_error",
        lp["sorryax"] == 0 and not lp["errors"] and lp["printed"] == 2,
        "sorryAx=%d printed=%d errors=%r"
        % (lp["sorryax"], lp["printed"], lp["errors"]))

    # stripper self-test, asserted directly
    code, st = strip_comments(
        "/- a /- b sorry -/ c axiom -/\n"
        "-- sorry\ndef k : Nat := 1 -- tail sorry\n"
        'def s : String := "-- not a comment"\n'
        "def c : Char := '-'\ntheorem t : True := trivial\n")
    add("neg", "neg_stripper_exact",
        "sorry" not in code and "axiom" not in code and "not a comment" not in code
        and "\ndef k : Nat := 1" in code and "theorem t : True := trivial" in code
        and st["block"] == 1 and st["line"] == 2 and st["string"] == 1
        and st["char"] == 1,
        "stats=%s" % dict(st))

    # ---------------- REAL-FILE controls ------------------------------- #
    for nm, path, want_targets in [
            ("A297CutFreeDensityThreePoints",
             "scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean", 11),
            ("BP144TurnAnglePopcountIdentity",
             "scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean", 15),
            ("S103SurvivorPopcountParity",
             "scratch-codex/persist-b/S103SurvivorPopcountParity.lean", 14),
            ("S104TraceDriftConcatSplit",
             "scratch-codex/persist-b/S104TraceDriftConcatSplit.lean", 39),
            ("Round140RankUsedFiniteWindowGate",
             "scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean", 12)]:
        p = os.path.join(REPO, path)
        if not os.path.exists(p):
            add("neg", "neg_real_%s" % nm, False, "MISSING %s" % path)
            continue
        sc = scan_source(p)
        add("neg", "neg_real_%s" % nm,
            not sc["hits"] and not sc["def_prop"] and sc["targets"] == want_targets,
            "hits=%s def:Prop=%s targets=%d want=%d"
            % (sorted(sc["hits"]),
               [d["name"] for d in sc["def_prop"]], sc["targets"], want_targets))

    # ---------------- the fixed regression cases ----------------------- #
    for reg in REGRESSION:
        p = os.path.join(REPO, reg["path"])
        if not os.path.exists(p):
            add("reg", "reg_%s" % reg["name"], False, "MISSING %s" % reg["path"])
            continue
        sc = scan_source(p)
        got = [(d["name"], d["line"], d["type_text"]) for d in sc["def_prop"]]
        hit = [g for g in got if g[0] == reg["name"]]
        ok = bool(hit) and hit[0][1] == reg["line"] and hit[0][2] == "Prop"
        add("reg", "reg_%s_%s" % (reg["form"], reg["name"]), ok,
            "found=%r expected=(%s, line %d, type Prop) all_defprop=%s"
            % (hit, reg["name"], reg["line"], [g[0] for g in got]))

    # manifest paths must exist and must not be pattern-completed names
    for nm, path in MANIFEST:
        p = os.path.join(REPO, path)
        add("reg", "reg_manifest_path_exists_%s" % nm, os.path.exists(p), path)

    shutil.rmtree(tmp, ignore_errors=True)

    # ---------------- report ------------------------------------------- #
    for kind in ("pos", "neg", "reg"):
        sub = [c for c in cases if c[0] == kind]
        ok = sum(1 for c in sub if c[2])
        print("SELFTEST_%s=%d/%d" % (kind.upper(), ok, len(sub)))
    for kind, name, ok, detail in cases:
        print("SELFTEST_CASE %-4s %-46s %s  %s"
              % (kind, name, "PASS" if ok else "FAIL", detail))
    pos = [c for c in cases if c[0] == "pos"]
    neg = [c for c in cases if c[0] == "neg"]
    reg = [c for c in cases if c[0] == "reg"]
    total = len(cases)
    good = sum(1 for c in cases if c[2])
    print("SELFTEST_POS=%d/%d SELFTEST_NEG=%d/%d SELFTEST_REG=%d/%d"
          % (sum(1 for c in pos if c[2]), len(pos),
             sum(1 for c in neg if c[2]), len(neg),
             sum(1 for c in reg if c[2]), len(reg)))
    print("SELFTEST_PASS=%d/%d" % (good, total))
    ok_all = (good == total and len(pos) >= 6 and len(neg) >= 6 and len(reg) >= 2)
    print("SELFTEST=%s" % ("OK" if ok_all else "FAILED"))
    return ok_all


# --------------------------------------------------------------------------- #
# 9. --all
# --------------------------------------------------------------------------- #
def run_all(archive, manifest):
    names = [n for n, _p in manifest]
    print("=" * 78)
    print("GATE_ROUND31 AUDIT OF round-30 ARCHIVE (read-only, no Lean run)")
    print("REPO=%s" % REPO)
    print("ARCHIVE=%s" % rel(archive))
    print("MODULES=%d" % len(manifest))
    print("NOTE: EXIT is transcribed from each module's .summary. This tool")
    print("      does not compile, so EXIT is DECLARED, not observed.")
    print("=" * 78)

    entries = classify_archive(archive, set(names))
    misfiled = [e for e in entries if e["kind"] == "MISFILED_RECORD"]
    print("ARCHIVE_ENTRIES=%d MISFILED=%d (use --fix-move to relocate)"
          % (len(entries), len(misfiled)))
    for e in misfiled:
        print("  MISFILED_RECORD %s" % e["name"])

    audits = []
    for nm, path in manifest:
        a = audit_module(nm, path, archive)
        audits.append(a)
        print_module(a)

    part = dict(all_pass=0, partial=0, rejected=0, failed=0)
    for a in audits:
        if a["verdict"] == "PASS":
            part["all_pass"] += 1
        elif a["verdict"] == "PASS_PARTIAL":
            part["partial"] += 1
        elif a["verdict"] == "REJECTED":
            part["rejected"] += 1
        else:
            part["failed"] += 1
    print("-" * 78)
    print("MODULE_VERDICT_TABLE")
    for a in audits:
        print("  %-34s %-14s printed=%d/%s sorryAx=%d defProp=%d "
              "inhabited_witness=%d(axiom_free=%d)"
              % (a["name"], a["verdict"], a["printed"],
                 a["targets"], a["log"]["sorryax"],
                 len(a["scan"]["def_prop"]) if a["scan"] else -1,
                 len(a["witnesses"]), a["witnesses_axiom_free"]))
    print("AGGREGATE_PARTITION: all_pass=%d partial=%d rejected=%d failed=%d "
          "missing=0" % (part["all_pass"], part["partial"],
                         part["rejected"], part["failed"]))
    if not audits:
        worst = 3
    else:
        worst = max(SEV[a["verdict"]] for a in audits)
    agg = AGG_NAME[worst]
    print("ALL_PASS=%d/%d" % (part["all_pass"], len(manifest)))
    print("GATE_VERDICT=%s" % agg)

    # ---- input snapshot: every number above is pinned to these bytes ---- #
    inputs = []
    for a in audits:
        src = a["src_rel"] if os.path.isabs(a["src_rel"]) \
            else os.path.join(REPO, a["src_rel"])
        for p in (src, os.path.join(archive, a["name"] + ".lean.log"),
                  os.path.join(archive, a["name"] + ".summary"),
                  os.path.join(archive, a["name"] + ".lane.summary")):
            if os.path.exists(p):
                inputs.append((rel(p), md5_file(p)))
    inputs.sort()
    print("INPUT_SNAPSHOT (%d files consulted; re-verify with md5sum):" % len(inputs))
    for p, h in inputs:
        print("  %s  %s" % (h, p))
    idx = md5_bytes("".join("%s %s\n" % (h, p) for p, h in inputs).encode())
    print("INPUT_SNAPSHOT_MD5=%s" % idx)
    print("NOTE: this archive is written to by other lanes while this audit "
          "runs; the snapshot digest above is the authority for the numbers "
          "printed in this run.")
    print("SCOPE: this is a byte-level audit of a gate RECORD. It did not "
          "compile anything and does not claim any theorem is true.")
    return agg, part, audits


# --------------------------------------------------------------------------- #
# 10. main
# --------------------------------------------------------------------------- #
def parse_manifest_arg(spec):
    out = []
    for item in spec.split(","):
        item = item.strip()
        if not item:
            continue
        if "=" in item:
            nm, p = item.split("=", 1)
        else:
            p = item
            nm = os.path.basename(p)
            if nm.endswith(".lean"):
                nm = nm[:-5]
        out.append((nm.strip(), p.strip()))
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="round-31 F8: independently recomputable audit of the "
                    "round-30 gate archive")
    ap.add_argument("--all", action="store_true", help="audit every manifest module")
    ap.add_argument("--self-test", "--selftest", dest="self_test",
                    action="store_true", help="run the self-test controls")
    ap.add_argument("--fix-move", action="store_true",
                    help="relocate out-of-manifest records into _misfiled/ "
                         "(idempotent; a second run must move 0)")
    ap.add_argument("--dry-run", action="store_true",
                    help="with --fix-move: report, move nothing")
    ap.add_argument("--archive", default=os.path.join(REPO, ARCHIVE_REL))
    ap.add_argument("--manifest", default=None,
                    help="override manifest: 'Name=path.lean,Name2=path2.lean'")
    ap.add_argument("--min-age", type=float, default=120.0,
                    help="with --fix-move: never move a file modified less than "
                         "this many seconds ago (default 120; 0 disables)")
    ap.add_argument("--scan", default=None, help="scan one source file")
    ap.add_argument("--strip", default=None, help="print the comment-stripped source")
    ap.add_argument("--module", default=None, help="audit one module by name")
    args = ap.parse_args(argv)

    archive = args.archive if os.path.isabs(args.archive) \
        else os.path.join(REPO, args.archive)
    manifest = parse_manifest_arg(args.manifest) if args.manifest else MANIFEST
    names = {n for n, _ in manifest}
    rc = 0

    if args.strip:
        p = args.strip if os.path.isabs(args.strip) else os.path.join(REPO, args.strip)
        code, st = strip_comments(read_text(p))
        print(code)
        print("STRIP_STATS %s" % dict(st), file=sys.stderr)
        return 0

    if args.scan:
        p = args.scan if os.path.isabs(args.scan) else os.path.join(REPO, args.scan)
        sc = scan_source(p)
        print("SCAN %s" % rel(p))
        print("  md5=%s lines=%d targets=%d targets_any=%d decls=%d"
              % (sc["md5"], sc["n_lines"], sc["targets"],
                 sc["targets_any"], sc["decls"]))
        print("  strip=%s" % dict(sc["strip"]))
        for k, v in sorted(sc["hits"].items()):
            for line, txt in v:
                print("  HIT %-18s line %-5d %s" % (k, line, txt))
        if not sc["hits"]:
            print("  HIT none")
        for d in sc["def_prop"]:
            print("  DEF_PROP %s line %d type=%r parameterised=%s"
                  % (d["name"], d["line"], d["type_text"],
                     bool(re.search(r"[(\[{]", d["head"].split(d["name"], 1)[-1]))))
        print("  DEF_PROP_COUNT=%d" % len(sc["def_prop"]))
        return 0

    if args.module:
        hits = [m for m in manifest if m[0] == args.module]
        if not hits:
            print("unknown module %r" % args.module, file=sys.stderr)
            return 2
        for nm, path in hits:
            print_module(audit_module(nm, path, archive))
        return 0

    if args.fix_move:
        res = fix_move(archive, names, dry_run=args.dry_run, min_age=args.min_age)
        print_fix_move(res, archive, args.dry_run)
        print("MIN_AGE=%.0fs" % args.min_age)
        return 0

    selftest_ok = None
    if args.self_test:
        selftest_ok = selftest()
        if not selftest_ok:
            rc = 1

    if args.all:
        agg, part, audits = run_all(archive, manifest)
        if agg != "ALL_PASS":
            rc = 1
    elif not args.self_test:
        ap.print_help()
        return 2

    return rc


if __name__ == "__main__":
    sys.exit(main())
