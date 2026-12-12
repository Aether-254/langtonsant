#!/usr/bin/env python3
"""audit_round26.py -- lane F9 (round 26): mechanical mechanism audit of the
round-25 modules.

The four round-24/25 checks that were being done by hand, mechanised:

  (1) PRINT COVERAGE   -- `theorem`/`lemma` declarations vs distinct
      `#print axioms` targets, after comment/string stripping.
  (2) DEF-AS-RESULT    -- every `def ... : Prop` / `def ... : Nat` (and
      Prop/Nat-valued function types), with the evidence for whether it is
      being *used as a result* (printed, in a theorem's conclusion, claimed
      in a docstring) or is merely an accounting abbreviation.
  (3) FORBIDDEN TOKENS -- `sorry`, `axiom`, `opaque`, `native_decide`,
      `implemented_by`, `unsafe`, `Lean.ofReduceBool` in *real source*, with
      the prose-only mentions reported separately.
  (4) MD5 DRIFT        -- `md5_before=` from the gate `.summary` files in
      `research/gate-logs-2026-12-09-round{24,25,26}/` vs the current
      `md5sum` of the module.
  (5) SCHEMA INFLATION -- HEURISTIC only (labelled as such everywhere): a
      theorem that declares a hypothesis and never uses it, including the two
      ways that hides (`clear h` and `intro ... h`).

WHY THIS IS A NEW SCRIPT AND NOT A FLAG ON audit_print_coverage.py
------------------------------------------------------------------
`audit_print_coverage.py` (round 25) classifies proof *bodies*.  This one
audits *mechanism*: coverage, result-substitution, git-level immutability and
hypothesis consumption.  It shares the design decisions that matter (offset
preserving comment stripping, no Lean invocation) but not the body classifier.

THE TWO PARSE BUGS THIS FILE EXISTS TO NOT REPEAT (audit F15, CAMPAIGN_STATE
FP.5, which produced 69 phantom dangling `#print axioms` targets)
------------------------------------------------------------------
F15 bug 1: `[ \\t]*$` anchors under `re.MULTILINE` fail on CRLF sources, because
           the line ends with `\\r`.  Fix here: the raw text is never mutated
           in place -- `\\r` is replaced by a *space* (same byte offset, same
           line count) before any regex sees it, and the CR count is reported
           per file.  `text.replace("\\r", " ")` is offset-preserving; deleting
           or normalising to `\\n` is not.
F15 bug 2: `end NAME` was unwound by "pop one frame", so a namespaced `end`
           against a `section` frame corrupted every later qualification.
           Fix here: `end NAME` pops frames until it pops a frame whose last
           dotted component equals NAME; if no frame matches, the `end` is
           recorded as an *error* (reported, never silently swallowed).
Also guarded: a `#print axioms` word inside a docstring, a nested `/- -/`, a
string literal, or a `--` comment never counts (all of those blanked first),
and duplicate directives are counted once (`printed`, not `print-directives`).

DEFINITIONS (so no row is ambiguous)
------------------------------------
printed        = a `#print axioms <name>` whose target resolves to the decl.
duplicates     = additional directives for an already-printed target; reported
                 separately because a naive `grep -c '#print axioms'` counts
                 them (Round135 has a whole duplicated block: 28 raw -> 14).
coverage       = printed theorem/lemma / all theorem/lemma, and (for fairness
                 with a lane that only prints public decls) the public-only
                 ratio printed/public.  Both are printed; neither is "the"
                 number.
def-as-result  = `def`/`abbrev` whose result type is Prop or Nat (including
                 `... -> Prop` / `... -> Nat`), bucketed by evidence:
                   printed            -- a gate line exists for the *def*
                   conclusion-head    -- the def's name is the head of some
                                         theorem's conclusion of its own type
                   in-statement       -- the name occurs in a theorem's type
                   docstring-claim    -- the name occurs in comment prose that
                                         also carries a result word
                   unused             -- none of the above
                 `printed` and `conclusion-head` are the two "used as a result"
                 signals; `in-statement` alone is an abbreviation being unfolded
                 and is *not* counted as a result substitution.

WHAT THIS TOOL CANNOT SEE (please read before quoting a number)
--------------------------------------------------------------
* It does not run Lean, does not read `.olean`, does not check `Decidable`
  instances, and cannot evaluate a goal.  `hypothesis-unused` is text level:
  a hypothesis consumed by `omega`/`simp_all`/`assumption` without being named
  is still "unused" by this token test (the finding is labelled heuristic and
  the affected proofs are marked `implicit-consumer` so the Lead can look).
* `def` bodies written equation-style (`| .east => ...`) are recognised as
  declarations but not classified.
* Local `def`s inside a `where` block would be counted as top level; none of
  the seven round-25 modules has one (reported as `nested_suspects` if the
  heuristic misses).
* md5 drift is only as good as the `.summary` files present: a file that was
  never gated has no `md5_before`, which is reported as `no-gate-record`,
  NOT as "match".

USAGE
-----
    python3 scripts/audit_round26.py --self-test     # 43 assertions, exit 2 on failure
    python3 scripts/audit_round26.py                # the round-25 seven + table
    python3 scripts/audit_round26.py --quiet        # table only
    python3 scripts/audit_round26.py --json         # machine readable (keys sorted)
    python3 scripts/audit_round26.py A.lean --json  # any file(s)
    python3 scripts/audit_round26.py --crlf-census [DIR ...]
                                                    # count CRLF `.lean` sources
    python3 scripts/audit_round26.py --crlf-control # live CRLF parse control
    python3 scripts/audit_round26.py --gate-dirs DIR ...
                                                    # summary dirs (default round24/25/26)

Exit codes: 0 ok, 1 no file argument, 2 self-test failure, 3 missing input.
Stdlib only; deterministic for a given set of inputs; always exits 2 rather than
report a number it cannot stand behind.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys

VERSION = "1.0"

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# The seven round-25 modules this lane audits (lane F9, round 26 brief).
ROUND25_MODULES = [
    "scratch-codex/persist-b/S87PrunedEnvelopeKernelNoWords.lean",
    "scratch-codex/persist-b/S88SeamUnconditionalAttemptA.lean",
    "scratch-codex/persist-b/S89SeamCountingAttemptB.lean",
    "scratch-codex/persist-bprime/B147MidpointRefutationFamily.lean",
    "scratch-codex/persist-a-width/A292WidthEightCutClassification.lean",
    "scratch-codex/persist-c/Round135RankUsedFiniteBound.lean",
    "scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean",
]

GATE_DIRS = [
    "research/gate-logs-2026-12-09-round24",
    "research/gate-logs-2026-12-09-round25",
    "research/gate-logs-2026-12-09-round26",
]


# ==========================================================================
# 1. comment / string stripping  (offset preserving, mode tracked)
# ==========================================================================

def strip_source(text: str):
    """Blank comments and string/char literals, preserving offsets and newlines.

    Returns (code, kinds) where kinds[i] is one of
        'code' | 'comment' | 'string' | 'char' | 'ws'
    so the same pass can serve both the code scan and the prose scan.
    Handles nested `/- -/` (which covers `/-!` and `/--`), `--` line comments,
    double quoted strings with backslash escapes, and char literals `'a'`.
    """
    n = len(text)
    code = list(text)
    kinds = ["code"] * n

    def mark(i: int, kind: str, blank: bool = True) -> None:
        kinds[i] = kind
        if blank and text[i] != "\n":
            code[i] = " "

    i = 0
    while i < n:
        if kinds[i] == "comment":          # inside an open block comment
            pass
        if text.startswith("/-", i):
            depth = 1
            mark(i, "comment"); mark(i + 1, "comment")
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    mark(i, "comment"); mark(i + 1, "comment")
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    mark(i, "comment"); mark(i + 1, "comment")
                    i += 2
                else:
                    mark(i, "comment")
                    i += 1
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                mark(i, "comment")
                i += 1
            continue
        ch = text[i]
        if ch == '"':
            mark(i, "string")
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    mark(i, "string"); mark(i + 1, "string")
                    i += 2
                    continue
                if text[i] == '"':
                    mark(i, "string")
                    i += 1
                    break
                mark(i, "string")
                i += 1
            continue
        if ch == "'" and _is_char_literal(text, i):
            end = _char_literal_end(text, i)
            for k in range(i, end + 1):
                mark(k, "char")
            i = end + 1
            continue
        i += 1
    return "".join(code), kinds


def _is_char_literal(text: str, i: int) -> bool:
    """`'a'` / `'\\n'` but not the identifier prime in `w'` or `x'`."""
    if i > 0 and (text[i - 1].isalnum() or text[i - 1] in "_'"):
        return False
    j = i + 1
    if j >= len(text):
        return False
    if text[j] == "\\":
        j += 2
        while j < len(text) and text[j].isalpha():
            j += 1
    else:
        j += 1
    return j < len(text) and text[j] == "'"


def _char_literal_end(text: str, i: int) -> int:
    j = i + 1
    if j < len(text) and text[j] == "\\":
        j += 2
        while j < len(text) and text[j].isalpha():
            j += 1
    else:
        j += 1
    return min(j, len(text) - 1)


def prose_of(text: str, kinds) -> str:
    """comment/string/char-only text (same offsets), for the prose scan."""
    return "".join(text[i] if kinds[i] in ("comment", "string", "char") else
                   ("\n" if text[i] == "\n" else " ") for i in range(len(text)))


# ==========================================================================
# 2. offsets -> line numbers
# ==========================================================================

class LineIndex:
    def __init__(self, text: str) -> None:
        self.starts = [0]
        for i, ch in enumerate(text):
            if ch == "\n":
                self.starts.append(i + 1)

    def line_of(self, off: int) -> int:
        lo, hi = 0, len(self.starts)
        while lo < hi:
            mid = (lo + hi) // 2
            if self.starts[mid] <= off:
                lo = mid + 1
            else:
                hi = mid
        return lo


# ==========================================================================
# 3. tokens
# ==========================================================================

_ID = r"[^\W\d][\w'!?]*"
WORD_RE = re.compile(_ID + r"|\d[\w.]*|[^\s\w]")

FORBIDDEN = {
    "sorry": "sorry-term",
    "sorryAx": "sorry-term",
    "admit": "sorry-term",
    "axiom": "axiom-decl",
    "opaque": "opaque-decl",
    "native_decide": "native-decide",
    "implemented_by": "implemented-by",
    "unsafe": "unsafe",
}
_OF_REDUCE_BOOL = re.compile(r"\bLean\s*\.\s*ofReduceBool\b")

# Words that make a comment "a claim that something was proved".
CLAIM_WORDS = ("prove", "proved", "proves", "PROVED", "closed", "★",
               "deliver", "establish", "axiom-free", "Axiom-free", "AF ")
# ... unless the same comment block also says it is open.  A `def ... : Prop`
# documented as "**OPEN.** ... never asserted" is the *opposite* of a result
# substitution, and must not be scored as one.
OPEN_WORDS = ("not proved", "unproved", "remains open", "never asserted",
              "stays open", "is open")   # matched against lowercased comment text


def scan_forbidden(code: str, idx: LineIndex) -> list:
    hits = []
    for m in WORD_RE.finditer(code):
        tok = m.group(0)
        kind = FORBIDDEN.get(tok)
        if kind is None:
            continue
        ln = idx.line_of(m.start())
        hits.append({"token": tok, "kind": kind, "line": ln})
    for m in _OF_REDUCE_BOOL.finditer(code):
        hits.append({"token": "Lean.ofReduceBool", "kind": "of-reduce-bool",
                     "line": idx.line_of(m.start())})
    hits.sort(key=lambda h: (h["line"], h["token"]))
    return hits


# ==========================================================================
# 4. namespace frames  (F15 bug 2: `end NAME` must match the name)
# ==========================================================================

NS_RE = re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?namespace[ \t]+([\w'!?.«»]+)")
SEC_RE = re.compile(r"(?m)^[ \t]*(?:noncomputable[ \t]+)?section(?:[ \t]+([\w'!?.«»]+))?[ \t]*$")
END_RE = re.compile(r"(?m)^[ \t]*end(?:[ \t]+([\w'!?.«»]+))?[ \t]*$")


def namespace_frames(code: str) -> tuple:
    """([(offset, prefix)], [error strings]) with name-matched `end` unwinding."""
    events = []
    for m in NS_RE.finditer(code):
        events.append((m.start(), "ns", m.group(1).strip("«»")))
    for m in SEC_RE.finditer(code):
        events.append((m.start(), "sec", (m.group(1) or "").strip("«»")))
    for m in END_RE.finditer(code):
        events.append((m.start(), "end", (m.group(1) or "").strip("«»")))
    events.sort(key=lambda e: e[0])

    # A frame is (label, is_namespace).  A `section NAME` frame must NOT
    # contribute to the namespace prefix (Lean section names are not part of a
    # declaration's name) but `end NAME` must still be able to match it.
    frames = []
    frames_at = []
    errors = []
    for off, kind, label in events:
        if kind == "ns":
            frames.append((label, True))
        elif kind == "sec":
            frames.append((label, False))
        else:
            if not frames:
                errors.append("`end %s` with an empty frame stack" % label)
            elif not label:
                frames.pop()
            else:
                want = label.split(".")[-1]
                hit = None
                for k in range(len(frames) - 1, -1, -1):
                    lab = frames[k][0]
                    if lab and lab.split(".")[-1] == want:
                        hit = k
                        break
                if hit is None:
                    errors.append("`end %s`: no matching open frame" % label)
                    frames.pop()          # still unwind one, but say so
                else:
                    del frames[hit:]
        frames_at.append((off, ".".join(lab for lab, is_ns in frames if is_ns and lab)))
    return frames_at, errors


def prefix_at(frames: list, off: int) -> str:
    lo, hi = 0, len(frames)
    res = ""
    while lo < hi:
        mid = (lo + hi) // 2
        if frames[mid][0] <= off:
            res = frames[mid][1]
            lo = mid + 1
        else:
            hi = mid
    return res


# ==========================================================================
# 5. declarations
# ==========================================================================

DECL_KINDS = ("theorem", "lemma", "def", "abbrev", "instance", "structure",
              "inductive", "class", "example", "axiom", "opaque", "mutual")

_MODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)[ \t]+)*"
_ATTR = r"(?:@\[[^\]\n]*\][ \t]*)?"

DECL_RE = re.compile(
    r"(?m)^[ \t]*" + _ATTR + r"(" + _MODS + r")(" + "|".join(DECL_KINDS) + r")\b(.*)$")

CMD_START_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[|#|end\b|namespace\b|section\b|open\b|attribute\b"
    r"|set_option\b|variable\b|universe\b|import\b|deriving\b|export\b"
    r"|" + "|".join(DECL_KINDS) + r"\b)")

PRINT_RE = re.compile(r"(?m)^[ \t]*#print[ \t]+axioms[ \t]+(\S+)[ \t]*$")

NAME_RE = re.compile(r"[ \t]*(«[^»]*»|[^\W\d][\w'!?.]*)")


def _collapse(s: str) -> str:
    return " ".join(s.split())


def split_decl(block: str):
    """(type_text, body_text, colon_offset) for one declaration block."""
    depth = 0
    colon = None
    body_at = None
    n = len(block)
    i = 0
    while i < n:
        ch = block[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if block.startswith(":=", i):
                body_at = i
                break
            if ch == ":" and colon is None:
                colon = i
        i += 1
    if body_at is None:
        m = re.search(r"(?m)^[ \t]*\|", block)
        if m:
            body_at = m.start()
        else:
            m = re.search(r"\bwhere[ \t]*$", block)
            if m:
                body_at = m.start()
    type_text = block[colon + 1:body_at] if colon is not None else ""
    body_text = block[body_at:] if body_at is not None else ""
    if body_text.startswith(":="):
        body_text = body_text[2:]
    return _collapse(type_text), _collapse(body_text), colon


def parse_decls(code: str, idx: LineIndex) -> list:
    frames, ns_errors = namespace_frames(code)
    decls = []
    for m in DECL_RE.finditer(code):
        mods = m.group(1) or ""
        kind = m.group(2)
        start = m.start()
        nxt = CMD_START_RE.search(code, m.end())
        end = nxt.start() if nxt else len(code)
        block = code[start:end]
        nm = NAME_RE.match(m.group(3) or "")
        name = nm.group(1).strip("«»") if (nm and kind != "example") else None
        prefix = prefix_at(frames, start)
        if name is None:
            qualified = "<%s@L%d>" % (kind, idx.line_of(start))
            short = qualified
        else:
            qualified = (prefix + "." + name) if prefix else name
            short = name
        type_text, body_text, colon = split_decl(block)
        # uncollapsed body, so line-anchored tactics (`clear h`, `intro ...`)
        # are still visible to the inflation heuristic
        body_raw = block[colon + 1:] if colon is not None else block
        eq = body_raw.find(":=")
        body_raw = body_raw[eq + 2:] if eq >= 0 else body_raw
        decls.append({
            "kind": kind,
            "name": name,
            "short": short,
            "qualified": qualified,
            "namespace": prefix,
            "private": "private" in mods.split(),
            "line": idx.line_of(start),
            "type": type_text,
            "body": body_text,
            "_body_raw": body_raw,
            "_block": block,
            "_colon": colon,
        })
    return decls, ns_errors


def parse_prints(code: str, idx: LineIndex) -> list:
    out = []
    for m in PRINT_RE.finditer(code):
        out.append({"target": m.group(1).strip(), "line": idx.line_of(m.start())})
    return out


# ==========================================================================
# 6. join print targets to declarations
# ==========================================================================

def join_prints(prints: list, decls: list) -> list:
    by_qual, by_short = {}, {}
    for d in decls:
        by_qual.setdefault(d["qualified"], []).append(d)
        by_short.setdefault(d["short"], []).append(d)
    joined = []
    seen = set()
    for p in prints:
        t = p["target"]
        rec = {"target": t, "line": p["line"], "match": "UNRESOLVED",
               "decl_kind": None, "decl_qualified": None, "duplicate": t in seen}
        seen.add(t)
        cand = by_qual.get(t)
        if cand:
            rec["match"] = "exact" if len(cand) == 1 else "ambiguous"
            d = cand[0]
        else:
            short = t.split(".")[-1]
            cand = by_short.get(t) or by_short.get(short)
            if cand:
                rec["match"] = "bare-name" if t in by_short else "suffix"
                if len(cand) > 1:
                    rec["match"] = "ambiguous"
                d = cand[0]
            else:
                d = None
        if d is not None:
            rec["decl_kind"] = d["kind"]
            rec["decl_qualified"] = d["qualified"]
            rec["decl_line"] = d["line"]
        joined.append(rec)
    return joined


# ==========================================================================
# 7. def-as-result classification
# ==========================================================================

ARROW = "→"


def result_type_category(type_text: str) -> str:
    t = _collapse(type_text)
    if t == "Prop":
        return "Prop"
    if t == "Nat":
        return "Nat"
    if re.search(r"(?:→|->)\s*Prop$", t):
        return "Prop-valued function"
    if re.search(r"(?:→|->)\s*Nat$", t):
        return "Nat-valued function"
    return "other"


def _top_level_conclusion(type_text: str) -> str:
    """The last top-level `->`/`→` segment of a stated type, else the whole."""
    t = _collapse(type_text)
    depth = 0
    last = -1
    i = 0
    while i < len(t):
        ch = t[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if t.startswith("→", i) or t.startswith("->", i):
                last = i
                i += 1 if t[i] == "→" else 1
        i += 1
    return t[last + 1:].strip() if last >= 0 else t


def classify_defs(decls: list, prints_joined: list) -> list:
    printed_quals = {r["decl_qualified"] for r in prints_joined if r["decl_qualified"]}
    thms = [d for d in decls if d["kind"] in ("theorem", "lemma")]
    thm_types = [(d, d["type"], _top_level_conclusion(d["type"])) for d in thms]

    out = []
    for d in decls:
        if d["kind"] not in ("def", "abbrev"):
            continue
        cat = result_type_category(d["type"])
        if cat == "other":
            continue
        tok = re.compile(r"(?<![\w.'])" + re.escape(d["short"]) + r"(?![\w'])")
        evidence = []
        printed = d["qualified"] in printed_quals
        if printed:
            evidence.append("printed")
        cons = []
        instmt = []
        for t, ttype, concl in thm_types:
            if tok.search(concl):
                cons.append("%s:%d" % (t["short"], t["line"]))
            elif tok.search(ttype):
                instmt.append("%s:%d" % (t["short"], t["line"]))
        if cons:
            evidence.append("conclusion-head")
        if instmt:
            evidence.append("in-statement")
        out.append({
            "line": d["line"],
            "name": d["short"],
            "qualified": d["qualified"],
            "kind": d["kind"],
            "result_type": d["type"],
            "result_category": cat,
            "body_head": _collapse(d["body"])[:72],
            "printed": printed,
            "in_conclusion_of": cons[:6],
            "in_statement_of": instmt[:6],
            "evidence": evidence,
            # Only a Prop-valued definition can stand in for a theorem: a
            # theorem's type must be a Prop, so `def x : Nat` (or `Nat`-valued
            # function) can never be a conclusion -- it can only be *printed*,
            # which is the one way a Nat def gets to look like a result.
            "used_as_result": bool(printed or
                                   (cat.startswith("Prop") and cons)),
        })
    return out


def docstring_claims(raw: str, names: list) -> dict:
    """Which of `names` occur in a comment block that also makes a claim.

    `raw` is the original text; comment blocks are located here (not in the
    stripped copy) so the prose can be quoted.  Heuristic, reported as such.
    """
    blocks = []
    n = len(raw)
    i = 0
    while i < n:
        if raw.startswith("/-", i):
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if raw.startswith("/-", j):
                    depth += 1
                    j += 2
                elif raw.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            blocks.append((i, j, raw[i:j]))
            i = j
        elif raw.startswith("--", i):
            j = raw.find("\n", i)
            j = n if j < 0 else j
            blocks.append((i, j, raw[i:j]))
            i = j
        else:
            i += 1
    res = {}
    for nm in names:
        tok = re.compile(r"(?<![\w.'])" + re.escape(nm) + r"(?![\w'])")
        hits = []
        for start, end, blob in blocks:
            if not tok.search(blob):
                continue
            marks = sorted({w.strip() for w in CLAIM_WORDS if w in blob})
            if not marks:
                continue
            low = blob.lower()
            open_flag = sorted({w for w in OPEN_WORDS if w in low})
            # a bare "open" is too weak a signal ("the open marker", "opened"),
            # so only the emphatic shapes count
            if re.search(r"\*\*open\*\*|\(open\)|\bopen[.:]|\bopen (statement|item|"
                         r"tier|obligation|obligations)|^open\b|\bopen\b *$",
                         low, re.M):
                open_flag.append("open")
            first = blob.find(nm)
            snippet = _collapse(blob[max(0, first - 90):first + 90])
            hits.append({"claim_words": marks, "open_words": open_flag,
                         "snippet": snippet})
        if hits:
            res[nm] = hits[:3]
    return res


# ==========================================================================
# 8. schema inflation heuristic
# ==========================================================================

CLEAR_RE = re.compile(r"(?m)^[ \t]*clear[ \t]+([^\n]*)$")
INTRO_RE = re.compile(r"(?m)^[ \t]*(?:intro|rintro|intros)\b([^\n]*)$")
IMPLICIT_CONSUMERS = ("assumption", "simp_all", "omega", "tauto", "aesop",
                      "contradiction", "exact?", "linarith", "nlinarith", "polyrith")


def _top_level_brackets(s: str) -> list:
    """(start, end, inner) for every top-level balanced bracket group in `s`.

    A single regex cannot do this: a binder type routinely contains its own
    parentheses (`(h1 : 4 * t - 1 ≤ L - 1 * (8 * t - 1))`), and any flat
    bracket pattern then silently drops the binder instead of matching it.
    Dropping a binder is exactly how an "unused hypothesis" audit misses
    the unused hypotheses, so this is scanned by depth.
    """
    out = []
    i = 0
    n = len(s)
    while i < n:
        ch = s[i]
        if ch not in "([{":
            i += 1
            continue
        close = {"(": ")", "[": "]", "{": "}"}[ch]
        depth = 0
        j = i
        while j < n:
            if s[j] in "([{":
                depth += 1
            elif s[j] in ")]}":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        if j >= n:
            break
        out.append((i, j, s[i + 1:j]))
        i = j + 1
    return out


def _split_at_top_colon(inner: str):
    depth = 0
    for k, ch in enumerate(inner):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            # `:=\` is not a binder colon; Lean binders never contain one, but
            # guard anyway
            if inner[k:k + 2] == ":=":
                return None
            return inner[:k], inner[k + 1:]
    return None


def statement_binders(pre_colon: str) -> list:
    """[(name, type_text)] for every binder name before the statement colon."""
    out = []
    for _s, _e, inner in _top_level_brackets(pre_colon):
        parts = _split_at_top_colon(inner)
        if parts is None:
            continue
        lhs, ty = parts
        for tok in re.findall(_ID, lhs):
            out.append((tok, _collapse(ty)))
    return out


def looks_prop(ty: str) -> bool:
    """Cheap syntactic Prop test, used only to label a binder a hypothesis."""
    if not ty:
        return False
    if ty in ("True", "False", "Prop"):
        return True
    if re.search(r"[=≠≤<>∧∨¬↔]", ty):
        return True
    if ty.startswith(("∀", "∃")):
        return True
    if re.search(r"\b(Exists|And|Or|Not|Iff)\b", ty):
        return True
    return False


def _is_hypothesis(name: str, ty: str) -> bool:
    return bool(re.match(r"^_?h", name)) or looks_prop(ty)


def body_tokens(body: str) -> list:
    return re.findall(_ID, body)


def inflation_findings(d: dict) -> list:
    """HEURISTIC: declared hypotheses the proof never uses.

    A binder counts as used if its name occurs in the body, in the stated
    conclusion, or (transitively) in the type of a hypothesis the body does use
    -- `{m : Nat} (hm : 0 < m)` uses `m` through `hm`.  What is left over is
    reported, never judged: `omega`/`simp_all`/`assumption` can consume a
    hypothesis without naming it, and that case is marked `implicit-consumer`.
    """
    block = d["_block"]
    colon = d["_colon"]
    if colon is None:
        return []
    binders = statement_binders(block[:colon])
    if not binders:
        return []
    body = d["_body_raw"]
    toks = body_tokens(body)
    tokset = set(toks)

    live = set(re.findall(_ID, d["type"]))       # used in the stated goal
    changed = True
    while changed:                                # transitive closure
        changed = False
        for nm, ty in binders:
            if nm in tokset or nm in live:
                for t in re.findall(_ID, ty):
                    if t not in live:
                        live.add(t)
                        changed = True

    implicit = [w for w in IMPLICIT_CONSUMERS if w in tokset]
    clear_tokens = []
    for m in CLEAR_RE.finditer(body):
        clear_tokens.extend(re.findall(_ID, m.group(1)))
    intro_tokens = []
    for m in INTRO_RE.finditer(body):
        intro_tokens.extend(re.findall(_ID, m.group(1)))

    def occurrences(name: str) -> tuple:
        total = sum(1 for t in toks if t == name)
        cl = sum(1 for t in clear_tokens if t == name)
        it = sum(1 for t in intro_tokens if t == name)
        return total, cl, it

    out = []
    for nm, ty in binders:
        if nm == "_":
            continue
        total, cl, it = occurrences(nm)
        real_use = total - cl - it
        if real_use > 0 or nm in live:
            continue
        if cl > 0:
            # `clear h` on a hypothesis that is never otherwise named.  If the
            # clear comes *before* any hypothesis-consuming tactic, the proof is
            # saying in so many words that it does not need `h` (strong).  If it
            # comes after `omega`/`simp_all`, the hypothesis was almost
            # certainly consumed implicitly and merely tidied away (weak).
            first_clear = None
            for mm in CLEAR_RE.finditer(body):
                if nm in re.findall(_ID, mm.group(1)):
                    first_clear = mm.start()
                    break
            first_consumer = None
            for w in implicit:
                k = body.find(w)
                if k >= 0 and (first_consumer is None or k < first_consumer):
                    first_consumer = k
            strong = first_consumer is None or (first_clear is not None
                                                and first_clear < first_consumer)
            out.append({"name": nm, "kind": "hypothesis-cleared",
                        "binder_type": ty,
                        "severity": "explicit" if strong else "implicit",
                        "implicit_consumer": implicit})
            continue
        sev = "underscore" if nm.startswith("_") else ("implicit" if implicit else "check")
        out.append({"name": nm,
                    "kind": "hypothesis-unused" if _is_hypothesis(nm, ty) else "data-unused",
                    "binder_type": ty,
                    "severity": "info" if not _is_hypothesis(nm, ty) else sev,
                    "implicit_consumer": implicit})

    declared = {nm for nm, _ in binders}
    for m in INTRO_RE.finditer(body):
        for nm in re.findall(_ID, m.group(1)):
            if nm in ("with", "at", "using", "_") or len(nm) < 2 or nm in declared:
                continue
            total, cl, it = occurrences(nm)
            if total - cl - it <= 0:
                out.append({"name": nm, "kind": "intro-unused", "binder_type": "",
                            "severity": "underscore" if nm.startswith("_") else
                            ("implicit" if implicit else "check"),
                            "implicit_consumer": implicit})
    return out


# ==========================================================================
# 9. md5 drift against the gate summaries
# ==========================================================================

SUMMARY_MD5_RE = re.compile(r"md5_before=([0-9a-f]{32})")
SUMMARY_HEAD_RE = re.compile(r"^=== (\S+) \(([^)]*)\) ===")
AF_ROW_RE = re.compile(r"^'(?P<name>[^']+)' (?:(?P<clean>does not depend on any axioms)"
                       r"|depends on axioms: \[(?P<ax>[^\]]*)\])")


def load_gate_records(dirs: list, cwd: str) -> dict:
    """{module stem: [ {path, dir_hint, md5_before, af_rows, ax_rows} ]}"""
    recs = {}
    for rel in dirs:
        full = rel if os.path.isabs(rel) else os.path.join(cwd, rel)
        if not os.path.isdir(full):
            continue
        for fn in sorted(os.listdir(full)):
            if not fn.endswith(".summary"):
                continue
            path = os.path.join(full, fn)
            try:
                text = open(path, "rb").read().decode("utf-8", errors="replace")
            except OSError:
                continue
            stem = fn[: -len(".summary")]
            m = SUMMARY_MD5_RE.search(text)
            head = None
            for ln in text.splitlines():
                hm = SUMMARY_HEAD_RE.match(ln)
                if hm:
                    head = hm.group(2)
                    break
            af = sum(1 for ln in text.splitlines()
                     if AF_ROW_RE.match(ln.strip()) and
                     AF_ROW_RE.match(ln.strip()).group("clean"))
            ax = sum(1 for ln in text.splitlines()
                     if AF_ROW_RE.match(ln.strip()) and
                     AF_ROW_RE.match(ln.strip()).group("ax") is not None)
            recs.setdefault(stem, []).append({
                "path": os.path.relpath(path, cwd),
                "dir_hint": head,
                "md5_before": m.group(1) if m else None,
                "summary_af_rows": af,
                "summary_axiom_rows": ax,
            })
    return recs


def log_row_counts(cwd: str, dirs: list, stem: str) -> list:
    out = []
    for rel in dirs:
        p = os.path.join(cwd, rel, stem + ".lean.log")
        if not os.path.isfile(p):
            continue
        size = os.path.getsize(p)
        try:
            text = open(p, "rb").read().decode("utf-8", errors="replace")
        except OSError:
            text = ""
        rows = []
        buf = ""
        for ln in text.splitlines():
            if AF_ROW_RE.match(ln.strip()):
                if buf:
                    rows.append(buf)
                buf = ln.strip()
            elif buf:
                buf += " " + ln.strip()
        if buf:
            rows.append(buf)
        af_names = []
        for r in rows:
            if "does not depend" not in r:
                continue
            mm = AF_ROW_RE.match(r)
            if mm and mm.group("name") not in af_names:
                af_names.append(mm.group("name"))
        # a new gate result starts with a quoted qualified name; long axiom
        # lists are pretty-printed over several lines, so counting *result
        # lines* (not regex matches) is the only honest directive count
        direct = sum(1 for ln in text.splitlines() if ln.startswith("'"))
        out.append({"path": os.path.relpath(p, cwd), "bytes": size,
                    "log_rows": len(rows), "log_af_rows": len(af_names),
                    "log_af_names": af_names,
                    "log_directive_rows": direct})
    return out


# ==========================================================================
# 10. whole-file analysis
# ==========================================================================

def analyse_text(raw: str, label: str) -> dict:
    crlf = raw.count("\r\n")
    lone_cr = raw.count("\r") - crlf
    # F15 bug 1: never let a bare \r reach a regex; replacing it with a space
    # keeps every byte offset and every line number identical.
    text = raw.replace("\r", " ")
    code, kinds = strip_source(text)
    prose = prose_of(text, kinds)
    idx = LineIndex(text)

    decls, ns_errors = parse_decls(code, idx)
    prints = parse_prints(code, idx)
    joined = join_prints(prints, decls)

    thms = [d for d in decls if d["kind"] in ("theorem", "lemma")]
    thms_pub = [d for d in thms if not d["private"]]
    printed_quals = {r["decl_qualified"] for r in joined
                     if r["decl_qualified"] and not r["duplicate"]}
    printed_thms = [d for d in thms if d["qualified"] in printed_quals]
    printed_thms_pub = [d for d in printed_thms if not d["private"]]

    forbidden = scan_forbidden(code, idx)
    prose_hits = scan_forbidden(prose, idx)

    defs = classify_defs(decls, joined)
    claims = docstring_claims(raw, [x["name"] for x in defs])
    for x in defs:
        if x["name"] in claims:
            x["docstring_claims"] = claims[x["name"]]
            # only an unqualified claim counts; "**OPEN.** ... never asserted"
            # is a disclosure, not a result substitution
            if (not all(c["open_words"] for c in claims[x["name"]])
                    and "docstring-claim" not in x["evidence"]):
                x["evidence"].append("docstring-claim")

    inflation = []
    for d in thms:
        for f in inflation_findings(d):
            inflation.append({"theorem": d["short"], "line": d["line"],
                              "kind": f["kind"], "name": f["name"],
                              "binder_type": f["binder_type"],
                              "severity": f["severity"],
                              "implicit_consumer": f["implicit_consumer"]})

    # print targets that resolve to a non-theorem (a gate line on these is not
    # a proved result)
    non_thm_prints = [r for r in joined
                      if r["decl_kind"] and r["decl_kind"] not in ("theorem", "lemma")]
    unresolved = [r for r in joined if r["decl_kind"] is None]
    dupes = sorted({r["target"] for r in joined if r["duplicate"]})

    return {
        "label": label,
        "md5": hashlib.md5(raw.encode("utf-8")).hexdigest(),
        "lines": text.count("\n") + (0 if text.endswith("\n") else 1),
        "bytes": len(raw.encode("utf-8")),
        "crlf_lines": crlf,
        "lone_cr": lone_cr,
        "decl_counts": {k: sum(1 for d in decls if d["kind"] == k)
                        for k in sorted({d["kind"] for d in decls})},
        "theorems_total": len(thms),
        "theorems_public": len(thms_pub),
        "private_theorems": [d["short"] for d in thms if d["private"]],
        "print_directives": len(prints),
        "print_directives_distinct": len({p["target"] for p in prints}),
        "print_directives_raw_grep": len(re.findall(r"#print\s+axioms", raw)),
        "duplicate_print_targets": dupes,
        "print_targets": joined,
        "printed_theorems_total": len(printed_thms),
        "printed_theorems_public": len(printed_thms_pub),
        "unprinted_theorems": [d["short"] for d in thms
                               if d["qualified"] not in printed_quals],
        "unprinted_public_theorems": [d["short"] for d in thms_pub
                                      if d["qualified"] not in printed_quals],
        "prints_nonthm": non_thm_prints,
        "prints_unresolved": unresolved,
        "forbidden": forbidden,
        "forbidden_prose_only": prose_hits,
        "defs_as_result": defs,
        "decl_index": {d["qualified"]: d["kind"] for d in decls},
        "inflation": inflation,
        "inflation_actionable": sum(1 for f in inflation
                                    if f["severity"] in ACTIONABLE),
        "inflation_implicit": sum(1 for f in inflation
                                  if f["severity"] == "implicit"),
        "ns_errors": ns_errors,
    }


def analyse_path(path: str) -> dict:
    with open(path, "rb") as fh:
        raw = fh.read().decode("utf-8", errors="replace")
    return analyse_text(raw, path)


# ==========================================================================
# 11. self-tests (every invocation; abort on failure)
# ==========================================================================

SELF_TESTS = {}

SELF_TESTS["strip"] = r'''
/-! doc: nested /- deeper -/ and a fake #print axioms nope_1 -/
-- line comment: sorry axiom native_decide #print axioms nope_2
def real (n : Nat) : Nat := n   -- trailing
def s : String := "sorry -- not a comment, #print axioms nope_3"
theorem t' : True := trivial
theorem t_ok : 1 + 1 = 2 := by decide
#print axioms t_ok
'''

SELF_TESTS["crlf"] = ("namespace A\r\n"
                      "theorem crlf_t : 1 = 1 := rfl\r\n"
                      "#print axioms A.crlf_t\r\n"
                      "end A\r\n")

SELF_TESTS["dupes"] = r'''
namespace D
theorem d_a : True := trivial
theorem d_b : True := trivial
#print axioms d_a
#print axioms d_b
#print axioms d_a
end D
'''

SELF_TESTS["endname"] = r'''
namespace LangtonsAnt.Outer
section helpers
theorem in_sec : True := trivial
end helpers
namespace Inner
theorem deep : True := trivial
end Inner
theorem shallow : True := trivial
end LangtonsAnt.Outer
#print axioms LangtonsAnt.Outer.Inner.deep
#print axioms LangtonsAnt.Outer.shallow
#print axioms LangtonsAnt.Outer.in_sec
'''

SELF_TESTS["defprop"] = r'''
namespace E
/-- **PROVED.** the open marker `open_marker` is delivered here. -/
def open_marker : Prop := ∀ n : Nat, n = n
def tally : Nat := 54
abbrev acc (B : Nat) : Prop := B = B
theorem uses_marker : open_marker := fun n => rfl
theorem uses_acc (B : Nat) : acc B := rfl
#print axioms E.open_marker
#print axioms E.uses_marker
end E
'''

SELF_TESTS["unused"] = r'''
namespace F
theorem keeps (h : True) : True := h
theorem drops (h : True) : True := trivial
theorem clears (h : True) (h2 : True) : True := by
  clear h
  exact h2
theorem introduced (n : Nat) : n = n := by
  intro _hdummy
  rfl
end F
'''

SELF_TESTS["forbidden"] = r'''
/-- prose: no `sorry`, no `axiom`, no `native_decide` here. -/
theorem fine : 1 = 1 := by decide
axiom cheat : False
opaque hidden : Nat
theorem bad : False := sorry
theorem bad4 : 2 + 2 = 4 := by native_decide
@[implemented_by other] def fast : Nat := 0
unsafe def danger : Nat := 0
#print axioms fine
'''


def _an(name: str) -> dict:
    return analyse_text(SELF_TESTS[name], "<self-test:%s>" % name)


SELF_TEST_COUNT = 0


def run_self_tests(verbose: bool = False) -> int:
    global SELF_TEST_COUNT
    fails = []
    count = [0]

    def check(cond, label):
        count[0] += 1
        if not cond:
            fails.append(label)

    a = _an("strip")
    check(a["print_directives"] == 1, "strip: only the real #print axioms counts")
    check(a["print_targets"][0]["target"] == "t_ok", "strip: docstring/line-comment targets excluded")
    check(a["theorems_total"] == 2, "strip: 2 real theorems (t' prime + t_ok)")
    check(a["forbidden"] == [], "strip: no forbidden token from prose or strings")
    check(len(a["forbidden_prose_only"]) >= 3, "strip: prose mentions are still reported separately")

    b = _an("crlf")
    check(b["crlf_lines"] == 4, "crlf: 4 CRLF line ends counted")
    check(b["print_directives"] == 1, "crlf: `#print axioms` parsed through CRLF (F15 bug 1)")
    check(b["print_targets"][0]["decl_kind"] == "theorem", "crlf: target resolved to a theorem")

    c = _an("dupes")
    check(c["print_directives"] == 3, "dupes: 3 directives")
    check(c["print_directives_distinct"] == 2, "dupes: 2 distinct targets")
    check(c["duplicate_print_targets"] == ["d_a"], "dupes: d_a flagged duplicated")
    check(c["printed_theorems_total"] == 2, "dupes: a duplicate does not double the numerator")

    d = _an("endname")
    check(d["ns_errors"] == [], "endname: no stack errors")
    quals = {t["target"]: t["decl_qualified"] for t in d["print_targets"]}
    check(quals.get("LangtonsAnt.Outer.Inner.deep") == "LangtonsAnt.Outer.Inner.deep",
          "endname: nested namespace qualified (F15 bug 2)")
    check(quals.get("LangtonsAnt.Outer.shallow") == "LangtonsAnt.Outer.shallow",
          "endname: name-matched `end Inner` restored the outer prefix")
    check(quals.get("LangtonsAnt.Outer.in_sec") == "LangtonsAnt.Outer.in_sec",
          "endname: `end helpers` popped only the section frame")

    e = _an("defprop")
    defs = {x["name"]: x for x in e["defs_as_result"]}
    check(set(defs) == {"open_marker", "tally", "acc"}, "defprop: three defs inventoried")
    check(defs["open_marker"]["result_category"] == "Prop", "defprop: `: Prop` categorised")
    check(defs["tally"]["result_category"] == "Nat", "defprop: `: Nat` categorised")
    check(defs["acc"]["result_category"] == "Prop", "defprop: binder-carrying `: Prop` categorised")
    check(defs["open_marker"]["printed"], "defprop: printed def detected")
    check(defs["open_marker"]["used_as_result"], "defprop: printed def counts as used-as-result")
    check(defs["tally"]["used_as_result"] is False, "defprop: unprinted Nat def is not a result")
    check(any("uses_marker" in s for s in defs["open_marker"]["in_conclusion_of"]),
          "defprop: def as a theorem conclusion head is recorded")
    check(any("uses_acc" in s for s in defs["acc"]["in_conclusion_of"]),
          "defprop: abbrev in a conclusion is recorded")
    check("docstring-claim" in defs["open_marker"]["evidence"],
          "defprop: docstring claim word attached to the def")

    f = _an("unused")
    kinds = {(x["theorem"], x["name"]): x["kind"] for x in f["inflation"]}
    check(kinds.get(("keeps", "h")) is None, "unused: a used hypothesis is not flagged")
    check(kinds.get(("drops", "h")) == "hypothesis-unused", "unused: an unused hypothesis is flagged")
    check(kinds.get(("clears", "h")) == "hypothesis-cleared", "unused: `clear h` is flagged as cleared")
    check(kinds.get(("introduced", "_hdummy")) == "intro-unused",
          "unused: an `intro`-introduced unused name is flagged")

    g = _an("forbidden")
    got = sorted(h["kind"] for h in g["forbidden"])
    check(got.count("axiom-decl") == 1, "forbidden: 1 axiom")
    check(got.count("opaque-decl") == 1, "forbidden: 1 opaque")
    check(got.count("sorry-term") == 1, "forbidden: 1 sorry")
    check(got.count("native-decide") == 1, "forbidden: 1 native_decide")
    check(got.count("implemented-by") == 1, "forbidden: 1 implemented_by")
    check(got.count("unsafe") == 1, "forbidden: 1 unsafe")
    check(len(g["forbidden"]) == 6, "forbidden: 6 real hits, none from the docstring")
    check(all(h["token"] != "axioms" for h in g["forbidden"]),
          "forbidden: the `axioms` of `#print axioms` is not an `axiom`")

    # a binder whose type contains its own parentheses must still be captured
    # (a flat bracket regex drops it, and then the unused-hypothesis audit
    #  silently loses the very hypotheses it exists to find)
    bs = statement_binders("theorem q (h1 : a ≤ L - 1 * (8 * t - 1)) (h2 : b = 2) : c ")
    check([n for n, _ in bs] == ["h1", "h2"], "binders: nested-paren binder types captured")

    # a Nat-valued def is never a theorem conclusion, so it is never "used as a
    # result" even when it occurs inside one
    e = _an("defprop")
    check(e["defs_as_result"][1]["name"] == "tally"
          and e["defs_as_result"][1]["used_as_result"] is False,
          "defprop: a Nat def is not a result substitution")

    # `end NAME` that matches no open frame is REPORTED, never swallowed
    bad = analyse_text("namespace A\ntheorem x : True := trivial\nend B\n", "<t>")
    check(len(bad["ns_errors"]) == 1, "endname: a non-matching `end NAME` is reported")

    # offset preservation of the stripper
    t = "abc /- x -/ d"
    code, kinds = strip_source(t)
    check(len(code) == len(t), "strip: length preserved")
    check(code[4:5] == " " and code[9:10] == " ", "strip: comment interior blanked in place")

    SELF_TEST_COUNT = count[0]
    if verbose:
        print("self-tests: %d assertions, %d failed" % (count[0], len(fails)),
              file=sys.stderr)
        for x in fails:
            print("  FAILED: " + x, file=sys.stderr)
    return len(fails)


# ==========================================================================
# 12. reporting
# ==========================================================================

def coverage_ratio(a: dict) -> tuple:
    """(printed, total) on public theorems; the fair, permissive reading."""
    return a["printed_theorems_public"], a["theorems_public"]


ACTIONABLE = ("explicit", "check", "underscore")


def table_row(a: dict, md5_state: str) -> str:
    p, t = coverage_ratio(a)
    defs = [x for x in a["defs_as_result"] if x["used_as_result"]]
    act = sum(1 for f in a["inflation"] if f["severity"] in ACTIONABLE)
    imp = sum(1 for f in a["inflation"] if f["severity"] == "implicit")
    return "%-44s %4d %4d %8s %3d %6d %7s %5s" % (
        os.path.basename(a["label"]), a["theorems_total"], a["printed_theorems_total"],
        "%d/%d" % (p, t), len(defs), len(a["forbidden"]),
        "%d+%d" % (act, imp), md5_state)


TABLE_HEAD = ("%-44s %4s %4s %8s %3s %6s %7s %5s" %
              ("file", "thms", "prnt", "cov", "dR", "forbid", "infl", "md5"))


def format_report(a: dict, md5_info: dict) -> str:
    L = []
    p, t = coverage_ratio(a)
    L.append("=== FILE  %s" % a["label"])
    L.append("    md5=%s lines=%d bytes=%d crlf=%d lone_cr=%d"
             % (a["md5"], a["lines"], a["bytes"], a["crlf_lines"], a["lone_cr"]))
    L.append("    declarations: " + "  ".join("%s=%d" % (k, v)
                                              for k, v in a["decl_counts"].items()))
    L.append("    theorem/lemma: %d total (%d public, %d private); printed %d total, %d public"
             % (a["theorems_total"], a["theorems_public"], len(a["private_theorems"]),
                a["printed_theorems_total"], a["printed_theorems_public"]))
    L.append("    print coverage (public): %d/%d%s"
             % (p, t, "" if a["printed_theorems_total"] == a["printed_theorems_public"]
                else "   [all: %d/%d]" % (a["printed_theorems_total"], a["theorems_total"])))
    L.append("    #print axioms directives: %d raw-grep, %d parsed, %d distinct"
             % (a["print_directives_raw_grep"], a["print_directives"],
                a["print_directives_distinct"]))
    if a["duplicate_print_targets"]:
        L.append("        DUPLICATE targets (a `grep -c` double-counts these): %s"
                 % ", ".join(a["duplicate_print_targets"]))
    if a["prints_unresolved"]:
        for r in a["prints_unresolved"]:
            L.append("        UNRESOLVED target: line %d %s" % (r["line"], r["target"]))
    if a["prints_nonthm"]:
        for r in a["prints_nonthm"]:
            L.append("        printed NON-theorem: line %d %s -> %s (a gate line on this"
                     " is not a proved result)" % (r["line"], r["target"], r["decl_kind"]))
    if a["unprinted_public_theorems"]:
        L.append("        unprinted public theorems (%d): %s"
                 % (len(a["unprinted_public_theorems"]),
                    ", ".join(a["unprinted_public_theorems"][:14])))
    if a["private_theorems"]:
        L.append("        private theorems (cannot be printed from outside): %s"
                 % ", ".join(a["private_theorems"]))
    L.append("    forbidden tokens in CODE: %d%s"
             % (len(a["forbidden"]),
                "" if not a["forbidden"] else
                "  " + ", ".join("%s@%d" % (h["token"], h["line"]) for h in a["forbidden"])))
    if a["forbidden_prose_only"]:
        L.append("        (prose-only mentions, NOT code: %s)"
                 % ", ".join(sorted({h["token"] for h in a["forbidden_prose_only"]})))
    L.append("    def/abbrev with a Prop/Nat result type: %d"
             % len(a["defs_as_result"]))
    for x in a["defs_as_result"]:
        L.append("        line %-5d %-32s %-6s: %-22s %-10s printed=%-5s"
                 " used_as_result=%-5s %s"
                 % (x["line"], x["name"], x["kind"], x["result_type"],
                    x["result_category"], x["printed"], x["used_as_result"],
                    "ev=" + ",".join(x["evidence"]) if x["evidence"] else "unused"))
        if x["in_conclusion_of"]:
            L.append("                 in conclusion of: " + ", ".join(x["in_conclusion_of"]))
        if "docstring_claims" in x:
            c = x["docstring_claims"][0]
            if "docstring-claim" in x["evidence"]:
                L.append("                 PROSE CLAIMS IT AS A RESULT [%s]: %s"
                         % ("/".join(c["claim_words"]), c["snippet"]))
            elif not x["used_as_result"]:
                L.append("                 (nearby prose discloses OPEN: %s)"
                         % "/".join(c["open_words"][:3]) if c["open_words"] else
                         "                 (only a prose mention, no claim)")
        
    act = [f for f in a["inflation"] if f["severity"] in ACTIONABLE]
    imp = [f for f in a["inflation"] if f["severity"] == "implicit"]
    info = [f for f in a["inflation"] if f["severity"] == "info"]
    L.append("    schema-inflation heuristic (NOT a verdict): %d actionable,"
             " %d implicit, %d info" % (len(act), len(imp), len(info)))
    for f in act:
        L.append("        line %-5d %-34s %-10s %-19s %-30s [%s] %s"
                 % (f["line"], f["theorem"], f["name"], f["kind"],
                    f.get("binder_type", "")[:30], f["severity"],
                    "consumers=" + ",".join(f["implicit_consumer"]) if f["implicit_consumer"] else ""))
    if imp:
        L.append("        + %d implicit row(s) (unnamed in the proof, but it contains"
                 " %s, which can consume a hypothesis without naming it):"
                 % (len(imp), "/".join(sorted({c for f in imp for c in f["implicit_consumer"]})) or "-"))
        L.append("          " + ", ".join("%s:%s" % (f["theorem"], f["name"]) for f in imp[:24])
                 + (" …" if len(imp) > 24 else ""))
    if info:
        L.append("        + %d data-binder row(s) (severity info, not listed): %s"
                 % (len(info), ", ".join(sorted({f["name"] for f in info})[:12])))
    L.append("    md5 drift: " + md5_info["state"])
    for r in md5_info["records"]:
        L.append("        %-46s md5_before=%s  %s"
                 % (r["path"], r["md5_before"], r["status"]))
    for r in md5_info["log_records"]:
        flag = "   <EMPTY GATE LOG: 0 bytes, the gate captured nothing>" \
            if r["bytes"] == 0 else ""
        agree = ""
        if r["log_directive_rows"]:
            agree = ("   gate rows == parsed directives (%d)" % r["log_directive_rows"]
                     if r["log_directive_rows"] == a["print_directives"]
                     else "   MISMATCH: %d gate rows vs %d parsed directives"
                          % (r["log_directive_rows"], a["print_directives"]))
        L.append("        log %-42s %d bytes, %d row(s), %d distinct AF name(s)%s%s"
                 % (r["path"], r["bytes"], r["log_rows"], r["log_af_rows"], flag, agree))
        for nm in r.get("log_af_names", []):
            kind = a.get("decl_index", {}).get(nm, "not-in-this-file")
            L.append("            axiom-free per gate: %-52s [%s]" % (nm, kind))
    for x in md5_info.get("af_row_loss", []):
        L.append("        WARNING %s carries %d axiom-free row(s) but its .lean.log"
                 " has %d distinct axiom-free name(s) -> %d LOST in the summary"
                 " (prefer the .lean.log)"
                 % (x["summary"], x["summary_af_rows"], x["log_af_rows"], x["lost"]))
    if a["ns_errors"]:
        for e in a["ns_errors"]:
            L.append("        NAMESPACE STACK ERROR: " + e)
    return "\n".join(L)


def md5_info_for(a: dict, recs: dict, cwd: str, dirs: list) -> dict:
    stem = os.path.splitext(os.path.basename(a["label"]))[0]
    rows = recs.get(stem, [])
    out = []
    states = []
    for r in rows:
        if r["md5_before"] is None:
            st = "no md5_before in summary"
            states.append("no-record")
        elif r["md5_before"] == a["md5"]:
            st = "match"
            states.append("match")
        else:
            st = "DRIFT (current md5 differs)"
            states.append("DRIFT")
        out.append({"path": r["path"], "md5_before": r["md5_before"], "status": st})
    logs = log_row_counts(cwd, dirs, stem)
    # Cross-check the .summary against the .lean.log it was derived from: the
    # `does not depend on any axioms` rows are the interesting ones, and a
    # summary generator can drop exactly those (Round135: 8 log AF rows -> 0 in
    # the summary, while the axiom-ful rows survive).
    af_loss = []
    for r in rows:
        logp = os.path.join(os.path.dirname(os.path.join(cwd, r["path"])),
                            stem + ".lean.log")
        if not os.path.isfile(logp):
            continue
        rec = next((x for x in logs if os.path.basename(x["path"]) ==
                    os.path.basename(logp) and
                    os.path.dirname(x["path"]).split(os.sep)[-1] ==
                    os.path.dirname(r["path"]).split(os.sep)[-1]), None)
        if rec is None:
            continue
        lost = rec["log_af_rows"] - r["summary_af_rows"]
        if lost > 0:
            af_loss.append({"summary": r["path"], "log": rec["path"],
                            "log_af_rows": rec["log_af_rows"],
                            "summary_af_rows": r["summary_af_rows"],
                            "lost": lost})
    if not rows:
        state = "no-gate-record (no .summary in " + ", ".join(dirs) + ")"
    elif "DRIFT" in states:
        state = "DRIFT"
    else:
        state = "match"
    return {"state": state, "records": out, "log_records": logs,
            "af_row_loss": af_loss,
            "state_short": ("DRIFT" if "DRIFT" in states
                            else ("match" if rows else "n/a"))}


def crlf_census(dirs: list, cwd: str) -> dict:
    """Count `.lean` files whose line ends are CRLF (a standing audit hazard)."""
    files = []
    for rel in dirs:
        root = rel if os.path.isabs(rel) else os.path.join(cwd, rel)
        for dirpath, _dirnames, filenames in os.walk(root):
            if "/.lake" in dirpath or dirpath.endswith("/quarantine-2026-12-09"):
                continue
            for fn in sorted(filenames):
                if not fn.endswith(".lean"):
                    continue
                p = os.path.join(dirpath, fn)
                try:
                    with open(p, "rb") as fh:
                        head = fh.read()
                except OSError:
                    continue
                cr = head.count(b"\r\n")
                if cr:
                    files.append({"path": os.path.relpath(p, cwd),
                                  "crlf_lines": cr})
    by_top = {}
    for f in files:
        top = f["path"].split(os.sep)[0] if os.sep in f["path"] else "(repo root)"
        by_top[top] = by_top.get(top, 0) + 1
    return {"scanned_dirs": dirs, "crlf_files": len(files),
            "by_top_level": dict(sorted(by_top.items(), key=lambda kv: -kv[1])),
            "files": files}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Round-26 lane F9 mechanism audit (print coverage / def-as-result"
                    " / forbidden tokens / md5 drift / schema-inflation heuristic).")
    ap.add_argument("files", nargs="*", help=".lean files (default: the round-25 seven)")
    ap.add_argument("--gate-dirs", nargs="*", default=None,
                    help="summary directories (default: round24, round25, round26)")
    ap.add_argument("--cwd", default=REPO, help="repo root (default: this script's parent)")
    ap.add_argument("--json", action="store_true", help="machine readable output")
    ap.add_argument("--self-test", action="store_true", help="run the self-tests and exit")
    ap.add_argument("--quiet", action="store_true", help="summary table only")
    ap.add_argument("--crlf-census", nargs="*", default=None, metavar="DIR",
                    help="count CRLF `.lean` sources under DIR... and exit")
    ap.add_argument("--crlf-control", action="store_true",
                    help="parse CRLF frontier sources raw and LF-normalised, assert"
                         " identical counts (live control for audit F15 bug 1)")
    args = ap.parse_args(argv)

    fails = run_self_tests(verbose=args.self_test)
    if fails:
        print("SELF-TESTS FAILED: %d" % fails, file=sys.stderr)
        return 2
    if args.self_test:
        print("self-tests: %d assertions, all passed" % SELF_TEST_COUNT)
        return 0

    cwd = args.cwd
    if args.crlf_control:
        cen = crlf_census(["scratch-codex"], cwd)
        rows, bad = [], 0
        for f in cen["files"]:
            p = os.path.join(cwd, f["path"])
            with open(p, "rb") as fh:
                raw = fh.read().decode("utf-8", errors="replace")
            if "#print axioms" not in raw and "theorem" not in raw:
                continue
            a = analyse_text(raw, f["path"])
            b = analyse_text(raw.replace("\r\n", "\n").replace("\r", "\n"), f["path"])
            ok = (a["print_directives"] == b["print_directives"] and
                  a["print_directives_distinct"] == b["print_directives_distinct"] and
                  a["theorems_total"] == b["theorems_total"])
            if not ok:
                bad += 1
            rows.append({"path": f["path"], "crlf_lines": a["crlf_lines"],
                         "raw_grep": a["print_directives_raw_grep"],
                         "parsed": a["print_directives"],
                         "distinct": a["print_directives_distinct"],
                         "lf_parsed": b["print_directives"],
                         "theorems": a["theorems_total"], "agree": ok})
        if args.json:
            print(json.dumps({"rows": rows, "disagreements": bad},
                             indent=2, sort_keys=True, ensure_ascii=False))
        else:
            print("%-58s %8s %5s %5s %5s %5s %5s %5s"
                  % ("CRLF file", "crlf", "raw", "pars", "dist", "LFpars", "thms", "agree"))
            for r in rows:
                print("%-58s %8d %5d %5d %5d %5d %5d %5s"
                      % (os.path.basename(r["path"]), r["crlf_lines"], r["raw_grep"],
                         r["parsed"], r["distinct"], r["lf_parsed"], r["theorems"],
                         "yes" if r["agree"] else "NO"))
            print("files=%d disagreements=%d" % (len(rows), bad))
        return 0

    if args.crlf_census is not None:
        cen = crlf_census(args.crlf_census or [".", "scratch-codex"], cwd)
        if args.json:
            print(json.dumps(cen, indent=2, sort_keys=True, ensure_ascii=False))
        else:
            print("CRLF .lean sources: %d under %s"
                  % (cen["crlf_files"], ", ".join(cen["scanned_dirs"])))
            print("    by top-level path: " + json.dumps(cen["by_top_level"],
                                                         ensure_ascii=False))
            for f in cen["files"][:40]:
                print("    %-72s %d CRLF line end(s)" % (f["path"], f["crlf_lines"]))
            if len(cen["files"]) > 40:
                print("    ... %d more" % (len(cen["files"]) - 40))
        return 0
    dirs = args.gate_dirs if args.gate_dirs is not None else GATE_DIRS
    files = args.files or [os.path.join(cwd, p) for p in ROUND25_MODULES]
    recs = load_gate_records(dirs, cwd)

    results = []
    for path in files:
        full = path if os.path.isabs(path) else os.path.join(cwd, path)
        if not os.path.isfile(full):
            print("missing file: %s" % path, file=sys.stderr)
            return 3
        a = analyse_path(full)
        a["label"] = path
        info = md5_info_for(a, recs, cwd, dirs)
        a["md5_check"] = info
        results.append(a)

    if args.json:
        print(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False))
        return 0

    if not args.quiet:
        for a in results:
            print(format_report(a, a["md5_check"]))
            print()
    print("--- summary table (cov = printed/public theorem; dR = defs used as results;"
          " infl = actionable+implicit heuristic findings) ---")
    print(TABLE_HEAD)
    for a in results:
        print(table_row(a, a["md5_check"]["state_short"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
