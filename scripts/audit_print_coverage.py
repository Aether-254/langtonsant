#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""audit_print_coverage.py -- mechanical `#print axioms` inflation / coverage audit.

WHY
---
Nine recorded times this campaign has reported "axiom-free" counts that include
`def`s and `rfl` restatements (CaseI85, B146, CaseI89, S85, S86, S83, CaseI83,
CaseI86, Round133), and a print-coverage gap (52 `case85_*` closures but 3
`#print axioms` lines; 12 / 3 for CaseI86).  `EXIT=0` from the gate means the
*kernel checked everything*; it says nothing about the axiom base of the
unprinted majority, and `#print axioms Foo` prints "does not depend on any
axioms" for a `def : Prop` just as readily as for a proved `theorem`.

This script mechanises the audit.  It reads ONE `.lean` file (never compiles,
never writes) and reports, deterministically:

  1. every declaration named in a `#print axioms` statement, joined against the
     declaration kinds found in the source (`theorem` / `lemma` / `def` /
     `abbrev` / `instance`);
  2. `printed / total` for the *headline family* (mechanical name-prefix
     inference, the inferred prefix is printed), plus all other families and
     the overall theorem coverage;
  3. a "genuine axiom-free theorem" count: printed targets that are
     `theorem`/`lemma` AND whose body is not a bare `rfl`, `Iff.rfl`, or a
     `decide` on a closed goal with textually identical operands (those are
     flagged separately as `trivial-rfl` / `self-decide`);
  4. every `def ... : Prop` and `def ... : Nat` in the file, listed explicitly
     as open/accounting and NOT results;
  5. a tokenised scan for `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`,
     `native_decide`, `implemented_by`, `unsafe`, `Lean.ofReduceBool`, run on
     *comment-stripped, string-stripped* source (nested `/- -/`, `--`).

COMMENT STRIPPING IS NOT OPTIONAL
---------------------------------
Round 24's F9 audit reported that its own raw-`grep` counting was confused by
comments: `sorry` and `axiom ` occur in these modules only inside docstrings
("never `sorry`d", "no `axiom`").  Here the source is first passed through a
character-exact stripper that blanks `/-- -/`, `/-! -/`, nested `/- -/`, `--`
line comments, double-quoted string interiors and char-literal interiors --
replacing them by spaces so every byte offset and line number still maps back
to the original file.  Tokenising happens after that.

DEFINITIONS USED IN THE OUTPUT (stated so no row is ambiguous)
--------------------------------------------------------------
`body-class` of a printed theorem/lemma target -- from the source body text:
    rfl          body is literally `rfl` (or `Eq.rfl`)                     -> trivial-rfl
    iff-rfl      body is literally `Iff.rfl`                               -> trivial-rfl
    self-decide  body is `decide`/`decide +kernel` and the stated goal is a
                 `/\`-chain of closed equalities with textually identical
                 operands (`59 = 59`)                                      -> self-decide
    numeral-decide  body is `decide` and the goal is closed numeral
                 arithmetic, operands NOT identical (`37 + 1 = 38`)        -> closed-numeral
    const-decide    body is `decide` and the goal is closed but mentions
                 named constants (`checkBlock 18 0 256 = true`)            -> closed-const
    open-decide  body is `decide` and the goal mentions a decl binder      -> [needs review]
    native-decide body is `native_decide` (trust-base change)              -> native-decide
    re-export    body is a bare identifier or a `<>` of bare identifiers   -> re-export
    proof        anything else                                             -> substantive
    none         no body found (e.g. `axiom`, `structure`)

`trivial-rfl`, `iff-rfl`, `self-decide` are the three classes the campaign's
Mission calls out; they are excluded from `genuine`.  `numeral-decide` and
`re-export` are reported as an *additional, stricter* `substantive` count
because round 24 also flagged `37 + 1 = 38` and `_h56`-style projections as
inflated -- but that subtraction is labelled, never silently applied to
`genuine`.

USAGE
-----
    python3 scripts/audit_print_coverage.py --self-test
    python3 scripts/audit_print_coverage.py CaseI85SixteenthFamilyExtend.lean
    python3 scripts/audit_print_coverage.py A.lean B.lean --gate-log-dir research/gate-logs-.../
    python3 scripts/audit_print_coverage.py A.lean --json

`--gate-log-dir DIR` optionally joins the `#print axioms` *outcome* for each
file by reading `DIR/<stem>.lean.log` (or `DIR/<stem>.summary`), whose lines
look like

    'LangtonsAnt.S86.checkBlock' does not depend on any axioms
    'LangtonsAnt.S86.s86_block_sound' depends on axioms: [propext, Quot.sound]

That join is what lets the tool say "axiom-free AND a theorem AND non-trivial".
Without a log the tool still reports the print-coverage and body-class facts it
can see in the source, and says so.

WHAT THIS TOOL CANNOT SEE
-------------------------
* It does not run Lean and does not read `.olean`: a `decide` is classified from
  its *stated goal text*, not from the goal the elaborator produced, and it can
  never evaluate a goal.  So `self-decide` (identical operands) is a
  syntactic test; a tautology phrased through a definition (`n = 59` where
  `def n : Nat := 59`) lands in `const-decide`, not `self-decide`.
* It cannot judge mathematical content, non-vacuity, or whether a hypothesis
  bundle is inhabited.  A `proof`-class theorem may still be vacuous.
* It cannot resolve `private` declarations (Lean mangles the printed name) or
  names shadowed by overloading; those are reported as `UNRESOLVED`/`ambiguous`
  and are excluded from the coverage numerator rather than guessed.
* Declarations are detected at line starts with an optional attribute/modifier
  prefix.  A local `def` indented inside a `where` block would be counted as a
  top-level declaration (none occur in the nine modules audited in round 25).
* Equation-style bodies (`def f : Nat | 0 => 0`) and `where` bodies are given
  body-class `proof`; the tool does not attempt to see through them.
"""

from __future__ import annotations

import argparse
import bisect
import hashlib
import json
import os
import re
import sys

VERSION = "1.0"

# --------------------------------------------------------------------------
# 1. comment / string stripping  (offset- and newline-preserving)
# --------------------------------------------------------------------------

def strip_comments(text: str) -> str:
    """Blank comments and string/char literals, preserving offsets and newlines.

    Handles nested `/- -/` (which covers `/-!`, `/--`, `/-`), `--` line
    comments, double-quoted strings with backslash escapes, and simple char
    literals `'a'` / `'\\n'`.  `{-` is not Lean syntax and is not treated as a
    comment opener.
    """
    out = list(text)
    n = len(text)
    i = 0
    depth = 0
    while i < n:
        ch = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out[i] = out[i + 1] = " "
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out[i] = out[i + 1] = " "
                i += 2
            else:
                if ch != "\n":
                    out[i] = " "
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
        elif ch == '"':
            out[i] = " "
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    out[i] = out[i + 1] = " "
                    i += 2
                    continue
                if text[i] == '"':
                    out[i] = " "
                    i += 1
                    break
                if text[i] != "\n":
                    out[i] = " "
                i += 1
        elif ch == "'" and _is_char_literal(text, i):
            for k in range(i, _char_literal_end(text, i) + 1):
                if text[k] != "\n":
                    out[k] = " "
            i = _char_literal_end(text, i) + 1
        else:
            i += 1
    return "".join(out)


def _is_char_literal(text: str, i: int) -> bool:
    """`'a'` / `'\\n'`, but not the identifier prime in `w'` or `x'`."""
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


# --------------------------------------------------------------------------
# 2. tokenising
# --------------------------------------------------------------------------

_ID = r"[^\W\d][\w'!?]*"          # unicode-aware identifier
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


class LineIndex:
    def __init__(self, text: str) -> None:
        self.starts = [0]
        for i, ch in enumerate(text):
            if ch == "\n":
                self.starts.append(i + 1)

    def line_of(self, off: int) -> int:
        return bisect.bisect_right(self.starts, off)


def scan_forbidden(stripped: str, idx: LineIndex) -> list:
    """Token-level forbidden-token scan.  Returns [{token, kind, line, col}]."""
    hits = []
    for m in WORD_RE.finditer(stripped):
        tok = m.group(0)
        kind = FORBIDDEN.get(tok)
        if kind is not None:
            hits.append({"token": tok, "kind": kind,
                         "line": idx.line_of(m.start()), "col": m.start() - idx.starts[idx.line_of(m.start()) - 1]})
    for m in _OF_REDUCE_BOOL.finditer(stripped):
        ln = idx.line_of(m.start())
        hits.append({"token": "Lean.ofReduceBool", "kind": "of-reduce-bool",
                     "line": ln, "col": m.start() - idx.starts[ln - 1]})
    hits.sort(key=lambda h: (h["line"], h["col"], h["token"]))
    return hits


# --------------------------------------------------------------------------
# 3. declaration extraction
# --------------------------------------------------------------------------

DECL_KINDS = ["theorem", "lemma", "def", "abbrev", "instance",
              "structure", "inductive", "class", "example", "axiom", "opaque"]

_MODS = r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local|nonrec)[ \t]+)*"
_ATTR = r"(?:@\[[^\]\n]*\][ \t]*)?"

DECL_RE = re.compile(
    r"^[ \t]*" + _ATTR + _MODS + r"(" + "|".join(DECL_KINDS) + r")\b(.*)$",
    re.MULTILINE)

CMD_RE = re.compile(
    r"^[ \t]*(?:#|end\b|namespace\b|section\b|open\b|attribute\b|set_option\b"
    r"|variable\b|universe\b|import\b|mutual\b|deriving\b|export\b"
    r"|" + "|".join(DECL_KINDS) + r"\b)",
    re.MULTILINE)

NS_RE = re.compile(r"^[ \t]*namespace[ \t]+([\w'!?.]+)", re.MULTILINE)
SEC_RE = re.compile(r"^[ \t]*(?:noncomputable[ \t]+)?section\b", re.MULTILINE)
END_RE = re.compile(r"^[ \t]*end\b[ \t]*([\w'!?.]*)[ \t]*$", re.MULTILINE)
PRINT_RE = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+(\S+)[ \t]*$", re.MULTILINE)

NAME_RE = re.compile(r"[ \t]*(«[^»]*»|[^\W\d][\w'!?.]*)")


def namespace_frames(stripped: str) -> list:
    """[(offset, prefix_string)] giving the namespace prefix in force at offset."""
    events = []
    for m in NS_RE.finditer(stripped):
        events.append((m.start(), "ns", m.group(1)))
    for m in SEC_RE.finditer(stripped):
        events.append((m.start(), "sec", ""))
    for m in END_RE.finditer(stripped):
        events.append((m.start(), "end", m.group(1)))
    events.sort(key=lambda e: e[0])
    frames = []
    out = []
    for off, kind, label in events:
        if kind == "ns":
            frames.append(label)
        elif kind == "sec":
            frames.append("")
        else:
            if not frames:
                pass
            elif not label:
                frames.pop()
            else:
                want = label.split(".")
                got = []
                while frames and len(got) < len(want):
                    fr = frames.pop()
                    if fr == "":
                        continue
                    got = fr.split(".") + got
                    if got == want:
                        break
        out.append((off, ".".join(f for f in frames if f)))
    return out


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


def split_decl(block: str):
    """(type_text, body_text, body_marker) for one declaration's source block."""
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
                body_at = (i, 2)
                break
            if ch == ":" and colon is None:
                colon = i
        i += 1
    if body_at is None:
        best = None
        m = re.search(r"(?m)^[ \t]*\|", block)
        if m:
            best = (m.start(), 0)
        m = re.search(r"\bwhere\b[ \t]*$", block)
        if m and (best is None or m.start() < best[0]):
            best = (m.start(), 0)
        if best is not None:
            body_at = best
    if body_at is None:
        type_text = block[colon + 1:] if colon is not None else ""
        return _collapse(type_text), "", None, colon
    type_text = block[colon + 1:body_at[0]] if colon is not None else ""
    body_text = block[body_at[0] + body_at[1]:]
    return _collapse(type_text), _collapse(body_text), body_at[0], colon


def _collapse(s: str) -> str:
    return " ".join(s.split())


DECIDE_TAIL = re.compile(r"(?:^|[\s;])?(decide|native_decide)(\s*\+kernel)?$")
_DECIDE_PREFIX_OK = {"unfold", ";"}

# Bare-identifier bodies that are content-free proof terms (not re-exports of a
# named result), e.g. `theorem t : True := trivial`.
PROOF_TERM_IDENTS = {"trivial", "True.intro", "True", "rfl", "Eq.refl",
                     "Iff.refl", "PUnit.unit", "Unit.unit", "Nat.zero"}


def classify_body(body: str, type_text: str, binder_names, kind: str = "theorem",
                  numeral_defs=None) -> tuple:
    """(body_class, detail) -- see the module docstring for the class list."""
    if not body:
        return "none", ""
    if body in ("rfl", "Eq.rfl", "id rfl"):
        return "rfl", ""
    if body in ("Iff.rfl", "Iff.rfl.symm"):
        return "iff-rfl", ""
    m = DECIDE_TAIL.search(body)
    if m:
        lead = body[:m.start(1)].strip()
        if lead in ("", "by", "by exact"):
            name = m.group(1)
            if name == "native_decide":
                return "native-decide", ""
            return classify_decide_goal(type_text, binder_names, numeral_defs)
        if lead.startswith("by"):
            # `by unfold a b c ; decide` / `by exact decide`: only unfolding of
            # named definitions is allowed before the decision procedure, any
            # real tactic (intro/exact/rw/...) makes it a `proof`.
            if re.fullmatch(r"by\s+(?:exact\s+)?(?:unfold\s+)?(?:[^\W\d][\w.'!?]*\s*;?\s*)*",
                            lead):
                name = m.group(1)
                if name == "native_decide":
                    return "native-decide", ""
                return classify_decide_goal(type_text, binder_names)
    if re.fullmatch(_ID + r"(?:\." + _ID + r")*", body):
        if body in PROOF_TERM_IDENTS:
            return "trivial-term", body
        if kind in ("theorem", "lemma"):
            return "re-export", body
        return "proof", ""
    if re.fullmatch(r"⟨\s*" + _ID + r"(?:\.\w+)*(\s*,\s*" + _ID + r"(?:\.\w+)*)*\s*⟩", body):
        return "re-export", body
    if kind in ("def", "abbrev", "instance") and not body.startswith("by"):
        return "term", ""
    return "proof", ""


_GOAL_KEYWORDS = {"Nat", "Int", "Bool", "Prop", "Type", "Sort", "true", "false",
                  "And", "Or", "Not", "Eq", "LT", "LE", "Iff", "ite", "decide",
                  "Nat.succ", "Nat.zero"}


def _goal_identifiers(goal: str) -> list:
    return [t for t in re.findall(_ID, goal) if t not in _GOAL_KEYWORDS]


def _split_top(goal: str, seps) -> list:
    parts, depth, cur = [], 0, []
    i = 0
    while i < len(goal):
        ch = goal[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth = max(0, depth - 1)
        if depth == 0:
            hit = None
            for s in seps:
                if goal.startswith(s, i):
                    hit = s
                    break
            if hit is not None:
                parts.append("".join(cur))
                cur = []
                i += len(hit)
                continue
        cur.append(ch)
        i += 1
    parts.append("".join(cur))
    return parts


def _strip_outer_parens(s: str) -> str:
    s = s.strip()
    while len(s) > 1 and s[0] == "(" and s[-1] == ")":
        depth = 0
        ok = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    ok = False
                    break
        if not ok:
            break
        s = s[1:-1].strip()
    return s


ASCRIPTION_RE = re.compile(r"\(\s*([^()]*?)\s*:\s*[A-Za-z_][\w.']*\s*\)")


def _drop_ascription(s: str) -> str:
    """`(37 + 1 : Nat)` -> `37 + 1`, so `(59 : Nat) = 59` compares as identical."""
    prev = None
    while prev != s:
        prev = s
        s = ASCRIPTION_RE.sub(lambda m: m.group(1), s)
    return s


def substitute_numeral_defs(goal: str, numeral_defs) -> str:
    """Replace same-file `def x : Nat := 64` names by `64` inside a goal."""
    if not numeral_defs:
        return goal
    def sub(m):
        tok = m.group(0)
        return numeral_defs.get(tok, tok)
    return re.sub(_ID, sub, goal)


def classify_decide_goal(goal: str, binder_names, numeral_defs=None) -> tuple:
    """Classify a `decide`/`decide +kernel` leaf by its stated goal text."""
    g = _collapse(goal)
    if not g:
        return "self-decide", "empty goal"
    if "∀" in g or "∃" in g or re.search(r"\bfun\b", g):
        return "open-decide", "binder in goal"
    idents = _goal_identifiers(g)
    if numeral_defs:
        sub = substitute_numeral_defs(g, numeral_defs)
        if sub != g:
            g = sub
            idents = _goal_identifiers(g)
    if idents:
        free = [t for t in idents if t in binder_names]
        if free:
            return "open-decide", "free variable(s): " + ", ".join(sorted(set(free)))
        return "const-decide", "closed, mentions: " + ", ".join(sorted(set(idents))[:4])
    # goal is pure closed numeral arithmetic
    conj = _split_top(g, ["∧"])
    identical = True
    for part in conj:
        p = _strip_outer_parens(_drop_ascription(part))
        sides = _split_top(p, ["="])
        if len(sides) != 2:
            identical = False
            break
        a = _strip_outer_parens(_drop_ascription(sides[0])).replace(" ", "")
        b = _strip_outer_parens(_drop_ascription(sides[1])).replace(" ", "")
        if a != b:
            identical = False
            break
    if identical:
        return "self-decide", "identical operands"
    return "numeral-decide", "closed numeral arithmetic"


BINDER_RE = re.compile(r"[({[]([^(){}\[\]]*)[)}\]]")


def binder_names_of(pre: str) -> set:
    names = set()
    for m in BINDER_RE.finditer(pre):
        inner = m.group(1)
        if ":" not in inner:
            continue
        lhs = inner.split(":", 1)[0]
        for tok in re.findall(_ID, lhs):
            names.add(tok)
    for m in re.finditer(r"[∀∃][^\n]*", pre):
        for tok in re.findall(_ID, m.group(0).split(",")[0]):
            names.add(tok)
    return names


def parse_declarations(stripped: str, idx: LineIndex) -> list:
    frames = namespace_frames(stripped)
    decls = []
    for m in DECL_RE.finditer(stripped):
        kind = m.group(1)
        start = m.start()
        # block end: next command line strictly after this declaration's keyword
        nxt = CMD_RE.search(stripped, m.end())
        end = nxt.start() if nxt else len(stripped)
        block = stripped[start:end]
        rest = m.group(2)
        nm = NAME_RE.match(rest)
        if nm and kind not in ("example",):
            name = nm.group(1).strip("«»")
        else:
            name = None
        if name is None:
            qual = "<%s@L%d>" % (kind, idx.line_of(start))
            short = qual
        else:
            prefix = prefix_at(frames, start)
            qual = (prefix + "." + name) if prefix else name
            short = name
        type_text, body_text, marker, colon = split_decl(block)
        prefix = prefix_at(frames, start)
        # binders live strictly before the statement colon; taking the whole
        # block would make a type ascription inside the *goal* (`(x : Int)`)
        # look like a binder and mislabel a closed `decide` as `open-decide`.
        binder_names = binder_names_of(block[:colon] if colon is not None else block)
        decls.append({
            "kind": kind,
            "name": name,
            "short": short,
            "qualified": qual,
            "namespace": prefix,
            "line": idx.line_of(start),
            "type": type_text,
            "body": body_text,
            "binder_names": sorted(binder_names),
            "body_class": None,
            "body_detail": "",
        })
    # Phase 2: same-file numeral-valued `def`s are substituted into a `decide`
    # goal before it is classified, so `def n : Nat := 64` + `theorem ok :
    # n = 59 + 5 := by decide` reads as closed numeral arithmetic instead of a
    # closed goal "mentioning a constant".  This is the case I82/I88/I89
    # accounting-tautology shape; without the substitution it hides behind a
    # `const-decide` label.
    numeral_defs = {}
    for d in decls:
        if d["kind"] in ("def", "abbrev") and re.fullmatch(r"-?\d+", d["body"]):
            numeral_defs[d["short"]] = d["body"]
    for d in decls:
        cls, detail = classify_body(d["body"], d["type"], set(d["binder_names"]),
                                    d["kind"], numeral_defs)
        d["body_class"] = cls
        d["body_detail"] = detail
    return decls


def parse_print_targets(stripped: str, idx: LineIndex) -> list:
    out = []
    for m in PRINT_RE.finditer(stripped):
        out.append({"target": m.group(1), "line": idx.line_of(m.start())})
    return out


# --------------------------------------------------------------------------
# 4. joining print targets to declarations
# --------------------------------------------------------------------------

def join_targets(prints: list, decls: list) -> list:
    by_qual = {}
    by_short = {}
    for d in decls:
        by_qual.setdefault(d["qualified"], []).append(d)
        by_short.setdefault(d["short"], []).append(d)

    joined = []
    for p in prints:
        t = p["target"]
        rec = {"target": t, "line": p["line"], "match": "UNRESOLVED", "decl": None}
        if t in by_qual:
            cand = by_qual[t]
            rec.update(match="exact", decl=cand[0])
            if len(cand) > 1:
                rec["match"] = "ambiguous"
        else:
            short = t.split(".")[-1]
            if t in by_short:
                cand = by_short[t]
                rec.update(match="bare-name", decl=cand[0])
                if len(cand) > 1:
                    rec["match"] = "ambiguous"
            elif short in by_short:
                cand = by_short[short]
                rec.update(match="suffix", decl=cand[0])
                if len(cand) > 1:
                    rec["match"] = "ambiguous"
                if "_private." in t:
                    rec["match"] = "private-mangled"
            else:
                rec.update(match="UNRESOLVED")
        joined.append(rec)
    return joined


# --------------------------------------------------------------------------
# 5. gate-log parsing (optional join to the actual `#print axioms` outcome)
# --------------------------------------------------------------------------

GATE_LINE = re.compile(
    r"^'(?P<name>[^']+)' (?:(?P<clean>does not depend on any axioms)"
    r"|depends on axioms: \[(?P<ax>[^\]]*)\])")


def parse_gate_log(text: str) -> list:
    rows = []
    for ln in text.splitlines():
        m = GATE_LINE.match(ln.strip())
        if not m:
            continue
        rows.append({"name": m.group("name"),
                     "axiom_free": m.group("clean") is not None,
                     "axioms": [a.strip() for a in (m.group("ax") or "").split(",") if a.strip()]})
    return rows


# --------------------------------------------------------------------------
# 6. family inference
# --------------------------------------------------------------------------

def stem_of(name: str) -> str:
    return name.split("_")[0] if "_" in name else name


def infer_families(decls: list, joined: list):
    printed_quals = set()
    for r in joined:
        if r["decl"] is not None:
            printed_quals.add(r["decl"]["qualified"])
    fam = {}
    for d in decls:
        if d["kind"] not in ("theorem", "lemma"):
            continue
        s = stem_of(d["short"])
        rec = fam.setdefault(s, {"stem": s, "total": 0, "printed": 0})
        rec["total"] += 1
        if d["qualified"] in printed_quals:
            rec["printed"] += 1
    fams = sorted(fam.values(), key=lambda r: (-r["total"], -len(r["stem"]), r["stem"]))
    headline = fams[0] if fams else None
    return fams, headline


# --------------------------------------------------------------------------
# 7. whole-file analysis
# --------------------------------------------------------------------------

GENUINE_EXCLUDE = ("rfl", "iff-rfl", "self-decide")
SUBSTANTIVE_EXCLUDE = ("rfl", "iff-rfl", "self-decide", "numeral-decide",
                       "re-export", "trivial-term")


def analyse_text(raw: str, label: str, gate_text: str = None) -> dict:
    text = raw.replace("\r\n", "\n").replace("\r", "\n")
    stripped = strip_comments(text)
    idx = LineIndex(text)
    decls = parse_declarations(stripped, idx)
    prints = parse_print_targets(stripped, idx)
    joined = join_targets(prints, decls)
    hits = scan_forbidden(stripped, idx)
    fams, headline = infer_families(decls, joined)
    gate = parse_gate_log(gate_text) if gate_text else []
    gate_af = {r["name"] for r in gate if r["axiom_free"]}
    gate_all = {r["name"] for r in gate}

    by_qual = {}
    for d in decls:
        by_qual.setdefault(d["qualified"], d)

    printed_thms = 0
    genuine = 0
    substantive = 0
    genuine_af = 0
    substantive_af = 0
    class_hist = {}
    seen_targets = set()
    for r in joined:
        d = r["decl"]
        r["duplicate"] = r["target"] in seen_targets
        seen_targets.add(r["target"])
        if d is None:
            continue
        r["kind"] = d["kind"]
        r["body_class"] = d["body_class"]
        # the gate log prints fully-qualified names; the source may `#print
        # axioms <short-name>`, so join on the resolved declaration's qualified
        # name as well as on the literal target text.
        r["axiom_free"] = ((r["target"] in gate_af) or (d["qualified"] in gate_af)) if gate else None
        if r["duplicate"]:
            continue
        if d["kind"] not in ("theorem", "lemma"):
            continue
        printed_thms += 1
        cls = d["body_class"]
        class_hist[cls] = class_hist.get(cls, 0) + 1
        if cls not in GENUINE_EXCLUDE:
            genuine += 1
            if r["axiom_free"]:
                genuine_af += 1
        if cls not in SUBSTANTIVE_EXCLUDE:
            substantive += 1
            if r["axiom_free"]:
                substantive_af += 1

    total_thms = sum(1 for d in decls if d["kind"] in ("theorem", "lemma"))
    counts = {}
    for d in decls:
        counts[d["kind"]] = counts.get(d["kind"], 0) + 1

    prop_defs = [d for d in decls
                 if d["kind"] in ("def", "abbrev") and d["type"] == "Prop"]
    nat_defs = [d for d in decls
                if d["kind"] in ("def", "abbrev") and d["type"] == "Nat"]
    printed_defs = []
    for r in joined:
        d = r["decl"]
        if d is not None and d["kind"] in ("def", "abbrev", "instance", "structure", "class"):
            printed_defs.append({"target": r["target"], "line": d["line"],
                                 "kind": d["kind"], "name": d["short"],
                                 "type": d["type"], "axiom_free": r.get("axiom_free")})

    distinct = []
    seen = set()
    for p in prints:
        if p["target"] in seen:
            continue
        seen.add(p["target"])
        distinct.append(p["target"])

    gate_dupes = {}
    for r in gate:
        gate_dupes[r["name"]] = gate_dupes.get(r["name"], 0) + 1

    res = {
        "label": label,
        "version": VERSION,
        "md5": hashlib.md5(raw.encode("utf-8")).hexdigest(),
        "lines": text.count("\n"),
        "crlf": raw.count("\r\n"),
        "bytes": len(raw.encode("utf-8")),
        "decl_counts": counts,
        "total_theorems": total_thms,
        "forbidden": hits,
        "prints_total": len(prints),
        "prints_distinct": len(distinct),
        "duplicate_prints": [t for t in seen
                             if sum(1 for p in prints if p["target"] == t) > 1],
        "print_targets": joined,
        "families": fams,
        "headline_family": headline,
        "printed_theorems": printed_thms,
        "genuine": genuine,
        "substantive": substantive,
        "genuine_af": genuine_af if gate else None,
        "substantive_af": substantive_af if gate else None,
        "class_histogram": class_hist,
        "prop_defs": prop_defs,
        "nat_defs": nat_defs,
        "printed_non_theorems": printed_defs,
        "gate_log_rows": len(gate),
        "gate_log_names": len(gate_all),
        "gate_log_af": len(gate_af),
        "gate_log_duplicates": {k: v for k, v in gate_dupes.items() if v > 1},
        "gate_log_shorter_than_source": (len(gate) < len(prints)) if gate else None,
    }
    return res


def analyse_path(path: str, gate_log_dir: str = None) -> dict:
    with open(path, "rb") as fh:
        raw = fh.read().decode("utf-8", errors="replace")
    gate_text = None
    gate_path = None
    if gate_log_dir:
        stem = os.path.splitext(os.path.basename(path))[0]
        for cand in (os.path.join(gate_log_dir, stem + ".lean.log"),
                     os.path.join(gate_log_dir, stem + ".summary")):
            if os.path.isfile(cand):
                with open(cand, "rb") as fh:
                    gate_text = fh.read().decode("utf-8", errors="replace")
                gate_path = cand
                break
    res = analyse_text(raw, path, gate_text)
    res["gate_log_path"] = gate_path
    return res


# --------------------------------------------------------------------------
# 8. reporting
# --------------------------------------------------------------------------

def _yn(v):
    if v is None:
        return "n/a"
    return "yes" if v else "no"


def format_report(a: dict) -> str:
    L = []
    L.append("=== FILE  %s" % a["label"])
    L.append("    md5=%s  lines=%d  bytes=%d  crlf=%d"
             % (a["md5"], a["lines"], a["bytes"], a["crlf"]))
    c = a["decl_counts"]
    L.append("    declarations: " + "  ".join(
        "%s=%d" % (k, c[k]) for k in sorted(c)) if c else "    declarations: none")
    L.append("    theorem/lemma total: %d ; printed theorem/lemma targets: %d"
             % (a["total_theorems"], a["printed_theorems"]))
    f = a["forbidden"]
    bykind = {}
    for h in f:
        bykind[h["kind"]] = bykind.get(h["kind"], 0) + 1
    L.append("    forbidden-token scan (comment+string stripped): %d hit(s) %s"
             % (len(f), json.dumps({k: bykind[k] for k in sorted(bykind)}) if bykind else ""))
    for h in f:
        L.append("        line %-5d %-18s %s" % (h["line"], h["token"], h["kind"]))
    L.append("    #print axioms: %d statement(s), %d distinct name(s)"
             % (a["prints_total"], a["prints_distinct"]))
    if a["duplicate_prints"]:
        L.append("        DUPLICATE print targets (%d names printed more than once --"
                 " a naive `grep -c` double-counts them):" % len(a["duplicate_prints"]))
        for t in sorted(a["duplicate_prints"]):
            L.append("            " + t)
    L.append("    print targets -> source declaration kind / body class:")
    for r in a["print_targets"]:
        if r["decl"] is None:
            L.append("        line %-5d %-46s %-10s %-12s %s"
                     % (r["line"], r["target"], "?", r["match"], "<no source match>"))
            continue
        d = r["decl"]
        af = ""
        if r.get("axiom_free") is not None:
            af = "AF" if r["axiom_free"] else "axioms"
        L.append("        line %-5d %-46s %-10s %-12s body=%-14s %s%s"
                 % (r["line"], r["target"], d["kind"], r["match"], d["body_class"], af,
                    "  (duplicate print)" if r.get("duplicate") else ""))
    hf = a["headline_family"]
    if hf:
        pct = (100.0 * hf["printed"] / hf["total"]) if hf["total"] else 0.0
        L.append("    headline family prefix: '%s'  (%d theorem/lemma declarations)" % (hf["stem"], hf["total"]))
        L.append("        print coverage: %d/%d = %.1f%%" % (hf["printed"], hf["total"], pct))
    else:
        L.append("    headline family prefix: <none>")
    over = (100.0 * a["printed_theorems"] / a["total_theorems"]) if a["total_theorems"] else 0.0
    L.append("        all theorems printed: %d/%d = %.1f%%"
             % (a["printed_theorems"], a["total_theorems"], over))
    others = [r for r in a["families"] if not hf or r["stem"] != hf["stem"]]
    if others:
        L.append("        other families (decls, printed): "
                 + ", ".join("%s=%d/%d" % (r["stem"], r["printed"], r["total"]) for r in others[:10]))
    if a["genuine_af"] is not None:
        L.append("    genuine AXIOM-FREE theorems: %d  (of %d printed theorem targets;"
                 " = theorem/lemma AND log-AF AND body not rfl/Iff.rfl/decide-identical)"
                 % (a["genuine_af"], a["printed_theorems"]))
        L.append("        ignoring the axiom-free test (kind + body class only): %d of %d"
                 % (a["genuine"], a["printed_theorems"]))
    else:
        L.append("    genuine theorems (NO gate log supplied, so 'axiom-free' is not tested;"
                 " kind=theorem/lemma and body not rfl/Iff.rfl/decide-on-identical): %d of %d printed"
                 % (a["genuine"], a["printed_theorems"]))
    L.append("        stricter 'substantive' (also drops numeral-decide, re-exports, trivial-terms): %d of %d printed"
             " [AF: %s]" % (a["substantive"], a["printed_theorems"],
                            a["substantive_af"] if a["substantive_af"] is not None else "n/a"))
    L.append("        body-class histogram over printed theorems: %s"
             % json.dumps({k: a["class_histogram"][k] for k in sorted(a["class_histogram"])}))
    L.append("    open/accounting, NOT results: %d `def ... : Prop`, %d `def ... : Nat`"
             % (len(a["prop_defs"]), len(a["nat_defs"])))
    for d in a["prop_defs"] + a["nat_defs"]:
        pr = "printed" if any(r["decl"] is not None and r["decl"]["qualified"] == d["qualified"]
                              for r in a["print_targets"]) else "unprinted"
        L.append("        line %-5d %-34s : %-4s  %-10s %-8s body=%s"
                 % (d["line"], d["short"], d["type"], pr, d["kind"], d["body_class"]))
    if a["printed_non_theorems"]:
        L.append("    printed NON-theorems (a `#print axioms` line on these is not progress):")
        for p in a["printed_non_theorems"]:
            L.append("        line %-5d %-34s %-8s : %-10s %s"
                     % (p["line"], p["name"], p["kind"], p["type"],
                        "AF" if p["axiom_free"] else ("axioms" if p["axiom_free"] is not None else "")))
    if a["gate_log_rows"]:
        L.append("    gate log %s: %d line(s), %d distinct name(s), %d axiom-free"
                 % (a["gate_log_path"], a["gate_log_rows"], a["gate_log_names"], a["gate_log_af"]))
        if a["gate_log_duplicates"]:
            L.append("        DUPLICATE log names (%d distinct names appear more than once,"
                     " so `axiomfree=<n>` counts them %d times):"
                     % (len(a["gate_log_duplicates"]), 2))
            for t in sorted(a["gate_log_duplicates"]):
                L.append("            " + t)
        if a["gate_log_shorter_than_source"]:
            L.append("        WARNING: gate log has fewer lines than the source has `#print axioms`"
                     " statements -> possible `tail -N` truncation in the gate script")
    return "\n".join(L)


def table_row(a: dict) -> str:
    hf = a["headline_family"]
    fam = ("%s %d/%d" % (hf["stem"], hf["printed"], hf["total"])) if hf else "-"
    cov = ("%.0f%%" % (100.0 * a["printed_theorems"] / a["total_theorems"])) if a["total_theorems"] else "-"
    d = a["decl_counts"]
    return "%-46s %3d %3d %3d %3d  %-24s %5s %3d %3d %5s %2d" % (
        os.path.basename(a["label"]), a["prints_total"], a["prints_distinct"],
        d.get("theorem", 0) + d.get("lemma", 0), d.get("def", 0) + d.get("abbrev", 0),
        fam, cov, a["genuine"], a["substantive"],
        ("%d/%d" % (a["gate_log_af"], a["gate_log_names"])) if a["gate_log_rows"] else "-",
        len(a["forbidden"]))


TABLE_HEAD = ("%-46s %3s %3s %3s %3s  %-24s %5s %4s %4s %5s %2s"
              % ("file", "pr", "ds", "th", "df", "headline family p/t", "thm%",
                 "kgn", "sub", "AF", "fb"))
# Column legend (do not abbreviate these two as "gen" -- round 25 found that the
# old header `gen`/AF adjacency invited reading `gen` as "genuine axiom-free",
# which is the exact misreading this tool exists to detect):
#   pr  = #print axioms statements in source      ds = distinct print directives
#   kgn = kind+body-class genuine, axiom-free test IGNORED (a["genuine"])
#   sub = stricter substantive (drops numeral-decide, re-exports, trivial terms)
#   AF  = gate-log "does not depend on any axioms" rows / log names
#   The genuine AXIOM-FREE count is a["genuine_af"] and appears only in the
#   per-file detail line ("genuine AXIOM-FREE theorems: N"), never in this table.
#   fb  = forbidden-token hits in code after comment/string stripping


# --------------------------------------------------------------------------
# 9. self-tests
# --------------------------------------------------------------------------

SELF_TEST_SOURCES = {
    "comments": r'''
/-! module doc: `sorry` and `axiom` and `native_decide` must NOT be counted
    #print axioms fake_target
    /- nested /- deeper -/ still comment -/
-/
-- line comment with axiom and sorry
def real (n : Nat) : Nat := n   -- trailing comment
theorem t_ok : 1 + 1 = 2 := by decide
''',
    "strings": r'''
def s : String := "a -- not a comment, sorry, axiom"
theorem t : True := trivial
''',
    "namespace": r'''
namespace LangtonsAnt.Foo
theorem bar : 1 = 1 := rfl
namespace Baz
theorem qux : 2 = 2 := rfl
end Baz
theorem zap : 3 = 3 := rfl
end LangtonsAnt.Foo
''',
    "families": r'''
namespace F
theorem case85_a : True := trivial
theorem case85_b : True := trivial
theorem case85_c : True := trivial
theorem case85_d : True := trivial
theorem X85_r1 : True := trivial
theorem X85_r2 : True := trivial
def caseI85_step_open : Prop := ∀ n : Nat, n = n
def tally : Nat := 54
abbrev Alias (n : Nat) : Nat := n
theorem a84_ext_spec (t : Int) : t + 1 - 1 = t + 1 - 1 := rfl
theorem b84_spec (t : Int) : Iff True True := Iff.rfl
theorem cnt_ok : tally = 54 := by decide
theorem num_ok : (37 + 1 : Nat) = 38 ∧ (42 + 1 : Nat) = 43 := by decide
theorem id_ok : (59 : Nat) = 59 := by decide
theorem reexp : True := t_reexp_target
theorem t_reexp_target : True := trivial
theorem scan_ok : (List.range 4).length = 4 := by decide
theorem real_thm (n : Nat) : n + 0 = n := Nat.add_zero n
theorem ascribe_ok : (Foo.bar.lE : Int) = 2 := by decide
theorem free_dec (n : Nat) : n = n := by decide
#print axioms case85_a
#print axioms case85_a
#print axioms X85_r1
#print axioms caseI85_step_open
#print axioms a84_ext_spec
#print axioms cnt_ok
#print axioms num_ok
#print axioms id_ok
#print axioms reexp
#print axioms real_thm
#print axioms scan_ok
end F
''',
    "forbidden": r'''
axiom cheat : False
opaque hidden : Nat
theorem bad : False := sorry
theorem bad2 : False := sorryAx False
theorem bad3 : False := by admit
theorem bad4 : 2 + 2 = 4 := by native_decide
@[implemented_by other] def fast : Nat := 0
unsafe def danger : Nat := 0
theorem bad5 : 1 = 1 := Lean.ofReduceBool eq_true (by decide)
theorem fine : 1 = 1 := by decide
#print axioms fine
''',
    "crlf": "namespace C\r\ntheorem crlf_t : 1 = 1 := rfl\r\n#print axioms C.crlf_t\r\nend C\r\n",
}

_SELFTEST_COUNT = 0
_SELFTEST_FAILS = []


def _check(cond, label):
    global _SELFTEST_COUNT
    _SELFTEST_COUNT += 1
    if not cond:
        _SELFTEST_FAILS.append(label)


def _decl(a, short):
    for d in a["_decls"]:
        if d["short"] == short:
            return d
    return None


def _class_of(a, short):
    d = _decl(a, short)
    return d["body_class"] if d else None


def run_self_tests(verbose=False) -> int:
    global _SELFTEST_COUNT, _SELFTEST_FAILS
    _SELFTEST_COUNT = 0
    _SELFTEST_FAILS = []

    def an(name, gate_text=None):
        raw = SELF_TEST_SOURCES[name]
        a = analyse_text(raw, "<self-test:%s>" % name, gate_text)
        stripped = strip_comments(raw.replace("\r\n", "\n").replace("\r", "\n"))
        idx = LineIndex(raw)
        a["_decls"] = parse_declarations(stripped, idx)
        return a

    a = an("comments")
    _check(len(a["forbidden"]) == 0, "comments: no forbidden token from comments")
    _check(a["prints_total"] == 0, "comments: no #print axioms inside comments")
    _check(len(a["_decls"]) == 2, "comments: exactly 2 real declarations")
    _check(a["_decls"][0]["short"] == "real", "comments: first decl name")
    _check(a["_decls"][0]["body_class"] == "proof", "comments: def body is not a decide leaf")
    _check(a["md5"] != "", "comments: md5 computed")

    a = an("strings")
    _check(len(a["forbidden"]) == 0, "strings: string interior not scanned")
    _check(len(a["_decls"]) == 2, "strings: 2 declarations")

    a = an("namespace")
    _check(a["_decls"][0]["qualified"] == "LangtonsAnt.Foo.bar", "namespace: qualified bar")
    _check(a["_decls"][1]["qualified"] == "LangtonsAnt.Foo.Baz.qux", "namespace: nested qux")
    _check(a["_decls"][2]["qualified"] == "LangtonsAnt.Foo.zap", "namespace: pop restores prefix")

    a = an("families")
    hf = a["headline_family"]
    _check(hf is not None and hf["stem"] == "case85", "families: headline stem case85")
    _check(hf["total"] == 4, "families: case85 total 4")
    _check(hf["printed"] == 1, "families: case85 printed 1 (duplicate print collapses per decl)")
    _check(a["prints_total"] == 11 and a["prints_distinct"] == 10, "families: 11 prints / 10 distinct")
    _check(len(a["duplicate_prints"]) == 1, "families: one duplicated print target")
    _check(_class_of(a, "a84_ext_spec") == "rfl", "families: rfl body")
    _check(_class_of(a, "b84_spec") == "iff-rfl", "families: Iff.rfl body")
    _check(_decl(a, "no_such_declaration") is None, "families: unknown decl name -> None")
    _check(_class_of(a, "cnt_ok") == "self-decide",
           "families: n = 54 with same-file `def n : Nat := 54` is self-decide")
    _check(_decl(a, "cnt_ok")["body_detail"] == "identical operands",
           "families: numeral-def substitution hits identical operands")
    _check(_class_of(a, "num_ok") == "numeral-decide", "families: 37+1=38 is numeral-decide")
    _check(_class_of(a, "id_ok") == "self-decide", "families: 59=59 is self-decide")
    _check(_class_of(a, "reexp") == "re-export", "families: bare ident body is re-export")
    _check(_class_of(a, "ascribe_ok") == "const-decide",
           "families: a type ascription inside the goal is not a binder (B145 regression)")
    _check(_class_of(a, "free_dec") == "open-decide", "families: real decl binder -> open-decide")
    _check(_class_of(a, "scan_ok") == "const-decide", "families: list-length decide is const-decide")
    _check(_class_of(a, "t_reexp_target") == "trivial-term", "families: `trivial` is trivial-term, not re-export")
    _check(a["genuine"] == 6, "families: genuine = 6 (9 printed theorems minus rfl and two self-decide)")
    _check(a["printed_theorems"] == 9, "families: 9 distinct printed theorem/lemma targets")
    _check(a["substantive"] == 2, "families: substantive = 2 (scan_ok, real_thm)")
    _check(len(a["prop_defs"]) == 1 and a["prop_defs"][0]["short"] == "caseI85_step_open",
           "families: def : Prop inventoried")
    _check(len(a["nat_defs"]) == 2, "families: two `: Nat` definitions inventoried (tally, Alias)")
    _check({d["short"] for d in a["nat_defs"]} == {"tally", "Alias"},
           "families: Nat inventory names")
    _check(any(p["name"] == "caseI85_step_open" for p in a["printed_non_theorems"]),
           "families: printed def listed as non-theorem")
    _check(not any(p["name"] == "Alias" for p in a["printed_non_theorems"]),
           "families: unprinted abbrev not listed as a printed non-theorem")
    _check(a["nat_defs"][0]["type"] == "Nat", "families: Nat result type parsed")

    a = an("forbidden")
    kinds = sorted(h["kind"] for h in a["forbidden"])
    _check(kinds.count("sorry-term") == 3, "forbidden: sorry/sorryAx/admit = 3 hits")
    _check(kinds.count("axiom-decl") == 1, "forbidden: exactly 1 `axiom`")
    _check(kinds.count("opaque-decl") == 1, "forbidden: exactly 1 `opaque`")
    _check(kinds.count("native-decide") == 1, "forbidden: exactly 1 native_decide")
    _check(kinds.count("implemented-by") == 1, "forbidden: exactly 1 implemented_by")
    _check(kinds.count("unsafe") == 1, "forbidden: exactly 1 unsafe")
    _check(kinds.count("of-reduce-bool") == 1, "forbidden: exactly 1 Lean.ofReduceBool")
    _check(len(a["forbidden"]) == 9, "forbidden: 9 hits total")
    _check(all(h["token"] != "axioms" for h in a["forbidden"]),
           "forbidden: `#print axioms` keyword not counted as `axiom`")
    _check(parse_gate_log("'X.y' does not depend on any axioms")[0]["axiom_free"] is True,
           "gate log: AF line parsed")
    _check(parse_gate_log("'X.z' depends on axioms: [propext, Quot.sound]")[0]["axioms"]
           == ["propext", "Quot.sound"], "gate log: axiom list parsed")
    _check(parse_gate_log("=== banner ===") == [], "gate log: banner ignored")

    # gate-log join: log names are fully qualified, source prints may be bare;
    # the join must go through the resolved declaration name.
    gate = ("'F.real_thm' does not depend on any axioms\n"
            "'F.a84_ext_spec' does not depend on any axioms\n"
            "'F.a84_ext_spec' does not depend on any axioms\n")
    g = an("families", gate)
    _check(g["genuine_af"] == 1, "gate join: qualified log name + rfl exclusion -> 1 genuine AF")
    _check(g["substantive_af"] == 1, "gate join: substantive AF = 1")
    _check(g["gate_log_shorter_than_source"] is True,
           "gate join: log shorter than source print count is flagged (tail -N truncation)")
    _check(g["gate_log_duplicates"] == {"F.a84_ext_spec": 2},
           "gate join: duplicated log name reported")

    a = an("crlf")
    _check(a["crlf"] == 4, "crlf: 4 CRLF line ends detected in the raw input")
    _check(a["_decls"][0]["qualified"] == "C.crlf_t",
           "crlf: decl parsed through CRLF source")
    _check(a["prints_distinct"] == 1, "crlf: print target parsed")

    # stripper unit checks
    s = strip_comments("a /- x /- y -/ z -/ b -- c\nd")
    _check("x" not in s and "z" not in s and " b " in s, "strip: nested block comment removed")
    _check("c" not in s.split("d")[0].split("b")[1], "strip: line comment removed")
    _check(strip_comments('"-- not a comment"').count("--") == 0, "strip: string interior blanked")
    _check(len(strip_comments("abc")) == 3, "strip: offset preserving")
    _check(classify_decide_goal("(59 : Nat) = 59", set())[0] == "self-decide",
           "goal: (59 : Nat) = 59 with ascription is self-decide")
    _check(classify_decide_goal("n + 1 = 1 + n", {"n"})[0] == "open-decide",
           "goal: free variable -> open-decide")
    _check(classify_decide_goal("∀ n, n = n", set())[0] == "open-decide",
           "goal: universal -> open-decide")

    if verbose:
        print("self-tests: %d assertions, %d failed" % (_SELFTEST_COUNT, len(_SELFTEST_FAILS)),
              file=sys.stderr)
        for f in _SELFTEST_FAILS:
            print("  FAILED: " + f, file=sys.stderr)
    return len(_SELFTEST_FAILS)


# --------------------------------------------------------------------------
# 10. main
# --------------------------------------------------------------------------

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Mechanical #print axioms inflation/coverage audit for Lean 4 modules.")
    ap.add_argument("files", nargs="*", help=".lean files to audit")
    ap.add_argument("--gate-log-dir", default=None,
                    help="directory holding <stem>.lean.log / <stem>.summary from the gate")
    ap.add_argument("--json", action="store_true", help="emit JSON instead of text")
    ap.add_argument("--self-test", action="store_true", help="run the self-tests and exit")
    ap.add_argument("--table", action="store_true", help="also print the one-row-per-file table")
    ap.add_argument("--quiet", action="store_true", help="suppress per-file detail, print only the table")
    args = ap.parse_args(argv)

    fails = run_self_tests(verbose=args.self_test)
    if fails:
        print("SELF-TESTS FAILED (%d of %d assertions)" % (fails, _SELFTEST_COUNT), file=sys.stderr)
        return 2
    if args.self_test:
        print("self-tests: %d assertions passed" % _SELFTEST_COUNT)
        return 0
    if not args.files:
        ap.print_help()
        return 1

    results = []
    for path in args.files:
        if not os.path.isfile(path):
            print("missing file: %s" % path, file=sys.stderr)
            return 3
        results.append(analyse_path(path, args.gate_log_dir))

    print("audit_print_coverage.py v%s  --  self-tests: %d assertions passed"
          % (VERSION, _SELFTEST_COUNT), file=sys.stderr)

    if args.json:
        print(json.dumps(results, indent=2, sort_keys=True, ensure_ascii=False))
        return 0

    if not args.quiet:
        for a in results:
            print(format_report(a))
            print()
    if args.table or args.quiet or len(results) > 1:
        print("--- summary table ---")
        print(TABLE_HEAD)
        for a in results:
            print(table_row(a))
    return 0


if __name__ == "__main__":
    sys.exit(main())
