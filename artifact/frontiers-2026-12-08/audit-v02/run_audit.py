#!/usr/bin/env python3
"""
run_audit.py -- one-command driver for the Zenodo v0.2 four-check audit gate.

Checks performed (all under the pure Lean 4 kernel, no Mathlib, no `sorry`,
no `axiom`, no `native_decide`):

  1. Compile `NonVacuityWitnesses.lean`  (exit 0 required).
  2. Compile `Audit.lean`                 (exit 0 required), capturing the
     `#check` + `#print axioms` sweep.
  3. Parse every `#print axioms` result; the only acceptable axioms are
     `propext`, `Quot.sound`, `Classical.choice`.  `sorryAx` and
     `Lean.ofReduceBool` are automatic failures.
  4. Comment-stripped textual grep of every audited `.lean` file for
     `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`.
  5. Write `audit_report_v02.md`.

Exit code is 0 iff every check passes.
"""

import datetime
import os
import pathlib
import re
import subprocess
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent.parent
AUDIT = REPO / "scratch-codex" / "audit-v02"

LEAN = REPO / "tools" / "lean-4.36.0-windows" / "bin" / "lean.exe"
LEANLIB = REPO / "tools" / "lean-4.36.0-windows" / "lib" / "lean"
LAKELIB = REPO / ".lake" / "build" / "lib" / "lean"

PERSIST_DIRS = [
    REPO / "scratch-codex" / "persist-a-width",
    REPO / "scratch-codex" / "persist-b",
    REPO / "scratch-codex" / "persist-bprime",
    REPO / "scratch-codex" / "persist-c",
]

# persist-d keeps its `.olean` files in per-round subdirectories; they must
# precede the root so that e.g. `Structural32` resolves to `olean32/` rather
# than to the `.lean` source in the root (which has no co-located `.olean`).
PERSIST_D_SUBDIRS = [
    "olean33", "olean34", "olean34t", "olean35a3b",
    "olean32", "olean31", "olean30", "olean29",
]
PERSIST_D = REPO / "scratch-codex" / "persist-d"

# The headline modules audited (their `.lean` sources are textually scanned).
AUDITED_SOURCES = [
    AUDIT / "NonVacuityWitnesses.lean",
    AUDIT / "Audit.lean",
    REPO / "scratch-codex" / "persist-a-width" / "A221SpinSym.lean",
    REPO / "scratch-codex" / "persist-a-width" / "A222Survivors.lean",
    REPO / "scratch-codex" / "persist-b" / "S46Struct.lean",
    REPO / "scratch-codex" / "persist-b" / "S47Sum.lean",
    REPO / "scratch-codex" / "persist-bprime" / "BP66Witness44.lean",
    REPO / "scratch-codex" / "persist-c" / "Round70NoStart.lean",
    REPO / "scratch-codex" / "persist-c" / "Round70Escape.lean",
    REPO / "scratch-codex" / "persist-c" / "Round71NonThetaConfined.lean",
    REPO / "scratch-codex" / "persist-d" / "Structural33Pot.lean",
    REPO / "scratch-codex" / "persist-d" / "Structural34Q1.lean",
    REPO / "scratch-codex" / "persist-d" / "Structural35A3B.lean",
]

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "ofReduceBool"}


def lean_path(include_audit: bool = False) -> str:
    dirs: list[pathlib.Path] = []
    if include_audit:
        dirs.append(AUDIT)
    dirs.extend(PERSIST_DIRS)
    dirs.extend(PERSIST_D / s for s in PERSIST_D_SUBDIRS)
    dirs.append(PERSIST_D)
    dirs.append(LAKELIB)
    dirs.append(LEANLIB)
    return os.pathsep.join(str(d) for d in dirs)


def run_lean(src: pathlib.Path, out_olean: pathlib.Path) -> tuple[int, str]:
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_path(include_audit=(src.name == "Audit.lean"))
    cmd = [str(LEAN), "-o", str(out_olean), str(src)]
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env,
                          timeout=900, encoding="utf-8", errors="replace")
    output = (proc.stdout or "") + (proc.stderr or "")
    return proc.returncode, output


def parse_axiom_results(raw: str) -> list[tuple[str, list[str]]]:
    """Return [(name, [axiom, ...])] from a `#print axioms` sweep.

    `#print axioms` prints either
        'NAME' depends on axioms: [a, b, c]
    or
        'NAME' does not depend on any axioms
    The axiom list may wrap across lines.
    """
    text = raw.replace("\r\n", "\n")
    dep = re.compile(r"'([^']*)' depends on axioms: \[(.*?)\]", re.DOTALL)
    nodep = re.compile(r"'([^']*)' does not depend on any axioms")
    events: list[tuple[int, str, list[str]]] = []
    for m in dep.finditer(text):
        axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
        events.append((m.start(), m.group(1), axioms))
    for m in nodep.finditer(text):
        events.append((m.start(), m.group(1), []))
    events.sort(key=lambda e: e[0])
    return [(name, axioms) for _, name, axioms in events]


def strip_lean_comments(text: str) -> str:
    """Strip Lean `/- ... -/` (nesting) and `--` line comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth > 0:
            if text[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        else:
            if text[i:i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i:i + 2] == "--":
                j = text.find("\n", i)
                i = n if j == -1 else j
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


FORBIDDEN_PATTERNS = {
    "sorry": re.compile(r"\bsorry\b"),
    "axiom": re.compile(r"\baxiom\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"\bextern\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
}


def scan_source(path: pathlib.Path) -> list[str]:
    hits: list[str] = []
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return [f"unreadable: {exc}"]
    code = strip_lean_comments(text)
    for token, pat in FORBIDDEN_PATTERNS.items():
        if pat.search(code):
            hits.append(token)
    return hits


def main() -> int:
    out_lines: list[str] = []
    failures: list[str] = []

    stamp = datetime.datetime.now().isoformat(timespec="seconds")

    def emit(line: str = "") -> None:
        out_lines.append(line)

    emit("# Zenodo v0.2 Four-Check Audit Report")
    emit()
    emit(f"- Generated: {stamp}")
    emit(f"- Toolchain: Lean 4.36.0 ({LEAN.name})")
    emit(f"- Workspace: `{AUDIT}`")
    emit()

    # ---- Check 1 & 2: compile the two files -------------------------------
    nvw_olean = AUDIT / "NonVacuityWitnesses.olean"
    audit_olean = AUDIT / "Audit.olean"

    emit("## 1. Compilation")
    emit()
    audit_output = ""
    for label, src, olean in [
        ("NonVacuityWitnesses.lean", AUDIT / "NonVacuityWitnesses.lean", nvw_olean),
        ("Audit.lean", AUDIT / "Audit.lean", audit_olean),
    ]:
        rc, output = run_lean(src, olean)
        if src.name == "Audit.lean":
            audit_output = output
        ok = rc == 0
        emit(f"- `{src.name}`: {'PASS' if ok else 'FAIL'} (lean exit {rc})")
        if not ok:
            failures.append(f"compilation of {src.name} failed")
            emit("```")
            emit(output[-4000:])
            emit("```")
        emit()

    if failures:
        emit("## Verdict: FAIL")
        emit()
        for f in failures:
            emit(f"- {f}")
        report = AUDIT / "audit_report_v02.md"
        report.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
        print(f"FAIL: {report}")
        return 1

    # ---- Check 3: axiom sweep ----------------------------------------------
    axiom_results = parse_axiom_results(audit_output)

    emit("## 2. Axiom sweep (`#print axioms`)")
    emit()
    emit(f"- Theorems audited: {len(axiom_results)}")
    bad: list[tuple[str, list[str]]] = []
    for name, axioms in axiom_results:
        if not axioms:
            continue
        offending = [a for a in axioms
                     if a in FORBIDDEN_AXIOMS or a not in ALLOWED_AXIOMS]
        if offending:
            bad.append((name, offending))
    if bad:
        for name, axioms in bad:
            failures.append(f"forbidden axioms on {name}: {axioms}")
            emit(f"- FAIL `{name}` -> {axioms}")
    else:
        emit(f"- All {len(axiom_results)} theorems depend only on "
             f"{sorted(ALLOWED_AXIOMS)} (or on no axioms).")
    emit()

    # Detailed axiom lines for the report.
    emit("### Axiom details")
    emit()
    emit("```text")
    for name, axioms in axiom_results:
        if axioms:
            emit(f"{name} -> {axioms}")
        else:
            emit(f"{name} -> (no axioms)")
    emit("```")
    emit()

    # ---- Check 4: textual backdoor scan --------------------------------------
    emit("## 3. Textual backdoor scan (comment-stripped)")
    emit()
    emit("Patterns: `sorry`, `axiom`, `native_decide`, `implemented_by`, "
         "`extern`, `unsafe`.")
    emit()
    scan_fail = False
    for src in AUDITED_SOURCES:
        hits = scan_source(src)
        rel = src.relative_to(REPO)
        if hits:
            scan_fail = True
            failures.append(f"{rel} contains: {', '.join(hits)}")
            emit(f"- FAIL `{rel}` -> {', '.join(hits)}")
        else:
            emit(f"- PASS `{rel}`")
    emit()

    if failures:
        emit("## Verdict: FAIL")
        emit()
        for f in failures:
            emit(f"- {f}")
    else:
        emit("## Verdict: PASS")
        emit()
        emit("All four checks passed with zero forbidden axioms "
             "(`sorryAx`, `Lean.ofReduceBool`) and zero unsafe/extern backdoors.")

    report = AUDIT / "audit_report_v02.md"
    report.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
    print(f"{'PASS' if not failures else 'FAIL'}: {report}")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
