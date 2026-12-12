LANE=F8 FILE=scripts/gate_round29.py

# ROUND 29 — lane F8: private declarations, stale summaries, stale self-tests

**Object.** `scripts/gate_round29.py`, a stdlib-only Python 3 gate. **Motivation.** Round 28
closed the `sorryAx` and missing-`EXIT=` holes, then exposed three further defect classes:
a `private theorem` that can never be audited, a `.summary` left over from a revision that no
longer exists, and a self-test that encodes a byte count or md5 of a moved artifact. This lane
turns each into a named, structural result.

**Files written, and only these:** `scripts/gate_round29.py` (1 860 lines, md5
`05ddac1967dbf6a85d95afeef9dc5c8b`), `research/GATE_TOOL_ROUND29.md` (this file), and the
`/tmp/gate29-*` archives used for the measurements below. `scripts/gate_round28.py` and
`research/GATE_TOOL_ROUND28.md` were not touched; no `.lean` file was opened for writing; no
`lake build`, no network, no git commit.

---

## 1. Run it

```bash
cd /root/langtonsant

# the seven round-29 validation artifacts (default when no module is named)
python3 scripts/gate_round29.py

# one module, or several
python3 scripts/gate_round29.py --module scratch-codex/persist-b/S99StaircaseNetXWitness.lean
python3 scripts/gate_round29.py --modules a.lean b.lean c.lean --archive /tmp/g

# controls only
python3 scripts/gate_round29.py --selftest

# stale-summary class S, read-only then renamed
python3 scripts/gate_round29.py --stale research/gate-logs-2026-12-10-round28
python3 scripts/gate_round29.py --stale DIR --fix-move

# re-audit a directory of summaries, and audit another tool's selftest
python3 scripts/gate_round29.py --reaudit research/gate-logs-2026-12-10-round28
python3 scripts/gate_round29.py --selftest-audit scripts/some_selftest.py
```

`--module` and `--modules` are independent of the default list; the default is only a
convenience, never the only mode. `LEAN_PATH` is set **inside** the tool to
`.lake/build/lib/lean` plus the five `persist-*` directories. Every compile goes through
`/usr/local/bin/lean -M1536 -DwarningAsError=true -o <archive>/<Name>.olean`. The archive
default is `/tmp/gate29-archive`, so a plain run does not write into the repository.

Exit code `0` only when every module is `PASS`, `SELFTEST_PASS` is full, and the tool's own
AST audit is clean. The measured run below exits `1` because five of the seven modules are not
plain `PASS`; that is the intended result, not a crash.

---

## 2. The three new classes

### 2.1 Class P — `private theorem` / `private lemma` coverage hole

Lean cannot address a private declaration with `#print axioms`: both the mangled name
`_private.<module>.<n>.<name>` and the guillemet form return `unknownIdentifier`. A private
helper is therefore permanently outside the axiom audit. Round 28 could see the private flag
but still returned `PASS_PARTIAL`; that was not enough.

Round 29 counts `private theorem` and `private lemma` declarations, emits
`PRIVATE_DECLS=<n>` and `private_names=...` in the `.summary`, and makes the verdict
`REJECTED_PRIVATE_DECL` whenever `n > 0`. `PASS` and `PASS_PARTIAL` are unreachable for such
a module. The count is taken from the blanked source view, so a private theorem in a comment
or docstring cannot inflate it.

**Measured evidence.** `S98BotOccupiedWordCharacterization` has exactly four private
theorems, all unprinted: `downDepartures_even_layer_split`, `filter_or_length_of_disjoint`,
`inDir_vertical_of_even_layer`, `outDir_down_iff_on_even`. Round 28 called this
`PASS_PARTIAL`; round 29 says `REJECTED_PRIVATE_DECL` with `PRIVATE_DECLS=4`.
`S97RankParityBPlusTwoFour` has one private theorem, `en_gate_black`, and is likewise
rejected (`PRIVATE_DECLS=1`). The self-test has a separate two-declaration fixture
(`private theorem` + `private lemma`) that must yield the same class.

### 2.2 Class S — stale summary / trap

The concrete trap was a `CaseI91SeventeenthFamilyClasses.summary` dated 02:49 that recorded
`md5 0b34fae7`, `EXIT=1`, `prints=0`: the failure record of a revision that no longer existed,
sitting next to the repaired 166 KB source. Any later lane reading it would conclude that the
live head fails.

A summary is now a gate record only if its recorded md5 (or 8–32 hex prefix) matches the
actual source md5 **and** its recorded `lines=`/`LINES=` matches the actual source line count.
Otherwise it is `STALE_SUMMARY`. The reader checks the bytes on disk, not the prose. The old
`DRIFT a->b` label is retained in the stale row and in `--reaudit`.

`--fix-move` is the only destructive-looking option and it is a rename, never a delete or an
edit: `<base>.STALE.<UTC>.summary`, with a numeric suffix if that name exists. The tool prints
the old and new paths and `BYTES_PRESERVED=yes|NO`.

**Measured evidence on the real round-28 archive** (read-only scan):

```
CaseI91SeventeenthFamilyClasses.PRE_SPLIT_0249_FAILURE.summary
  recorded md5 0b34fae7   actual 9a3470105dc5d4962238041cb8bc23b8
  recorded lines -        actual 2352
  state STALE_SUMMARY     why md5 0b34fae7 != 9a3470105dc5d4962238041cb8bc23b8
STALE_SCAN: 14 summary file(s): stale_summary=1 moved=0
```

On a `/tmp` copy, `--fix-move` renamed it to
`...PRE_SPLIT_0249_FAILURE.STALE.20261209T235918Z.summary`; the summary bytes before and after
had the same md5 `0abef664c788e461cd146c535bbda0c4`. The repository copy was not moved.

### 2.3 Class T — stale self-test

Round 27's `T9` asserted `60 != 71` theorems in the head module. After the split the head has
60, so the assertion fails forever and will be read as "the artifact broke". The same hazard
applies to a test that hard-codes a byte count or an md5.

`selftest_artifact_refs()` parses the test source and reports 32-hex literals, md5-looking
string comparisons, and integer comparisons ≥ 100 in a segment that mentions
`bytes`/`size`/`lines`. The tool runs it on its own `selftest` function and prints
`SELFTEST_ENCODES_ARTIFACT=<n>`; a non-zero count fails the run. `--selftest-audit PATH` runs
the same detector on another tool.

**Measured evidence.** The tool's own run prints `SELFTEST_ENCODES_ARTIFACT=0`. The negative
fixture (not in the repository) contains `md5_of(p) == "0b34fae7"`, `n_bytes == 17414`, and
`lines == 339`; the detector returns three references of the two expected kinds. The
self-test asserts both directions, so the detector cannot pass vacuously.

---

## 3. Carried forward from round 28, unchanged in intent

* `SORRYAX_IN_LOG` greps the **compile log**, never the source, and is an unconditional
  `FAIL`; the offending declaration names are printed.
* The class-8 control is a real six-line `/tmp` module whose source contains no `sorry` token
  but whose log emits `'demo_recovers' depends on axioms: [sorryAx]`. The self-test compiles
  it and requires `FAIL` **by the name `demo_recovers`**.
* `REJECTED_NO_EXIT`: an anchored `EXIT=` is mandatory; a summary without it is refused.
* `DRIFT a->b` is still computed and displayed; stale summaries now take the named
  `STALE_SUMMARY` state instead of being silently re-labelled.
* `UNPRINTED` is theorem- and `def:Prop`-separated; an unprinted obligation is
  `PASS_PARTIAL`, never `PASS`.
* `FOREIGN_FORMAT`: a summary written by another lane is classified, never converted into a
  verdict.
* Both `INDEX.tsv` and `INDEX.LANE-F8.tsv` are written, byte-identically.
* A missing `.lean` is `FAIL`, never a skip. `MD5_STABLE=no`, `memcap>0`, `maxerrors>0`,
  `errors>0`, and a 0-byte log are all hard `FAIL`/`UNVERIFIED` states.

Two round-28 counters were made decision-bearing in round 29: `native_decide`/
`sorryAx`/`Lean.ofReduceBool`/`implemented_by` in code now gives
`REJECTED_FORBIDDEN_SOURCE`, and a source-declared `axiom` gives `REJECTED_CUSTOM_AXIOM`.
Round 28 recorded those tokens but did not fail on them.

---

## 4. Self-test inventory

Printed on every run:

```
SELFTEST_PASS=51/51  (positive=25 negative=26)
AST_AUDIT_OK=yes
SELFTEST_ENCODES_ARTIFACT=0
```

**Positive (25).** Synthetic `[propext, sorryAx]` row parsed and named; `SORRYAX_IN_LOG`
counts and names it; a wrapped 3-line axiom list joins to one row; `does not depend on any
axioms`; error/warning/memcap/maxErrors counters; `def : Prop` is a def; `def f : Nat → Prop`
is not `Prop`-headed; `private theorem` and `private lemma` both recognised; theorem/lemma
recognised; comments/docstrings produce no declarations; namespace qualification; print
directives resolved; theorem coverage measured honestly; CRLF twin parses identically; clean
record is `PASS`; summary round-trip; `PRIVATE_DECLS=2` with names; deterministic
`render_summary`/`index_row`; a matching summary is not stale; wrong md5 -> stale; wrong
lines -> stale; `--fix-move` name and byte preservation; artifact detector finds md5/count
references; own selftest encodes zero artifacts; AST audit finds exactly one sanctioned
`subprocess.run` and zero socket/urllib/requests/shutil calls.

**Negative (26).** No `EXIT=`; non-numeric `EXIT=`; `sorryAx` in log with `EXIT=0`;
unprinted theorem; unprinted theorem -> `PASS_PARTIAL`; unprinted `def:Prop` ->
`PASS_PARTIAL`; errors with `EXIT=0`; memcap with `EXIT=0`; missing `.lean`; md5 drift; a
truncated axiom row; an unprintable declaration (print target with no axiom row); 0-byte log; non-vacuous CRLF control; private theorem module ->
`REJECTED_PRIVATE_DECL`; `def : Prop` cannot be counted as a theorem to buy `PASS`; source
`native_decide` -> `REJECTED_FORBIDDEN_SOURCE`; custom `axiom` -> `REJECTED_CUSTOM_AXIOM`;
synthetic log `sorryAx` with clean source -> `FAIL` and `demo_recovers`; real Lean class-8
module -> `FAIL` and `demo_recovers`; wrong md5 summary -> `STALE_SUMMARY`; wrong line count
summary -> `STALE_SUMMARY`; a non-stale summary is not moved; stale self-test fixture ->
`SELFTEST_ENCODES_ARTIFACT`; no-`EXIT` summary -> `REJECTED_NO_EXIT`; foreign summary ->
`FOREIGN_FORMAT`.

All fixtures are created under `tempfile.TemporaryDirectory()`; none is written into the
repository.

**Determinism.** Two consecutive full runs on the same seven modules produced byte-identical
`INDEX.LANE-F8.tsv` and byte-identical per-module `.summary` files (verified with `cmp`). The
only growing file is `<Name>.attempts.log`, which is append-only evidence by design and is not
a report.

---

## 5. Real-module table (actual output, not a prediction)

Archive `/tmp/gate29-real`; every row has `EXIT=0`, 0 errors, 0 warnings, 0 cap hits,
`SORRYAX_IN_LOG=0`, and `md5_before == md5_after`.

| module | md5 | printed/total | def:Prop printed | `PRIVATE_DECLS` | verdict |
| :--- | :--- | :-: | :-: | --: | :--- |
| `S96PrunerSurvivorCompleteness` | `8314909d…` | 7/7 | 0/2 | 0 | **PASS_PARTIAL** |
| `S97RankParityBPlusTwoFour` | `8c376cb8…` | 11/12 | 1/1 | **1** | **REJECTED_PRIVATE_DECL** |
| `S98BotOccupiedWordCharacterization` | `7e96c129…` | 11/15 | 0/1 | **4** | **REJECTED_PRIVATE_DECL** |
| `S99StaircaseNetXWitness` | `c34a2736…` | 16/16 | 0/0 | 0 | **PASS** |
| `A295CutFreenessWidthStructure` | `021b511a…` | 27/27 | 0/1 | 0 | **PASS_PARTIAL** |
| `Round138RankOneEvenSeparationGate` | `c2230479…` | 15/15 | 0/2 | 0 | **PASS_PARTIAL** |
| `CaseI92SeventeenthFamilyWitness` | `d292fdd7…` | 9/9 | 0/0 | 0 | **PASS** |

Read against the commission's prose:

* `S99` is a full `PASS` at 16/16 with no private declaration — **matches**.
* `S98` is rejected for exactly four private declarations — **matches**.
* `S97` is **rejected**, not merely partial, because it has one private theorem
  (`en_gate_black`); this is the new class P doing its job.
* `A295` and `R138` are `PASS_PARTIAL` for unprinted `def : Prop` obligations
  (`CutFreeBelow`; `EvenSep` and `ThirdTraversal`).
* `S96` is `PASS_PARTIAL` for two open `def : Prop` obligations, not a full `PASS`.
* `CaseI92` is a full `PASS` at 9/9; it was not in the prose expectation list.

The tool therefore agrees with the prose on `S99` and `S98`, and **disagrees loudly on
`S97`**: one private theorem is enough to reject, and the tool outranks the prose here.

---

## 6. What this tool cannot see

`PASS` means *the kernel accepted this file, with this source md5, these axiom rows, no
forbidden source token, and a print row for every theorem and every `def : Prop`* — it says
nothing about whether the statement is the lemma the round wanted, it cannot detect a false
theorem, it cannot see a theorem that should exist but was never written, it trusts whatever
`.olean` files `LEAN_PATH` resolves at that second, and its stale-summary and stale-self-test
checks are source/byte heuristics: a summary with no recorded md5 and no recorded line count,
or a test that hides its artifact constant behind a variable, is outside their field of view.
