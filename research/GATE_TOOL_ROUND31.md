FILE=scripts/gate_round31.py LANE=F8 SELFTEST=OK ALL_PASS=5/5 md5=d6d4926f64e34623e211529e6076650d

# GATE_TOOL_ROUND31 — an independently recomputable audit of the round-30 gate archive

Round 31, lane F8. Script: `scripts/gate_round31.py` (1280 lines,
md5 `d6d4926f64e34623e211529e6076650d`, `md5sum` reproduces it).
Archive audited: `research/gate-logs-2026-12-10-round30/`.
Owned files for this lane: this report and that script, nothing else. No `.lean`
file was edited, `scripts/gate_round30.py` was not touched, no `lake` command was
run, and nothing was compiled.

**What this report is.** A byte-level recomputation of the arithmetic in the
round-30 Lead's hand gate. The round-30 gate was a *hand* gate: a human read
compile logs, counted `depends on axioms` rows, and wrote the counts into
`.summary` files. Those counts are attestations. This tool recounts every
one of them from the bytes and prints what it counted, so a third party can
re-derive the table without trusting anyone's arithmetic.

**What this report is not.** It is not a proof of any theorem, not a
replacement for the Lead's mathematical gate, and no statement below should be
read as "the mathematics was verified". `PASS` in this tool means exactly:
*a log of this name exists at these bytes, carries exactly one axiom row per
`#print axioms` target in the source at this md5, contains no `sorryAx`, the
source carries no forbidden construct once comments are stripped, and the
`.summary` declares `EXIT=0` for this source md5*. Nothing more.

---

## 1. The problem this tool exists for

Three specific failure modes have already bitten this campaign, and each has a
control in this tool:

1. **`grep sorry` on a source file is wrong in both directions.** All five
   round-30 modules carry a *prose* header listing the forbidden tokens. Raw
   scanning marks **15 lines** as violations across the five files; after
   removing comments correctly the count is **0**. Measured by the script:

   ```
   A297CutFreeDensityThreePoints        raw_lines_hit=1   after_strip=0
   BP144TurnAnglePopcountIdentity       raw_lines_hit=2   after_strip=0
   S103SurvivorPopcountParity           raw_lines_hit=3   after_strip=0
   S104TraceDriftConcatSplit            raw_lines_hit=5   after_strip=0
   Round140RankUsedFiniteWindowGate     raw_lines_hit=4   after_strip=0
   TOTAL raw_lines_hit=15 after_strip=0
   ```

   Conversely a naive comment stripper that mishandles `'-'` or a `"…"`
   literal can *hide* a real `sorry`. Both directions are asserted
   (`neg_docstring_header_like_the_real_modules` vs
   `pos_string_literal_does_not_shield_real_sorry`).

2. **`sorryAx` is a log fact, not a source fact.** A source may contain no
   `sorry` and still have a theorem whose axiom list is `[sorryAx]` (a
   downstream `sorry` in an import). The tool counts `sorryAx` in the **log**
   only and never accepts a source scan as a substitute. `sorryAx` in a log is
   `FAIL`, unconditionally.

3. **A `def … : Prop` is not a theorem.** Round 29 shipped a nullary regex that
   could not see `def s102_decides (m P : Nat) (w : Nat → Bool) : Prop := …`.
   This tool parses declaration heads structurally: the result type is the text
   after the **last depth-0 `:`** of the head, so binder groups — including any
   `:` and `→` inside them — never contaminate the type text. Both the
   parameterised and bare forms are fixed regression cases (§4).

---

## 2. Usage

```
python3 scripts/gate_round31.py --self-test      # 47 controls; prints SELFTEST=OK
python3 scripts/gate_round31.py --all            # audit the 5 manifest modules
python3 scripts/gate_round31.py --all --self-test
python3 scripts/gate_round31.py --fix-move       # relocate out-of-manifest records (idempotent)
python3 scripts/gate_round31.py --fix-move --dry-run
python3 scripts/gate_round31.py --fix-move --min-age 0
python3 scripts/gate_round31.py --scan path/to/File.lean
python3 scripts/gate_round31.py --strip path/to/File.lean     # show the stripper's output
python3 scripts/gate_round31.py --module S104TraceDriftConcatSplit
python3 scripts/gate_round31.py --all --manifest 'Name=path.lean,Name2=path2.lean'
```

Exit code: `0` only when `--all` ends `ALL_PASS` **and** every control passed
when a self-test was requested, and no module is missing. Read-only by default.

The **manifest** is five `(module, source path)` pairs. Every path was copied
from the archive's own `.summary` `module:` field and then corroborated by md5
(source md5 == summary md5) — never pattern-completed from a name prefix. Round
30's tool shipped a six-row table of *fabricated* filenames
(`S103BotLayerFluxWitness`, `S104SubwordTransport`, …, all non-existent); this
tool's manifest is self-tested for existence
(`reg_manifest_path_exists_*`) and cross-checked against the source md5 each run.

---

## 3. Verdict semantics (the four names, computed, never asserted)

Per module, severity lattice `PASS < PASS_PARTIAL < REJECTED < FAIL`; the run
verdict is the worst module:

| aggregate | when |
| :--- | :--- |
| `ALL_PASS` | every present module is `PASS` |
| `PARTIAL_PRESENT` | worst is `PASS_PARTIAL` |
| `REJECTED_PRESENT` | worst is `REJECTED` |
| `FAIL` | any module `FAIL`, or no module present (fail-closed) |

Triggers, in the order the code applies them:

**FAIL** — log missing; log 0 bytes; `sorryAx` in the log; an `error:` line in
the log; `printed == 0`; `printed < targets` (a `#print axioms` target with no
axiom row); `printed > targets` (fabricated/extra rows); a `#print axioms NAME`
with no row for `NAME` even when the counts happen to agree; any of `sorry`,
`admit`, custom `axiom`, `opaque`, `native_decide`, `Lean.ofReduceBool`,
`unsafe`, `implemented_by` in the **comment-stripped** source; declared
`EXIT ≠ 0`; md5 drift between `.summary` and the source.

**REJECTED** — no `.summary`; summary without a `module:` line, or `module:`
not equal to the manifest path (`FOREIGN_FORMAT`); summary without `EXIT=`
(`REJECTED_NO_EXIT`); `private theorem`/`private lemma` (addressable only
inside its own module, so a coverage number counting it is inflated — this is
the round-30 justification, kept, with the *reason* corrected); `^#print axioms`
and `#print axioms` counts disagreeing; the summary's own declared
`printed`/`targets`/`def:Prop`/`private` numbers disagreeing with the
measurement (`SUMMARY_*_DRIFT`).

**PASS_PARTIAL** — everything above is clean, but the source contains a
`def … : Prop` (parameterised or bare). A `def : Prop` is a proposition-shaped
*definition*, not a theorem; nothing is printed for it and nothing about it is
proved. `S102`'s `s102_decides` is the canonical case.

The **basis triple** printed for every module is
`(EXIT, printed/targets, inhabited_witness)`:

* `EXIT` is **transcribed from the `.summary`** and printed as
  `EXIT=<n>(declared)`. This tool does not compile, so EXIT is *declared*, not
  observed. It is never presented as a measurement.
* `printed` = rows counted in `<M>.lean.log` matching `depends on axioms` **plus**
  rows matching `does not depend on any axioms` (disjoint phrase sets, by
  construction). `targets` = lines counted in the comment-stripped source that
  start at column 0 with `#print axioms`. Rows that are neither (e.g. the two
  `def … :=` lines at the top of the S105 log, which are `#print` output of
  definitions) are reported as extras, not counted as printed.
* `inhabited_witness` = axiom rows whose declaration basename matches
  `witness|inhabited|nonvacuous`, with the sub-count whose axiom list is `[]`
  (the strongest form: axiom-free non-vacuity). This is a count of *named
  witness theorems in the log*, not an inspection of their statements.

---

## 4. Self-test: 47 controls, `SELFTEST=OK`

`python3 scripts/gate_round31.py --self-test` printed
`SELFTEST_POS=21/21 SELFTEST_NEG=18/18 SELFTEST_REG=8/8`,
`SELFTEST_PASS=47/47`, `SELFTEST=OK`. 21 positive controls (must be caught),
18 negative controls (must stay clean), 8 regression/manifest controls.
Every row below is verbatim from that run.

| # | kind | control | result | measured detail |
|---|------|---------|--------|-----------------|
| 1 | pos | `pos_sorry_plain` | **PASS** | `hits=['sorry'] want=['sorry']` |
| 2 | pos | `pos_sorry_after_line_comment` | **PASS** | `hits=['sorry'] want=['sorry']` |
| 3 | pos | `pos_admit` | **PASS** | `hits=['admit'] want=['admit']` |
| 4 | pos | `pos_axiom_decl` | **PASS** | `hits=['axiom'] want=['axiom']` |
| 5 | pos | `pos_opaque` | **PASS** | `hits=['opaque'] want=['opaque']` |
| 6 | pos | `pos_native_decide` | **PASS** | `hits=['native_decide'] want=['native_decide']` |
| 7 | pos | `pos_ofReduceBool` | **PASS** | `hits=['Lean.ofReduceBool'] want=['Lean.ofReduceBool']` |
| 8 | pos | `pos_unsafe` | **PASS** | `hits=['unsafe'] want=['unsafe']` |
| 9 | pos | `pos_implemented_by` | **PASS** | `hits=['implemented_by'] want=['implemented_by']` |
| 10 | pos | `pos_private_theorem` | **PASS** | `hits=['private theorem'] want=['private theorem']` |
| 11 | pos | `pos_defprop_parameterised` | **PASS** | `hits=[] want=[] def:Prop=['s102_decides'] want=['s102_decides']` |
| 12 | pos | `pos_defprop_bare` | **PASS** | `hits=[] want=[] def:Prop=['x_open'] want=['x_open']` |
| 13 | pos | `pos_defprop_multiline_params` | **PASS** | `hits=[] want=[] def:Prop=['two_props'] want=['two_props']` |
| 14 | pos | `pos_string_literal_does_not_shield_real_sorry` | **PASS** | `hits=['sorry'] want=['sorry']` |
| 15 | pos | `pos_char_literal_does_not_eat_line` | **PASS** | `hits=['sorry'] want=['sorry']` |
| 16 | pos | `pos_log_sorryAx` | **PASS** | `sorryAx=1 printed=2` |
| 17 | pos | `pos_log_error_line_detected` | **PASS** | `errors=[(1, 'x.lean:3:0: error: boom')]` |
| 18 | pos | `pos_summary_without_EXIT` | **PASS** | `exit=None printed=None` |
| 19 | pos | `pos_summary_compact_format_parsed` | **PASS** | `exit=0 printed=7/7` |
| 20 | pos | `pos_summary_two_line_format_parsed` | **PASS** | `printed=15/15` |
| 21 | pos | `pos_fixmove_moves_once_then_zero` | **PASS** | `run1 moved=2 run2 moved=0 doc_kept=True inmanifest_kept=True` |
| 22 | neg | `neg_fixmove_respects_min_age` | **PASS** | `moved=0 skipped=['SKIP_TOO_NEW age=0.0s < min_age=3600s'] still_there=True` |
| 23 | neg | `neg_block_comment_sorry` | **PASS** | `hits=[] want=[]` |
| 24 | neg | `neg_nested_block_comment` | **PASS** | `hits=[] want=[]` |
| 25 | neg | `neg_line_comment` | **PASS** | `hits=[] want=[]` |
| 26 | neg | `neg_docstring_header_like_the_real_modules` | **PASS** | `hits=[] want=[]` |
| 27 | neg | `neg_string_literal_sorry` | **PASS** | `hits=[] want=[]` |
| 28 | neg | `neg_identifier_containing_sorry` | **PASS** | `hits=[] want=[]` |
| 29 | neg | `neg_def_nat_and_arrow_not_prop` | **PASS** | `hits=[] want=[] def:Prop=[] want=[]` |
| 30 | neg | `neg_defprop_inside_comment` | **PASS** | `hits=[] want=[] def:Prop=[] want=[]` |
| 31 | neg | `neg_theorem_with_prop_typed_binder` | **PASS** | `hits=[] want=[] def:Prop=[] want=[]` |
| 32 | neg | `neg_clean_log` | **PASS** | `hits=[] want=[]` |
| 33 | neg | `neg_log_no_sorryAx_no_error` | **PASS** | `sorryAx=0 printed=2 errors=[]` |
| 34 | neg | `neg_stripper_exact` | **PASS** | `stats={'block': 1, 'line': 2, 'string': 1, 'char': 1, 'guillemet': 0}` |
| 35 | neg | `neg_real_A297CutFreeDensityThreePoints` | **PASS** | `hits=[] def:Prop=[] targets=11 want=11` |
| 36 | neg | `neg_real_BP144TurnAnglePopcountIdentity` | **PASS** | `hits=[] def:Prop=[] targets=15 want=15` |
| 37 | neg | `neg_real_S103SurvivorPopcountParity` | **PASS** | `hits=[] def:Prop=[] targets=14 want=14` |
| 38 | neg | `neg_real_S104TraceDriftConcatSplit` | **PASS** | `hits=[] def:Prop=[] targets=39 want=39` |
| 39 | neg | `neg_real_Round140RankUsedFiniteWindowGate` | **PASS** | `hits=[] def:Prop=[] targets=12 want=12` |
| 40 | reg | `reg_parameterised_s102_decides` | **PASS** | `found=[('s102_decides', 150, 'Prop')]` |
| 41 | reg | `reg_parameterised_BotFluxOccupied` | **PASS** | `found=[('BotFluxOccupied', 101, 'Prop')]` |
| 42 | reg | `reg_bare_WidthFourTower` | **PASS** | `found=[('WidthFourTower', 127, 'Prop')]` |
| 43 | reg | `reg_manifest_path_exists_A297CutFreeDensityThreePoints` | **PASS** | path exists |
| 44 | reg | `reg_manifest_path_exists_BP144TurnAnglePopcountIdentity` | **PASS** | path exists |
| 45 | reg | `reg_manifest_path_exists_S103SurvivorPopcountParity` | **PASS** | path exists |
| 46 | reg | `reg_manifest_path_exists_S104TraceDriftConcatSplit` | **PASS** | path exists |
| 47 | reg | `reg_manifest_path_exists_Round140RankUsedFiniteWindowGate` | **PASS** | path exists |

### 4.1 The comment stripper, and its own self-test

`strip_comments` is a character state machine: nestable `/- … -/`, `--` to end
of line, `"…"` string literals with `\` escapes, `'x'`/`'\n'`/`'\''` character
literals (so `'-'` can never start a `--`), `«quoted identifiers»`. Every
removed character is replaced by a space, newlines are preserved, so line
numbers and byte offsets of surviving code are unchanged (`--strip` shows it).

The control `neg_stripper_exact` asserts, on a fixture containing one nested
block comment, two `--` comments, one string literal containing `--`, and one
char literal `'-'`, that the stripped text contains no `sorry`, no `axiom`, no
string content, that the real code survives verbatim, and that
`block=1 line=2 string=1 char=1`. It passes.

### 4.2 The two fixed regression cases, and one correction to my own brief

My brief named `s102_decides` (parameterised) and, as the *bare* form,
`BotFluxOccupied`. **`BotFluxOccupied` is not bare.** Measured at
`scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean:101`:

```
def BotFluxOccupied (m P : Nat) (w : Nat → Bool) : Prop :=
```

It is parameterised, exactly like `s102_decides`
(`scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean:150`). Rather than
invent a bare fixture and call it real, the tool keeps both real cases **and**
adds a third real bare-form case, `WidthFourTower`
(`scratch-codex/persist-a-width/A240WidthTowerMaster.lean:127`), so both
structural shapes are pinned to bytes that exist in the repository:

| case | path:line | form | detected |
| :--- | :--- | :--- | :--- |
| `s102_decides` | `persist-b/S102BotOccupiedArcWordDecision.lean:150` | parameterised | yes, type `Prop` |
| `BotFluxOccupied` | `persist-b/S98BotOccupiedWordCharacterization.lean:101` | parameterised | yes, type `Prop` |
| `WidthFourTower` | `persist-a-width/A240WidthTowerMaster.lean:127` | bare | yes, type `Prop` |

The tool asserts each is found **at that exact line with type text `Prop`**, not
merely "somewhere in the file".

---

## 5. Independent recomputation of the five round-30 Lead-gate modules

Raw output of `python3 scripts/gate_round31.py --all` (exit code 0), with
`INPUT_SNAPSHOT_MD5=7bf418202686b1d64a223e4eb72f55a5`:

```
AGGREGATE_PARTITION: all_pass=5 partial=0 rejected=0 failed=0 missing=0
ALL_PASS=5/5
GATE_VERDICT=ALL_PASS
```

| module | EXIT | printed/targets | `sorryAx` in log | static scan | `def:Prop` | private | inhabited_witness (`[]`-sub) | verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `A297CutFreeDensityThreePoints` | 0 (declared) | 11/11 | 0 | clean | 0 | 0 | 1 (0) | PASS |
| `BP144TurnAnglePopcountIdentity` | 0 (declared) | 15/15 | 0 | clean | 0 | 0 | 3 (3) | PASS |
| `S103SurvivorPopcountParity` | 0 (declared) | 14/14 | 0 | clean | 0 | 0 | 2 (1) | PASS |
| `S104TraceDriftConcatSplit` | 0 (declared) | 39/39 | 0 | clean | 0 | 0 | 3 (0) | PASS |
| `Round140RankUsedFiniteWindowGate` | 0 (declared) | 12/12 | 0 | clean | 0 | 0 | 2 (1) | PASS |

Witness rows actually found (names verbatim from the logs, axiom list in
brackets):

* A297 — `a297_cutFree_witness_L6` `[propext, Quot.sound]`
* BP144 — `bp144_witness_black` `[]`, `bp144_witness_mixed` `[]`, `bp144_witness_white` `[]`
* S103 — `s103_even_weight_candidateGeom_witness` `[propext]`,
  `s103_even_weight_not_candidateGeom_witness` `[]`
* S104 — `s104_witness_mn_13` `[propext]`, `s104_witness_mn_22` `[propext]`,
  `s104_witness_nonempty` `[propext]`
* Round140 — `r140_window_nonvacuous` `[]`, `r140_window_nonvacuous_exists` `[propext]`

Source md5s recomputed this run and equal to the `.summary`'s declared md5s
(i.e. no drift): A297 `36008f94bb33fa2f463b72dd4c586057`,
BP144 `8869aef73303c306bbcbf9022b6649ec`,
S103 `a066a87d5887b4ff65a872339f8cfa79`,
S104 `2831c47e8aefbb990028f88e9f826a7c`,
Round140 `746740c5a4a2e546ad26976b15916b83`.

`S103SurvivorPopcountParity.lane.summary` declares the same md5 as the gate
summary (`a066a87d…`): the two records agree, and the tool says so.

**Cross-check by a second, independent method.** The same counts were recomputed
outside the tool with `awk` (log rows) and `perl -0777 -pe 's{/\-.*?\-/}{}gs'`
plus `grep -c '^#print axioms'` (targets). All ten numbers agree exactly with
the table above: printed 11, 15, 14, 39, 12 and targets 11, 15, 14, 39, 12.

**Mutation check (does the tool actually fail?).** A copy of the archive and of
`A297CutFreeDensityThreePoints.lean` was placed in `/tmp`, with the `decide`
step of `a297_L6_not_43` replaced by `sorry`. The tool then printed:

```
staticscan  sorry x1
! SOURCE_FORBIDDEN sorry at line 59
! DRIFT summary md5=36008f94… source md5=126b15ed…
MODULE_VERDICT=A297CutFreeDensityThreePoints FAIL
AGGREGATE_PARTITION: all_pass=0 partial=0 rejected=1 failed=1 missing=0
GATE_VERDICT=FAIL
```

So `ALL_PASS=5/5` above is a result, not a constant: the same code path reports
`FAIL` when the bytes do not support `PASS`. (The `REJECTED` on the second
module in that run is the `FOREIGN_FORMAT` rule firing because the copied
summary's `module:` field points at the repository path — a correct catch, on a
test artifact.)

---

## 6. `--fix-move`: classification, two runs, idempotence

**Rule, stated so it can be argued with.** A file in the archive is an
*in-archive record* iff its name is `<M>.lean.log`, `<M>.summary`,
`<M>.lane.summary` or `<M>.gate.txt` for some `<M>` in the manifest. A file that
is record-shaped but whose `<M>` is not in the manifest is `MISFILED_RECORD` and
is relocated into `<archive>/_misfiled/`. Everything else (`.md`, `.txt` run
logs, `.py`, `.tsv`) is `DOC` and is **never moved**: those are the archive's
own provenance, and moving them would break the citations in this report. A move
never touches a byte and never deletes a file; md5 is verified before and after.

**Write-race guard.** The archive is written to by other lanes *while this audit
runs* (see §8). `--fix-move` therefore refuses to move any file modified within
`--min-age` seconds (default 120) and reports it as `SKIP_TOO_NEW`.

**Live run 1** (`python3 scripts/gate_round31.py --fix-move`):

```
ARCHIVE_ENTRIES_BEFORE=23
MOVED=5
  MOVED_FILE CaseI94ThirdFamilyWitness.lean.log  -> .../_misfiled/... md5=fe7d87c01983369ede8d865ade5dcd71 BYTES_PRESERVED=yes
  MOVED_FILE CaseI94ThirdFamilyWitness.summary   -> .../_misfiled/... md5=2367c62545ca4edc34c327ce9f2984b6 BYTES_PRESERVED=yes
  MOVED_FILE F9_CENSUS_ROUND30.summary           -> .../_misfiled/... md5=a3db14ff75291bfe8dc085c55cdb10af BYTES_PRESERVED=yes
  MOVED_FILE S105BotPhaseWordIndependence.lean.log -> .../_misfiled/... md5=3b1d823dfd0bdeb47a5b7145866b8900 BYTES_PRESERVED=yes
  MOVED_FILE S105BotPhaseWordIndependence.summary  -> .../_misfiled/... md5=07b2941d3ce8b1a5dcaa162b5b883ca1 BYTES_PRESERVED=yes
  SKIP_TOO_NEW age=66.7s < min_age=120s S107LayerTablePeriodMinimal.lean.log
  SKIP_TOO_NEW age=47.6s < min_age=120s S107LayerTablePeriodMinimal.summary
MISFILED_REMAINING=2
RESTORE_CMD=mv research/gate-logs-2026-12-10-round30/_misfiled/* research/gate-logs-2026-12-10-round30/
MIN_AGE=120s
```

**Live run 2, immediately after** — the required zero-action run:

```
ARCHIVE_ENTRIES_BEFORE=19
MOVED=0
  SKIP_TOO_NEW age=67.0s < min_age=120s S107LayerTablePeriodMinimal.lean.log
  SKIP_TOO_NEW age=47.9s < min_age=120s S107LayerTablePeriodMinimal.summary
MISFILED_REMAINING=2
MIN_AGE=120s
```

`MOVED=0` on the second run: the five relocated records are no longer in the
scan set, so nothing is re-moved. The two `STILL_MISFILED` entries are not a
repeat — they are *pending*, held back by the write-race guard because another
lane created them 48–67 s earlier.

**Full idempotence, on a copy, with the guard off** (`--archive /tmp/g31copy
--min-age 0`): run 1 `ARCHIVE_ENTRIES_BEFORE=19 MOVED=2
MISFILED_REMAINING=0`; run 2 `MOVED=0 MISFILED_REMAINING=0`; run 3 `MOVED=0
MISFILED_REMAINING=0`. After the pending set drains, the stable fixed point is
zero actions, not a cycle.

**Bytes preserved** — `md5sum` of the five relocated files, read back from
`_misfiled/` after the move, equals the values printed during the move (above).

**A third, non-executed move, and why I stopped there.** Later the same session,
`--fix-move --dry-run` reported `MOVED=2` for `S107LayerTablePeriodMinimal`'s
log and summary: enough wall-clock time had passed that the write-race guard no
longer held them back. I did **not** run it for real. Those two records belong to
a lane that created them ~2 minutes earlier and may still be appending to them;
the guard's 120 s is a proxy for "nobody is writing", not a proof of it, and a
move is the one operation here that can cost another lane work. They are
reported, not relocated, and the decision is the Lead's: either add `S107` to
the gate set (`--manifest`) or let a later run relocate them once their lane is
finished. `--dry-run` moves nothing — verified: all three pending files were
still in the archive root afterwards.

**If you disagree with the scope:** the classification is manifest-driven, so
`--manifest` widens it *before* moving, and `RESTORE_CMD` reverses the whole
move. This is a filing decision, not a claim that `S105`, `CaseI94` or the F9
census are defective — they are gated by other lanes/tools, not by the five
modules in this archive's declared gate set.

---

## 7. What this tool explicitly does not do

1. **It does not compile.** No `lean`, no `lake`, no subprocess at all. No new
   `EXIT` is produced; `EXIT` is transcribed from the `.summary` and printed as
   `EXIT=<n>(declared)`. A wrong `EXIT=0` in a summary is invisible to this tool.
   That is why the basis triple spells out which component is declared and which
   is measured.
2. **It does not judge mathematics.** `PASS` says nothing about whether a
   theorem is true, non-trivial, or a restatement. It cannot see a false
   theorem, a theorem that was never written, a vacuous hypothesis, or a
   `unfold; rw` definitional circularity. (The round-30 Lead's own note makes
   the same point: the tool said `PASS` for S105 where the hand gate said
   `PASS_PARTIAL`, and both were correct.)
3. **It does not treat `.olean` as evidence, in any form.** An `.olean` is
   reported only as `fresh`/`stale`/`absent` by **mtime** comparison against its
   source, and contributes to no verdict. This is not pedantry: for *this* round
   the adjacent `.olean` files are the wrong artifacts. A297's is from
   `2026-12-10 09:00:46`, S104's from `09:05:17`, while the archived logs are from
   `09:49`–`09:50`; **`Round140RankUsedFiniteWindowGate` has no adjacent
   `.olean` at all** (`find / -name 'Round140*.olean'` finds only a `/tmp` copy).
   Anyone who had used "`.olean` exists" as the evidence for these five modules
   would have been wrong in three different ways.
4. **It does not verify `#print axioms` row *content*.** It matches rows to
   targets by name and counts them; it does not check that a printed axiom list
   is the list you would want. It does record the lists it read, so a human can
   see `[propext, Quot.sound]` versus `[]`.
5. **It does not detect a stale summary that is internally consistent.** md5
   drift is caught; a summary faithfully describing an *older, still-present*
   source is caught only because the md5 differs. If a source were reverted to an
   older md5, the check would pass.
6. **It does not read `.attempts.log`, `INDEX.tsv` or any Lean error text beyond
   lines containing `error:`.** Warnings are not parsed (`-DwarningAsError=true`
   would already have made them fatal upstream).
7. **It does not decide scope.** `S105`, `CaseI94` and the F9 census records are
   outside *this archive's declared five-module gate set*; that is a filing
   statement, not a verdict on their mathematics.

---

## 8. What the audit turned up (all of it measurable, none of it quoted)

1. **The five round-30 verdicts replicate.** Every count in the five `.summary`
   files — printed, targets, `def:Prop=0`, `private=0`, `sorryAx_in_log=0`,
   `axiom_decl=0`, md5 — was recomputed from bytes and agrees.
2. **The archived logs are byte-identical to the run that produced them.** Five
   of the seven `.lean.log` files in the archive have the same md5 as the
   corresponding file in the round-30 run's own output directory `/tmp/gate31`
   (A297, BP144, S103, S104, Round140). `CaseI94`'s and `S105`'s logs are *not*
   in `/tmp/gate31`, i.e. they came from a different run — consistent with their
   being different lanes' records.
3. **The archive is live.** While this audit ran, `S107LayerTablePeriodMinimal.lean.log`
   and `.summary` appeared (mtimes `09:57:03` / `09:57:22`), together with
   `SUMMARY.md` and `A297_independent_python_check.py` (`09:55:05`), and A297's
   `.lean.log` was re-touched at `09:55:05` without a byte change (same md5).
   Consequently **every number here is pinned to a snapshot**:
   `INPUT_SNAPSHOT_MD5=7bf418202686b1d64a223e4eb72f55a5` over the 16 consulted
   files (5 sources + 5 logs + 5 gate summaries + 1 lane summary), all md5s
   listed verbatim in the `--all` output. That digest is unchanged by
   `--fix-move`, because no consulted file was among the relocated ones.
4. **`S107` is out of scope, not missing.** It arrived after the manifest was
   fixed and carries no entry in my brief, so `--all` reports it as
   `MISFILED_RECORD` (2 entries) and `--fix-move` declines to move it while it is
   fresh. If the Lead intends `S107` in this archive's gate set, add it with
   `--manifest` — do not assume the tool guessed it.
5. **The comment stripper is load-bearing, and here is the number:** 15 source
   lines across the five modules contain a forbidden token as *prose*; 0 after
   stripping. Any audit of this repository that greps source without stripping
   comments will report 15 false positives here.

---

## 9. Raw outputs of the two required runs

**`python3 scripts/gate_round31.py --self-test`** (exit 0), tail:

```
SELFTEST_POS=21/21 SELFTEST_NEG=18/18 SELFTEST_REG=8/8
SELFTEST_PASS=47/47
SELFTEST=OK
```

**`python3 scripts/gate_round31.py --all`** (exit 0), key lines:

```
ARCHIVE_ENTRIES=19 MISFILED=2 (use --fix-move to relocate)
  MISFILED_RECORD S107LayerTablePeriodMinimal.lean.log
  MISFILED_RECORD S107LayerTablePeriodMinimal.summary
  MODULE_VERDICT=A297CutFreeDensityThreePoints PASS
  MODULE_VERDICT=BP144TurnAnglePopcountIdentity PASS
  MODULE_VERDICT=S103SurvivorPopcountParity PASS
  MODULE_VERDICT=S104TraceDriftConcatSplit PASS
  MODULE_VERDICT=Round140RankUsedFiniteWindowGate PASS
AGGREGATE_PARTITION: all_pass=5 partial=0 rejected=0 failed=0 missing=0
ALL_PASS=5/5
GATE_VERDICT=ALL_PASS
INPUT_SNAPSHOT_MD5=7bf418202686b1d64a223e4eb72f55a5
```

**Reproduce from a clean shell** (from the repository root):

```
md5sum scripts/gate_round31.py                  # d6d4926f64e34623e211529e6076650d
python3 scripts/gate_round31.py --self-test     # SELFTEST=OK
python3 scripts/gate_round31.py --all           # ALL_PASS=5/5, INPUT_SNAPSHOT_MD5=7bf4182…
python3 scripts/gate_round31.py --all | tail -3 # snapshot digest is the authority
```

Because the archive is written concurrently, a later run may legitimately show a
different `ARCHIVE_ENTRIES` / `MISFILED` count or a different
`INPUT_SNAPSHOT_MD5`. A **different** digest with a **different** `ALL_PASS=n/m`
means the bytes moved; the same digest must reproduce 5/5 exactly.

### 9.1 Drift observed while re-verifying this report (recorded, not smoothed over)

Re-running the two commands a few minutes after the recorded run:

```
md5sum scripts/gate_round31.py                   # d6d4926f64e34623e211529e6076650d  unchanged
python3 scripts/gate_round31.py --self-test      # SELFTEST_PASS=47/47 SELFTEST=OK
python3 scripts/gate_round31.py --all            # ALL_PASS=5/5 GATE_VERDICT=ALL_PASS
                                                 # INPUT_SNAPSHOT_MD5=7bf418202686b1d64a223e4eb72f55a5
ARCHIVE_ENTRIES=20 MISFILED=3                    # was 19 / 2 in the recorded run
  MISFILED_RECORD CaseI95EighteenthFamilyPrefix.lean.log    # new, arrived during verification
```

So: **the audited 16 files are byte-unchanged** (identical snapshot digest, and
`ALL_PASS=5/5` reproduces exactly), while the *directory listing* grew by one
foreign record. That asymmetry is the point of the snapshot digest — it separates
"the numbers changed" from "someone else is writing in the same folder".

---

## 10. Ownership and integrity

* Written by this lane: `scripts/gate_round31.py` and this file. Nothing else.
* No `.lean` file was created, edited or deleted. `scripts/gate_round30.py`,
  `scripts/gate_round29.py` and the round-29/28 archives were not modified.
* The only filesystem writes this lane made are the five relocations into
  `research/gate-logs-2026-12-10-round30/_misfiled/` listed in §6, each with its
  md5 before and after, plus the `/tmp` scratch used for the mutation check and
  the idempotence copy.
* No `lake`, no `lean`, no network, no build of any kind was executed.
* Nothing in this report asserts that a theorem is true, that a highway
  conjecture is settled, or that an axiom list is the one a reader would want.
  The claims are: these bytes exist, these rows are in these logs at these md5s,
  these tokens are or are not in this code once comments are removed, and these
  files are or are not where a reader would look for them.
