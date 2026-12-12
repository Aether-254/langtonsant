# GATE_TOOL_ROUND38 — `scripts/gate_round38.py` (lane F8, round 38)

**TIER: EVIDENCE — a tool that measures bytes.** Every number this tool prints is
re-derived, in the same run, from a compile log, a declaration record or a `.lean`
source on disk. `PASS` is a statement about the consistency of a gate *record*.
It never asserts that a Lean theorem is true, and nothing here upgrades evidence to
a theorem. No `.lean` file was compiled, imported or invoked; **no `lake build`**;
no network I/O; `SingleBlackEarly` / `SingleBlackFull` untouched.

| file | `wc -l` | bytes | md5 |
| :--- | -: | -: | :--- |
| `scripts/gate_round38.py` | **2,295** | **111,919** | **`faec9b9c67b4fbf1a9b5237747a5aa53`** |
| `research/GATE_TOOL_ROUND38.md` (this note) | — | — | md5 in the chat hand-back (a file cannot contain its own hash) |

`scripts/gate_round37.py` was **not modified** — still md5
`9efeb330701d5738e86cecbfb59ec52e`, the md5 round 37's own note recorded, re-hashed
by every mode of this tool (`PREDECESSOR … pin=yes`). No other repository file was
created, edited or renamed by this lane: `git status --porcelain | grep -E '^ ?[MAD]'`
prints nothing.

`wc -l scripts/gate_round38.py` = **2295**, the number the tool prints, because the
ruler is `blob.count(b"\n")` and it is cross-checked by an external `wc -l`:

```
$ python3 scripts/gate_round38.py --wc-crosscheck   # exit 0
AST_AUDIT tool=scripts/gate_round38.py md5=faec9b9c67b4fbf1a9b5237747a5aa53 lines=2295 bytes=111919
WC_CROSSCHECK path=scripts/gate_round38.py state=MEASURED wc=2295 bytecount=2295 agree=yes
```

---

## 1. The defect this round exists for: a kernel memcap is not a failure, and it is not a zero

The round-37 archive (`research/gate-logs-2026-12-10-round37/`) holds, besides six
record logs, this file (named `REJECTED_Round147_lane_memcap100.log` when I started
and `REJECTED_Round147_memcap100.log` after the Lead renamed it mid-round — the tool
finds any `*Round147*memcap*.log` and never keys on the name):

```
$ head -2 research/gate-logs-2026-12-10-round37/REJECTED_Round147_memcap100.log
Round147UnicyclicRankOneWindow.lean:564:8: error: (kernel) excessive memory consumption detected
Round147UnicyclicRankOneWindow.lean:567:8: error: (kernel) excessive memory consumption detected
```

100 such lines, one summary line
(`error: maximum number of errors (100; from option \`maxErrors\`) reached, exiting`),
9825 bytes (`md5 0828fe73c0fb39b01f73ef8775e79a4f`, byte-identical to
`/tmp/gate_Round147UnicyclicRankOneWindow.log`), **zero `#print axioms` rows**.

The **unmodified** round-37 tool, run read-only on that record, says:

```
round37_verdict=FAIL
  reason: LOG_ERROR (1, 'Round147UnicyclicRankOneWindow.lean:564:8: error: (kernel) excessive memory consumption detected')
  reason: NO_PRINTED_ROWS
  reason: UNPRINTED_TARGETS printed=0 targets=268
  reason: NO_DECLARATION …
round37_printed=0 zero_axiom_rows=0 witness_state=UNMEASURED
```

Two things are wrong with that, and only one of them is cosmetic:

1. **The verdict name is wrong.** A kernel that refuses to check a declaration
   because it cannot allocate has neither proved nor disproved anything. Calling it
   `FAIL` conflates "the mathematics failed" with "the machine ran out of memory",
   and it files a *resource* event next to a real `error:` in a declaration.
2. **The numbers are summable.** `printed=0`, `zero_axiom=0` are perfectly good
   cells to a tool that only asks "is this cell empty?". A Σ over the archive would
   bank a zero for a record where **nothing was measured**.

Round 38 adds one verdict name and one exclusion rule:

```
  ROW_AUDIT_MEMORY module=REJECTED_Round147_memcap100 markers=100 state=MEMORY_REJECTED
  ROW_AUDIT_MEMORY_ITEM module=… first_line=1 last_line=100 kind=kernel_memcap maxerrors_summary_lines=1
  ~ MEMORY_SYMPTOM error_lines=101 printed_rows=0 (a `100 error lines / 0 axiom rows` record looks like a 100% failure rate and is neither a rate nor a FAIL)
  ~ MEMORY_SYMPTOM NO_PRINTED_ROWS suppressed: the kernel stopped before `#print axioms` ran, so 0 rows measures nothing and is not a zero to sum
  ~ MEMORY_SYMPTOM TARGET_SKEW suppressed: printed=0 targets=268
  ! REJECTED_BY_MEMORY markers=100 first_line=1 last_line=100 maxerrors_summary=1 (the KERNEL refused to check: a resource excursion, not a proof attempt and not a failure of the module; EXCLUDED from every Σ)
  MODULE_VERDICT REJECTED_Round147_memcap100 = REJECTED_BY_MEMORY
```

`error:` lines and the `printed=0 / targets=268` skew are printed as **symptoms**
(`~`), never as a second reason: once a memcap is detected the record is graded
`REJECTED_BY_MEMORY` (severity = `REJECTED`), and a `FAIL` may not be manufactured
from the symptoms. Pinned by `ARTIFACT_FLIP case=memory_marker_added
changes=log-bytes before=0 after=2 flipped=yes`: appending the marker to an otherwise
clean record moves the severity bucket and nothing else.

The same block also shows the record's own honesty note surviving the new verdict:
`* FLAG DEF_PROP_STATED … bare=['r147_corridor_global_open']` — a real, unasserted
`def … : Prop`, a FLAG, verdict unchanged.

### 1.1 The exclusion is measured on the real archive, not asserted

The six manifest modules have no memcap, so the main Σ never sees one. The tool
therefore **force-includes** the archive's memcap record as a pseudo-module and
prints what the machine does with it:

```
SIGMA_MEMORY_RULE_DEMO forced_include=REJECTED_Round147_memcap100 markers=100 verdict=REJECTED_BY_MEMORY included=6 excluded_memory=1 unmeasured=0 printed=160 (the memcap record enters NO Σ, and the Σ of the measured cells is unchanged: 160)
SIGMA_EXCLUDED_MEMORY module=REJECTED_Round147_memcap100 markers=100 why=REJECTED_BY_MEMORY (forced-include demonstration)
```

`included=6, excluded_memory=1, unmeasured=0` — the memcap adds **no cell** and the Σ
is bit-for-bit the Σ without it. Pinned by `pos_memory_excluded_from_sigma`
(`refused=no included=1 excluded=1 printed=2`).

---

## 2. The row audit: both shapes, `Classical.choice`, `sorryAx`, and the lines that are neither

Round 38's per-log block (`--all`, A310; the other five are identical in shape):

```
  ROW_AUDIT module=A310CutFreeEightTwelveRepair log=…/gate_A310CutFreeEightTwelveRepair.log spelling=gate_<M>.log size=9068 md5=9e36955a2ce914cc5a2d3a6d4746ae96 wc_l=134 (newline bytes, the `wc -l` ruler)
  ROW_AUDIT_ROWS module=A310CutFreeEightTwelveRepair printed=134 = 134 `depends on axioms: [...]` + 0 `does not depend on any axioms` (UNION of both shapes; a `depends on axioms`-only counter would print 134)
  ROW_AUDIT_ZERO_AXIOM module=A310CutFreeEightTwelveRepair shape_rows=0 list_rows=0 agree=yes (both spellings state the same fact)
  ROW_AUDIT_CLASSICAL_CHOICE module=A310CutFreeEightTwelveRepair rows=0 of 134 (measured from the log; `Classical.choice` is an ALLOWED axiom on the witness axis)
  ROW_AUDIT_SORRYAX module=A310CutFreeEightTwelveRepair rows=0 word_hits=0 (LOG bytes only)
  ROW_AUDIT_MEMORY module=A310CutFreeEightTwelveRepair markers=0 state=CLEAN
  ROW_AUDIT_NON_ROW module=A310CutFreeEightTwelveRepair n=0 items=[] (neither row shape: counted by no Σ and by no printed total)
  ROW_AUDIT_PROSE_SHAPE module=A310CutFreeEightTwelveRepair n=0 (a shape word WITHOUT a quoted name: round-37's substring counter would have counted these as rows)
  CROSSCHECK_ROUND37_COUNTER module=A310CutFreeEightTwelveRepair round37_printed=134 strict_printed=134 agree=yes (two independent rulers over the same bytes)
```

Both printed forms count as rows and `printed` is printed as a sum a reader can
re-add; `depends on axioms: []` and `does not depend on any axioms` are shown to be
the same fact; `Classical.choice` is counted per log, never declared; `sorryAx` is
read from **log bytes only** (`rows=0 word_hits=0` on all six).

### 2.1 One inherited ruler was fixed here: a row must start with a quoted name

Round 37's `count_printed` asks whether a line *contains* one of the two shape words.
Right for every record in these archives, wrong in principle: a prose line quoting the
shape would count as a row. `parse_rows` here requires the quoted declaration name
first, and reports `unshaped` (name, no shape → FAIL), `prose` (shape, no name) and
`other` (neither).

`other` is not noise. `gate_CaseI103Family19Band0PerClause.log` opens with three
`#eval` results:

```
  ROW_AUDIT_NON_ROW module=CaseI103Family19Band0PerClause n=3 items=['10', '10', '20'] (neither row shape: counted by no Σ and by no printed total)
  ROW_AUDIT_ROWS module=CaseI103Family19Band0PerClause printed=56 = 4 `depends on axioms: [...]` + 52 `does not depend on any axioms`
```

A line counter would print `printed=59` for that record; the source has **56**
column-0 `#print axioms` lines, and 56 is what the strict ruler says. Two independent
rulers are printed side by side for every record (`agree=yes` on all 8 log files).

---

## 3. The archive actually audited: six logs, five named — and a provenance rule I had to obey

The F8 brief names **five** logs; the directory holds **six** `gate_*.log` records:

```
ROUND=38 SCOPE=LOG_ONLY ARCHIVE=research/gate-logs-2026-12-10-round37
ARCHIVE_RECORD_SCAN files=8 gate_records=6 memory_rejected=1
ARCHIVE_README path=research/gate-logs-2026-12-10-round37/README.md md5=6c3ea9c62e401d2f21e950bee3f07ed1 labels_parsed=8 histogram=AMBIGUOUS:5 LEAD:3 (a DECLARATION; the Σ below sums `LEAD` rows only, per the README's own rule)
MANIFEST_BRIEF=5 logs named in the F8 brief MANIFEST_DISK=6 `gate_*.log` records on disk (the six are a SUPERSET of the five: CaseI103 is present and is audited, not ignored)
```

`CaseI103Family19Band0PerClause` is on disk and is audited rather than dropped; the
brief/disk difference is printed, not silently resolved. The archive spells its logs
`gate_<M>.log`, which round 37 cannot find at all (it tries `<M>.log` /
`<M>.lean.log`), so the lookup tries **four** spellings and prints which one matched
(`spelling=gate_<M>.log`). Same class of defect round 37 fixed for `.lean.summary`:

```
$ python3 scripts/gate_round38.py --archive-check   # exit 0
ARCHIVE_CHECK_SPELLING_RULE: 4 log spellings and 3 declaration spellings are tried, and the one that MATCHED is printed per module (NONE = absent under every spelling). A missing DECLARATION is informational and can never inflate MISSING_LOG.
SPELLING_MATCH … log_gate_<M>.log:6
MISSING_LOG=0 (verdict-affecting)
MISSING_DECL=6 (informational; a missing `<M>.summary` or `<M>.lean.summary` is NOT a missing log)
ARCHIVE_CHECK_STATE=COMPLETE
```

`MISSING_DECL=6` is real and not hidden: the archive files logs only, so the
declaration axis is unaudited this round (§9).

### 3.1 The archive's README arrived mid-round, with a Σ rule, and changed under me

The Lead's `README.md` states: *"Provenance is part of the verdict … every log is
labelled `LEAD` or `LANE`, and a `Σ` may only sum `LEAD` rows."* My first `--all`
run (before that file existed) summed all six rows to `283`. **That number is not a
Σ under the archive's own rule**, so the tool now resolves provenance and restricts
the Σ to `LEAD` — and prints the all-rows figure on a line that names it a
diagnostic, so the difference can be seen but not quoted.

The table was re-labelled (`LANE` → `AMBIGUOUS`) and one file was renamed
(`REJECTED_Round147_lane_memcap100.log` → `REJECTED_Round147_memcap100.log`) while
this lane was running, so the label parser accepts **any** label word and the header
prints the README's md5 and label histogram. A parser that only knew `LEAD`/`LANE`
would have printed `UNLABELLED` for four rows the archive *does* label.

Per module, with the source line a reader can check:

```
  PROVENANCE label=LEAD label_source=README.md:21 named=gate_A310CutFreeEightTwelveRepair.log (a DECLARATION in the archive's README table, not a property of the log bytes; the Sigma rule `only LEAD rows` is applied in the Sigma section)
  README_CROSSCHECK declared=printed=134/134 zero_axiom=0 choice=0 sorryAx=0 measured=printed=134/134 zero_axiom=0 choice=0 sorryAx=0 agree=yes
  PROVENANCE label=AMBIGUOUS label_source=README.md:22 named=gate_A311CutFreeEightDeficitStructure.log …
  README_CROSSCHECK declared=printed=29/29 zero_axiom=12 choice=0 sorryAx=- measured=printed=29/29 zero_axiom=12 choice=0 sorryAx=0 agree=yes
  PROVENANCE label=AMBIGUOUS label_source=README.md:23 named=gate_BP151VoltageSignCountExact.log …
  README_CROSSCHECK declared=printed=23/23 zero_axiom=2 choice=12 sorryAx=- measured=printed=23/23 zero_axiom=2 choice=12 sorryAx=0 agree=yes
  PROVENANCE label=AMBIGUOUS label_source=README.md:24 named=gate_CaseI103Family19Band0PerClause.log …
  README_CROSSCHECK declared=printed=56/56 zero_axiom=52 choice=0 sorryAx=- measured=… agree=yes
  PROVENANCE label=AMBIGUOUS label_source=README.md:25 named=gate_CaseI104Family17AssemblyObligation.log …
  README_CROSSCHECK declared=printed=15/15 zero_axiom=8 choice=4 sorryAx=- measured=… agree=yes
  PROVENANCE label=LEAD label_source=README.md:26 named=gate_Round148RankUsedCrossWordThresholds.log …
  README_CROSSCHECK declared=printed=26/26 zero_axiom=18 choice=0 sorryAx=- measured=… agree=yes
```

**6/6 `README_CROSSCHECK … agree=yes`**: every number the archive's table declares
(rows, targets, axiom-free, `Classical.choice`, `sorryAx`) is re-measured from the
log and matches. That is a check *of* the table, not a number taken *from* it — and a
mismatch would print `README_DRIFT` as a flag rather than being trusted.

A provenance label is a **declaration in a table**; nothing in a `#print axioms` log
says who ran the compiler. That is why the label is printed with its line number and
the tier, and why the LEAD-only Σ is printed beside the all-rows diagnostic.

---

## 4. The six lane verdicts (measured, `python3 scripts/gate_round38.py --all`, exit **0**)

```
  A310CutFreeEightTwelveRepair           verdict=PASS   printed=134  ax=134  noax=0    zero=0    classical=0   sorryAx=0  memory=CLEAN  LEAD
  A311CutFreeEightDeficitStructure       verdict=PASS   printed=29   ax=17   noax=12   zero=12   classical=0   sorryAx=0  memory=CLEAN  AMBIGUOUS
  BP151VoltageSignCountExact             verdict=PASS   printed=23   ax=21   noax=2    zero=2    classical=12  sorryAx=0  memory=CLEAN  AMBIGUOUS
  CaseI103Family19Band0PerClause         verdict=PASS   printed=56   ax=4    noax=52   zero=52   classical=0   sorryAx=0  memory=CLEAN  AMBIGUOUS
  CaseI104Family17AssemblyObligation     verdict=PASS   printed=15   ax=7    noax=8    zero=8    classical=4   sorryAx=0  memory=CLEAN  AMBIGUOUS
  Round148RankUsedCrossWordThresholds    verdict=PASS   printed=26   ax=8    noax=18   zero=18   classical=0   sorryAx=0  memory=CLEAN  LEAD
  TOTAL                                              printed=283  ax=191  noax=92   zero=92   classical=16  sorryAx=0
AGGREGATE_6: all_pass=6 partial=0 rejected=0 failed=0 (of the 0 rejected, 0 are REJECTED_BY_MEMORY)
GATE_VERDICT=ALL_PASS
VERDICT_DIST PASS              n=6 modules=[…]
```

Per module, the basis (all six): log bytes present, non-zero, no `sorryAx`, no
`error:` line, no memcap, `printed == targets`
(`134/134, 29/29, 23/23, 56/56, 15/15, 26/26` — every one EQUAL), no forbidden token
in the de-commented source, no fake `def … : Prop`, and a non-zero `WITNESS_PRESENT`:

| module | `WITNESS_PRESENT` (verdict input) | `WITNESS_ZERO_AXIOM` (informational) | candidates |
| :--- | -: | -: | -: |
| `A310CutFreeEightTwelveRepair` | **8** | **0** | 8 |
| `A311CutFreeEightDeficitStructure` | 5 | 2 | 5 |
| `BP151VoltageSignCountExact` | 4 | 2 | 4 |
| `CaseI103Family19Band0PerClause` | 49 | 49 | 49 |
| `CaseI104Family17AssemblyObligation` | 6 | 6 | 6 |
| `Round148RankUsedCrossWordThresholds` | 17 | 15 | 17 |

`A310` is the split doing its job on a round-38 log: **8 inhabited statements, 0 of
them 0-axiom, verdict PASS** — a tool fitted to "0 axioms is the witness" would have
called this module `PASS_PARTIAL`. `WITNESS_ZERO_AXIOM` appears in no `bump()`.

The two archive records that are **not** in the manifest are graded from bytes too,
and the word `REJECTED` in a file *name* is never the evidence:

```
UNMANIFESTED_RECORDS n=2 (present in the archive, NOT in this manifest; graded from bytes so a FILE NAME is never the evidence)
UNMANIFESTED_ITEM name=REJECTED_Round147_memcap100.log size=9825 md5=0828fe73c0fb39b01f73ef8775e79a4f rows=0 memory_markers=100 verdict_hint=REJECTED_BY_MEMORY name_is_evidence=no
UNMANIFESTED_ITEM name=REJECTED_Round147_lead_timeout420s_empty.log size=0 md5=d41d8cd98f00b204e9800998ecf8427e rows=0 memory_markers=0 verdict_hint=FAIL(LOG_EMPTY) name_is_evidence=no
```

---

## 5. Σ: LEAD-only, and the two different ways a cell may be absent

```
SIGMA_ITEM module=A310CutFreeEightTwelveRepair           printed=134  zero_axiom=0   classical_choice=0   sorryax_rows=0  lines=964  provenance=LEAD
SIGMA_ITEM module=A311CutFreeEightDeficitStructure       printed=29   zero_axiom=12  classical_choice=0   sorryax_rows=0  lines=426  provenance=AMBIGUOUS
SIGMA_ITEM module=BP151VoltageSignCountExact             printed=23   zero_axiom=2   classical_choice=12  sorryax_rows=0  lines=448  provenance=AMBIGUOUS
SIGMA_ITEM module=CaseI103Family19Band0PerClause         printed=56   zero_axiom=52  classical_choice=0   sorryax_rows=0  lines=646  provenance=AMBIGUOUS
SIGMA_ITEM module=CaseI104Family17AssemblyObligation     printed=15   zero_axiom=8   classical_choice=4   sorryax_rows=0  lines=456  provenance=AMBIGUOUS
SIGMA_ITEM module=Round148RankUsedCrossWordThresholds    printed=26   zero_axiom=18  classical_choice=0   sorryax_rows=0  lines=405  provenance=LEAD
SIGMA_PROVENANCE_RULE declared=yes labels=AMBIGUOUS:4 LEAD:2 summed_rows=2 (the archive's README states `a Σ may only sum LEAD rows`; the label is a DECLARATION in that table, not a property of the log bytes, so it is printed with a source line per module)
SIGMA_RECONCILE manifest=6 included=6 excluded_memory=0 unmeasured=0 summed=2 not_summed_non_LEAD=4
SIGMA_PRINTED=160
SIGMA_ZERO_AXIOM=18
SIGMA_CLASSICAL_CHOICE=0
SIGMA_SORRYAX_ROWS=0
SIGMA_LINES=1369
SIGMA_ALL_ROWS_DIAGNOSTIC=283 printed / 92 zero_axiom / 16 classical / 3345 lines (DIAGNOSTIC, NOT a Σ: it includes the 4 non-LEAD rows the archive's rule forbids; printed so the difference is visible and can never be quoted as the Σ)
SIGMA_REFUSED=0
SIGMA_VERDICT=MEASURED
```

So `SIGMA_PRINTED=160` = `A310` 134 + `Round148` 26, the two `LEAD` rows;
`SIGMA_LINES=1369` = 964 + 405. `SIGMA_ALL_ROWS_DIAGNOSTIC=283` is the figure a
provenance-blind tool would have reported as the Σ; it is printed, labelled, and it
is **not** the Σ. (`SIGMA_CLASSICAL_CHOICE=0` under the rule, `16` in the diagnostic:
all 16 `Classical.choice` rows — 12 in `BP151`, 4 in `CaseI104` — are `AMBIGUOUS`.)

The two absence statements stay separate, on separate lines, with separate reasons:

* `SIGMA_INPUT_UNMEASURED module=… field=… why=…` — a cell is `—` (no log bytes /
  0-byte log / a log with no rows / an unresolved source). **No Σ may be printed at
  all**, and the guard names module + field + why. Four controls pin it
  (`neg_sigma_refuses_to_sum_an_unmeasured_cell`,
  `neg_sigma_names_the_unmeasured_input`,
  `neg_sigma_refuses_on_an_unmeasured_LINES_cell`,
  `neg_zero_row_log_is_unmeasurable_for_sigma`), plus
  `neg_sigma_refuses_when_no_row_is_LEAD` for the provenance variant
  (`field=provenance why=NO_LEAD_ROWS`).
* `SIGMA_EXCLUDED_MEMORY module=… markers=… why=REJECTED_BY_MEMORY` — bytes were
  measured and the record is refused **by policy**. Not a zero, not a blank: named,
  counted, left out.

Round 37's own subject still reproduces through the same machine, which is how the
refusal path is exercised on real bytes rather than fixtures (`--all --round 37`,
exit **1** by design):

```
  MODULE_VERDICT Round146RankUsedPrefixLadder = FAIL        (LOG_EMPTY)
  MODULE_VERDICT A308CutFreeLOneMinimalRefutation = FAIL    (LOG_ERROR / NO_PRINTED_ROWS)
  MODULE_VERDICT Round139RankOneRungNine = MISSING_LOG
AGGREGATE_6: all_pass=3 partial=0 rejected=1 failed=2 (of the 1 rejected, 0 are REJECTED_BY_MEMORY)
GATE_VERDICT=FAIL
SIGMA_INPUT_UNMEASURED module=Round146RankUsedPrefixLadder field=all why=LOG_EMPTY
SIGMA_INPUT_UNMEASURED module=A308CutFreeLOneMinimalRefutation field=all why=NO_PRINTED_ROWS
SIGMA_INPUT_UNMEASURED module=Round139RankOneRungNine field=all why=NO_LOG_BYTES
SIGMA_REFUSED=1 (no Σ is printed while any included input cell is `—`)
SIGMA_VERDICT=UNMEASURED
```

Exactly round 37's own verdicts (3 PASS / 2 FAIL / 1 MISSING_LOG), and no
`SIGMA_PRINTED=` line exists in that output.

---

## 6. Inherited dimensions: kept, and what needed a fix

| dimension | state in round 38 | pin |
| :--- | :--- | :--- |
| `WITNESS_PRESENT` / `WITNESS_ZERO_AXIOM` split, one verdict input | kept: two lines, two counters, two totals | §4, `ARTIFACT_FLIP exists_with_ctor_vs_vacuous_forall` 2→0, `pos_witness_present_while_zero_axiom_is_lower` |
| `∃`-with-`⟨…⟩`, closed-numeric/closed-eval criteria (round 36/37) | kept, as the predecessor's imported functions | `ARTIFACT_FLIP forall_type_with_same_row` 2→1 |
| parameterised `def … : Prop` detection | kept; real-file regressions re-measured | `pos_real_file_a298_parameterised` (`all=1 bare=0 fake=0 params=True`), `pos_real_file_s102_parameterised` (`found=1 params=True fake=False`) |
| FAKE (`:= True`) is a verdict input, STATED is a FLAG | kept | `pos_stated_obligation_is_a_flag_not_a_downgrade` (`verdict=PASS flags_with_DEF_PROP_STATED=1`) |
| `sorryAx` from LOG bytes only | kept (`count_sorryax` imported) | `neg_declared_sorryAx_zero_is_not_an_occurrence` (`value=0`), `neg_real_sorryAx_row_still_counts` (`value=1`) |
| `SELFTEST_PASS=<passed>/<P+N>` | kept; denominator from expressions; `P≠N` | §7 |
| `SIGMA_INPUT_UNMEASURED` | kept, extended with `SIGMA_EXCLUDED_MEMORY` and `NO_LEAD_ROWS` | §5 |
| `lines == wc -l` | kept | `pos_wc_l_via_coreutils_agrees_with_bytecount`; `--wc-crosscheck agree=yes` |
| de-commented forbidden-token scan | kept (imported `strip_comments`/`scan_source`) | six module blocks, all `hits=[]` |
| four-spelling record lookup | kept, extended with `gate_<M>.log` | §3, `pos_gate_prefix_spelling_matched` |

The round-37 `def:Prop` real-file regressions reproduce on the same bytes (measured,
not transcribed): `a298_MatchAtUniform` parameterised / `s106_open` bare and real /
`caseI97_family18_unproved` + `caseI97_pred95_band1_defect_unfixed` fake×2 /
`s102_decides` and `BotFluxOccupied` parameterised.

### 6.1 How the inheritance is done (and what it does NOT claim)

This file does not re-type round 37's leaf engine; it **imports** it and pins its md5:

```
PREDECESSOR tool=scripts/gate_round37.py md5=9efeb330701d5738e86cecbfb59ec52e pin=yes (gate_round37) leaf-engine functions are IMPORTED from it and md5-pinned; every verdict rule below is round-38 code
AST_AUDIT_PREDECESSOR tool=scripts/gate_round37.py md5=9efeb330701d5738e86cecbfb59ec52e pin=yes imported=gate_round37 (leaf engine reused, not copied)
```

Reused byte-identical: `strip_comments`, `find_decls`, `prop_body`,
`is_fake_obligation`, `def_prop_counts`, `def_prop_line`, `scan_source`, `parse_log`,
`count_printed`, `naive_count`, `count_sorryax`, `parse_summary`,
`structural_witnesses`, `witness_kinds`, `axiom_class`, `log_row_index`,
`WITNESS_ALLOWED_AXIOMS`. **Replaced** (all round-38 code): `audit_module`, the
aggregate, the archive scan, the Σ machine, the provenance reader, the self-test
harness, the AST audit, the printed module block, the row parser.

Two honest consequences, stated rather than glossed:

* round 37's 152-case suite is **not** carried over. Round 38 ships **45** controls
  covering the axes this round touches. A later round that wants the full inherited
  suite must port it, not assume it;
* if the predecessor's bytes ever drift, `pin=NO` is printed and every mode exits 1.

---

## 7. `--selftest`: 45 controls, 22 positive, 23 negative, 3 of them label traps

```
SELFTEST_POS=22/22
SELFTEST_NEG=23/23
SELFTEST_PASS=45/45
SELFTEST_FORMAT=PASS=45/DENOM=45 with P=22 N=23; DENOM_IS_P_PLUS_N=yes DENOM_IS_NOT_P=yes (the denominator is the number of CONTROLS P+N, never the numerator and never P alone)
SELFTEST_ROUND30_SHAPE=22/45 (numerator=pos_pass over denominator=P+N: the round-30 defect, which this run cannot produce because SELFTEST_PASS=45/45)
SELFTEST_CASES=45 POSITIVE=22 NEGATIVE=23 TRAPS=3 DISTINCT_NAMES=45 SKIPPED=0
SELFTEST_TRAPS=['neg_trap_error_line_share_is_not_a_failure_rate', 'neg_trap_selftest_denominator_is_not_a_rate', 'neg_trap_zero_axiom_share_is_not_a_pass_rate'] (each is a NEGATIVE control and each asserts that a number which LOOKS like a failure rate is not one; labelled, not silent)
ARTIFACT_CHECK literal_expectation_cases=44/45 exempt=['neg_artifact_mutation_detected'] (every expectation is a literal string written into this file and compared as a string; the mutation probe's expectation is the UNMUTATED audit of the same record, and it is counted in the denominator like every other control)
ARTIFACT_CHECK predecessor_pin=yes md5=9efeb330701d5738e86cecbfb59ec52e
ARTIFACT_FLIP case=allowed_axiom_vs_sorryAx               changes=log-axiom-set      before=2   after=1   flipped=yes
ARTIFACT_FLIP case=exists_with_ctor_vs_vacuous_forall     changes=statement+proof    before=2   after=0   flipped=yes
ARTIFACT_FLIP case=zero_axiom_spelling_is_one_fact        changes=log-row-shape      before=0   after=1   flipped=yes
ARTIFACT_FLIP case=memory_marker_added                    changes=log-bytes          before=0   after=2   flipped=yes
ARTIFACT_FLIP case=forall_type_with_same_row              changes=declaration-type   before=2   after=1   flipped=yes
ARTIFACT_FLIP_CONTROLS=5/5 (each changes the COUNTED OBJECT -- type, proof term, log axiom set, log row shape, or the presence of a memory marker -- never a label)
SELFTEST_DETERMINISM same_record_audited_twice_equal=yes
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0 (no expectation in this file is produced by calling the function under test for its own answer, except the mutation probe, whose expectation is the unmutated run of the same record)
SELFTEST=OK
```

**22 positive, 23 negative** fixed cases (the brief asked ≥8 of each), of which **3 are
label traps** — a number that *looks* like a failure rate and is not:

```
case=neg_trap_zero_axiom_share_is_not_a_pass_rate    kind=NEG PASS expected=A310=0/134=0% PASS | CaseI103=52/56=93% PASS | is_a_pass_rate=no got=…
case=neg_trap_error_line_share_is_not_a_failure_rate kind=NEG PASS expected=errors=101 rows=0 markers=100 is_a_rate=no verdict=REJECTED_BY_MEMORY got=…
case=neg_trap_selftest_denominator_is_not_a_rate     kind=NEG PASS expected=denom_is_P_plus_N=yes denom_is_not_P=yes is_a_rate=no got=…
```

* `zero_axiom/printed` is `0/134 = 0 %` on A310 (**PASS**, 8 inhabitants) and
  `52/56 = 93 %` on CaseI103 (**PASS**). Read as a "clean rate" it inverts both; it is
  an informational counter that no `bump()` reads.
* `100 error lines / 0 axiom rows` is not a 100 % failure rate: one kernel memcap,
  verdict `REJECTED_BY_MEMORY`. The log's own closing line
  (`maximum number of errors (100; …)`) makes it **101** `error:` lines, so even the
  denominator a naive reader would pick is wrong.
* The `SELFTEST_PASS` denominator is the number of controls, not a rate and not `P`:
  the round-30 shape (`50/44`) is printed beside the correct line as
  `SELFTEST_ROUND30_SHAPE=22/45`, and the trap asserts
  `denom_is_P_plus_N=yes denom_is_not_P=yes`.

`SELFTEST_ENCODES_ARTIFACT=0` is computed: 44 of 45 expectations are literal strings in
the file; the one exemption is the mutation probe (expectation = the **unmutated**
audit of the same record; it passes iff the mutation *moves* the count), and it is
counted in the denominator — an earlier draft counted it outside and printed
`SELFTEST_PASS=40/39`, exactly the round-30 defect this line exists to prevent.

The provenance rule has its own three controls on **fixture** bytes (the real README
was being re-labelled while I ran): `pos_provenance_labels_read_from_readme`
(`labels=3 LEAD=1 LANE=1 AMBIGUOUS=1`), `neg_sigma_sums_only_the_LEAD_rows`
(`lead=1 summed=1 all=3 non_LEAD=2`), `neg_sigma_diagnostic_carries_the_non_LEAD_rows`
(`sigma_printed=1 diagnostic_printed=3`), `neg_sigma_refuses_when_no_row_is_LEAD`
(`refused=yes field=provenance why=NO_LEAD_ROWS`).

### 7.1 The memory regression cases, and what happens if the input is gone

```
SELFTEST_MEMORY_INPUT path=/tmp/gate_Round147UnicyclicRankOneWindow.log provenance=TMP md5=0828fe73c0fb39b01f73ef8775e79a4f (the REJECTED_BY_MEMORY regression input; absent -> the three cases that use it are SKIPPED and named, never silently passed)
```

Positive: `markers=100 state=MEMORY_REJECTED printed=0 maxerrors=1`; the archive copy
is byte-identical (`md5_equal=yes markers=100`, found by glob so a rename cannot break
it). Negative (a *normal* log must not be flagged):
`case=neg_clean_real_log_has_no_memory_marker expected=Round148 markers=0 state=CLEAN verdict=PASS`.

I exercised the fallback by pointing the resolver at two absent paths in a throwaway
probe (no repository file touched):

```
SELFTEST_MEMORY_INPUT path=ABSENT provenance=NONE md5=-
case=pos_memory_marker_detected_in_real_log      kind=POS SKIPPED reason=INPUT_ABSENT=…
case=pos_memory_archive_copy_is_the_same_bytes   kind=POS SKIPPED reason=INPUT_ABSENT=…
case=neg_trap_error_line_share_is_not_a_failure_rate kind=NEG SKIPPED reason=INPUT_ABSENT=…
SELFTEST_PASS=38/38
SELFTEST_CASES=38 POSITIVE=19 NEGATIVE=19 TRAPS=3 DISTINCT_NAMES=38 SKIPPED=3
SELFTEST_SKIPPED_NAMES=[…] (an input file was absent; the case is named and excluded from the denominator instead of being silently counted or silently passed)
```

### 7.2 Idempotence

```
$ python3 scripts/gate_round38.py --selftest > /tmp/s1; echo $?   # 0
$ python3 scripts/gate_round38.py --selftest > /tmp/s2; echo $?   # 0
$ cmp /tmp/s1 /tmp/s2; echo $?                                   # 0   byte-identical
$ python3 scripts/gate_round38.py --all > /tmp/a1; echo $?        # 0
$ python3 scripts/gate_round38.py --all > /tmp/a2; echo $?        # 0
$ cmp /tmp/a1 /tmp/a2; echo $?                                   # 0   byte-identical
```

No timestamp, temp-dir path, process id or duration is printed anywhere;
`INPUT_SNAPSHOT_MD5` is built from names + sizes + md5 only. Fixtures live in a
`tempfile.mkdtemp` removed in a `finally`, whose path is never printed.

---

## 8. The process rule: exactly ONE `subprocess.run`, and how that is checked

Round 37 asserted it imported no `subprocess` at all. Round 38 changes the rule to a
**counted** one, because an external `wc -l` is worth one independent ruler:

```
AST_AUDIT tool=scripts/gate_round38.py md5=faec9b9c67b4fbf1a9b5237747a5aa53 lines=2295 bytes=111919
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=True NETWORK_IMPORTS=none
AST_AUDIT_PROCESS_SITES subprocess_run=1 other=0
AST_AUDIT_SUBPROCESS_RUN_LOCATIONS=['wc_lines_via_coreutils:line1250']
AST_AUDIT_ALLOWED_SUBPROCESS_RUN=1 (the only process this tool may start: a read-only `wc -l` cross-check in `wc_lines_via_coreutils`; every other spawn API must be 0, and `other=0` says it is)
```

**Allowed `subprocess.run` sites: 1** — one call, in `wc_lines_via_coreutils`, used by
`--wc-crosscheck` and by exactly one self-test case. Every other spawn API is asserted
absent from this file's own AST (`subprocess.Popen/call/check_call/check_output/
getoutput/getstatusoutput`, `os.system/popen/execv/execvp/spawnl/spawnv/fork/forkpty/
posix_spawn`, `multiprocessing.Process`, `pty.spawn`), and `other=0` is printed by
every run. It is read-only (`["wc","-l",path]`, `check=False`, output captured and
never echoed); a failure returns `state=UNMEASURED`, so agreement can never be
claimed without a measurement.

Why the change: round 37's `0` was a *policy* number whose proof was "we do not
import the module". `1` with `other=0` is the stronger claim, because it is checked
rather than assumed — and the one call is in a mode the gate does not run.

---

## 9. What this round's `ALL_PASS` does and does not mean

The six `PASS` verdicts are **log-axis** statements:

* the log exists, is non-empty, has no `sorryAx`, no `error:` line, no kernel memcap,
  and its row count equals the source's column-0 `#print axioms` count;
* no declaration in the de-commented source is `private`, carries a custom `axiom`,
  or contains `sorry` / `admit` / `native_decide` / `Lean.ofReduceBool`-class
  escapes;
* no `def … : Prop` is a `:= True` placeholder;
* the module states at least one inhabited statement whose axiom row spends only
  `propext` / `Quot.sound` / `Classical.choice`.

It is **not** a statement that any theorem is true, and this round it is **not** a
statement about the declaration axis either, because the archive holds no
`<M>.summary` at all:

```
SCOPE=LOG_ONLY
  declaration ABSENT (spelling=NONE) -- logged only; UNAUDITED
  * FLAG MISSING_DECL module=… (no `.summary` under any of 3 spellings …) -- INFORMATIONAL: this archive files logs only, so the declaration axis is UNAUDITED and `MISSING_DECL` may not move a verdict
```

I would rather have had that axis (`EXIT=`, declared `printed/targets`, declared
`zero_axiom`, md5) and I did not invent it: `MISSING_DECL` is printed per module **and**
as a total (6), the scope is in the header, and the declaration path is still there
and is exercised by `--round 37`, where declarations exist.

## 10. The axes of this tool I still do not trust

1. **`WITNESS_PRESENT` is sound but not complete, and I did not widen it this round.**
   The imported criteria are syntactic (`∃` + `⟨…⟩`, `⟨…⟩` in a closed statement, a
   closed numeric relation). A closed assertion with no relation symbol
   (`theorem w : band1 (4 : Int) (47 : Int)`) is inhabited and is not counted; round 37
   printed those as `WITNESS_NOT_COVERED` and this round's six modules happen not to
   trigger it — luck of the archive, not a fix. Widening the whitelist weakens the
   axis and needs its own flip control.
2. **Provenance is declared, not measured.** `LEAD` vs `AMBIGUOUS` comes from the
   archive's README table; no log byte records who ran the compiler. The tool prints
   the README's md5, the label histogram and a per-module line number, and it
   *checks* the table's numbers against the bytes it measures (6/6 `agree=yes`),
   but the label itself can only be as good as the table. That is why the all-rows
   Σ is printed separately and labelled a diagnostic instead of being suppressed:
   the reader can see both and judge.
3. **The strict row ruler** (`quoted name first`) is stricter than round 37's
   substring counter. On these 8 records the two agree exactly (`agree=yes`,
   `prose=0`), so nothing is re-graded by the tightening — but a future log that
   quotes a shape word in prose would be counted *differently* by the two rounds, and
   `CROSSCHECK_ROUND37_COUNTER` is where that becomes visible.

---

## 11. Commands actually run (exit codes taken with `cmd; echo $?`, never through a pipe)

| # | command | exit | headline |
| :-: | :--- | :-: | :--- |
| 1 | `python3 scripts/gate_round38.py --selftest` | **0** | `SELFTEST_PASS=45/45`, `P=22 N=23`, `TRAPS=3`, `ARTIFACT_FLIP_CONTROLS=5/5`, `SELFTEST_ENCODES_ARTIFACT=0` |
| 2 | same, 2nd run | **0** | `cmp` byte-identical |
| 3 | `python3 scripts/gate_round38.py --all` | **0** | `AGGREGATE_6: all_pass=6 partial=0 rejected=0 failed=0`, `GATE_VERDICT=ALL_PASS` |
| 4 | same, 2nd run | **0** | `cmp` byte-identical |
| 5 | `--sigma` | **0** | `SIGMA_PRINTED=160` (LEAD-only), `SIGMA_ALL_ROWS_DIAGNOSTIC=283`, `SIGMA_VERDICT=MEASURED` |
| 6 | `--all --round 37` | **1** | 3 PASS / 2 FAIL / 1 MISSING_LOG → `GATE_VERDICT=FAIL`, `SIGMA_REFUSED=1`, **no** `SIGMA_PRINTED=` |
| 7 | `--module CaseI103Family19Band0PerClause` | **0** | `MODULE_VERDICT … = PASS`, `printed=56` (not 59), `WITNESS_PRESENT n=49` |
| 8 | `--archive-check` | **0** | `log_gate_<M>.log:6`, `MISSING_LOG=0`, `MISSING_DECL=6`, `COMPLETE` |
| 9 | `--wc-crosscheck` | **0** | `state=MEASURED wc=2295 bytecount=2295 agree=yes` |
| 10 | `--log-audit /tmp/gate_Round147UnicyclicRankOneWindow.log` | **1** | `LOG_AUDIT_VERDICT … = REJECTED_BY_MEMORY`, `MEMORY_SYMPTOM error_lines=101 printed_rows=0` (exit 1 is correct: that record is not a PASS) |
| 11 | `--log-audit …/gate_Round148RankUsedCrossWordThresholds.log` | **0** | `LOG_AUDIT_VERDICT … = PASS` (negative regression: a clean log is not flagged) |
| 12 | `--scan scratch-codex/persist-bprime/BP151VoltageSignCountExact.lean` | **0** | `targets=23 theorems=23`, `DEF_PROP all=0` |
| 13 | `python3 scripts/gate_round37.py --all --round 34` (predecessor, read-only) | **0** | `GATE_VERDICT=ALL_PASS` — the predecessor is unmodified and still runs |

Every number in this note came from one of those runs. `--all` exited **0** on the
round-38 manifest, `--selftest` exited **0**, and the two runs of each mode are
byte-identical.

---

## 12. Scope

* **No mathematics.** `PASS` describes the consistency of a gate *record*; nothing
  here asserts a theorem.
* **No build.** No `.lean` compiled, imported or invoked; no `lake build`; the memory
  dimension is read from *log bytes*, never reproduced.
* **No back-fill.** Missing log → `MISSING_LOG`; missing declaration →
  `MISSING_DECL`; 0-byte attempt → `LOG_EMPTY`; memcap → `REJECTED_BY_MEMORY`. None is
  inferred from a sibling round. A **file name** is never evidence
  (`name_is_evidence=no`), which is what the two `REJECTED_Round147_*` files test.
* **No unmeasured sum.** `SIGMA_REFUSED=1` and no `SIGMA_PRINTED=` while any included
  cell is `—`; a memory-rejected record enters no Σ at all; the Σ sums `LEAD` rows
  only, per the archive's own rule, and the all-rows figure is labelled a diagnostic.
* **Owned files only.** `scripts/gate_round38.py` and this note. No `.lean` file was
  created, edited, compiled or imported; `scripts/gate_round37.py` still md5
  `9efeb330701d5738e86cecbfb59ec52e`; no other repository file changed.
