# GATE_TOOL_ROUND40 — `scripts/gate_round40.py` (lane F8, round 40)

**TIER: EVIDENCE — a tool that measures bytes.** Every number below is re-derived, in the
same run, from a compile log, a `.lean` source or an archive directory listing. `PASS` is a
statement about the consistency of a gate *record*; it never asserts that a Lean theorem is
true, and nothing here upgrades evidence to a theorem.

> **SCOPE: this tool compiles nothing and claims no theorem is true.**
> That sentence is *printed by every mode*, immediately under the two TIER lines
> (`SCOPE:` line — `--selftest`, `--all`, `--quiet`, `--modules`, `--log-audit`,
> `--memcap`, `--scan`, `--defrows`, `--ast-crosscheck`, `--fix-move`).
> It matters more in round 40 than in round 39: both new detectors (`kernel-oom`,
> `le_rfl`) reason about a compiler this file never runs.

**No `.lean` file was compiled, imported or invoked, no `lake build` was run, no `.olean`
was opened, and no process was started at all** (`AST_AUDIT subprocess=0 compile=0
other=0`, `AST_AUDIT_WC wc_subprocess_calls=0`). All probing was done in `/tmp`
(`tempfile.mkdtemp`), and `SingleBlackEarly` / `SingleBlackFull` were not touched.

| file | lines | bytes | md5 |
| :--- | -: | -: | :--- |
| `scripts/gate_round40.py` | **2,961** | **139,842** | **`3b83e06a2aa818b10077ac593a90ee52`** |
| `research/GATE_TOOL_ROUND40.md` (this note) | — | — | in the chat hand-back (a file cannot contain its own hash) |

Predecessor, **byte-unchanged and never modified** (re-hashed before and after every run,
printed by the tool on every run as `PREDECESSOR ... PIN=yes`):

```
$ md5sum scripts/gate_round39.py scripts/gate_round40.py
6bd9458866e93e47168cbdd1991c5e68  scripts/gate_round39.py
3b83e06a2aa818b10077ac593a90ee52  scripts/gate_round40.py
$ wc -l scripts/gate_round39.py   ->  1995     $ stat -c%s  ->  90426
```

`scripts/gate_round39.py` is hashed, never imported and never executed: the tool reads its
bytes and compares to `PRED_MD5 / PRED_LINES / PRED_BYTES`. `scripts/gate_round38.py`
(md5 `faec9b9c67b4fbf1a9b5237747a5aa53`) is one rung further up and still holds.

---

## 1. Requirement 1 — one partial class becomes three, and a defect path

Round 39 printed **one** rule: *“an UNPRINTED `def : Prop` is a PARTIAL”*. That ruler fires
in both directions and it fired on the campaign. Round 40 computes the class from the
declaration head and the **docstring bytes**, never from the name's suffix:

| class | measured by | effect on the verdict |
| :--- | :--- | :--- |
| **`DECLARED_OBLIGATION`** (a) | NULLARY (`def foo : Prop`, no binder group before the final `: Prop`) **and** the immediately preceding comment block matches `\bOPEN\b` or `(?i)\bobligation\b` (`/_`-section docs and docstrings both count; only whitespace/attributes may sit between) | **never**, printed as a `FLAG` |
| **`UNDECLARED_OBLIGATION`** | NULLARY with no such docstring | unprinted ⇒ `PARTIAL` (the round-29 wart, kept); printed ⇒ `FLAG` only |
| **`PREDICATE`** (c) | parameterised: at least one binder group before the result `: Prop` **and** some theorem/lemma/example mentions the name | **never** (`FLAG PREDICATE_EXCLUDED`), it is not an obligation |
| **`PREDICATE_UNUSED`** | parameterised and no theorem mentions it | unprinted ⇒ `PARTIAL` |
| **defect path** (b) | a *printed* name with no declaration (`UNMATCHED_ROWS`), or a NULLARY obligation appearing in the **statement** of a `theorem`/`lemma`/`example` | module verdict is forced to **at most `PASS_PARTIAL`** — never `PASS`; **never `FAIL`** (the tool cannot see whether a proof is valid) |

The binder slice is `code[name_end:last_depth0_colon_before_:=]`, so
`def f (t : Int) : Prop` is parameterised (slice `" (t : Int) "`), `def f : Prop` is
nullary (slice `""`), and `def f (p : Prop) : Prop → Prop` is neither (`is_prop_type`
rejects the result type first). Both new classes are counted in one printed object:

```
PROP3 total=N declared-obligation=N undeclared-obligation=N predicate-used=N
      predicate-unused=N asserted=N degrades=N
PROP3_NAMES DECLARED_OBLIGATION=[…] UNDECLARED_OBLIGATION=[…]
      PREDICATE=[…] PREDICATE_UNUSED=[…] OBLIGATION_ASSERTED=[…]
```

### 1.1 The false positive that motivated the split — reconciled

`persist-d/CaseI105Family18Q8ClauseTable.lean` (md5
`faee13b03ef92b1e6743f818809f30dd`, 1,208 lines, 47,662 bytes):

| name | class | evidence |
| :--- | :--- | :--- |
| `ci105Band0Holds` | **`PREDICATE`** | one binder group `(t : Int)`; asserted by `theorem ci105_band0_all_hold_4 : ci105Band0Holds 4` |
| `ci105_step_open_obligation` | `DECLARED_OBLIGATION` | NULLARY; docstring `/-- OPEN: the universal single-step closure … -/` |
| `ci105_no_drift_open_obligation` | `DECLARED_OBLIGATION` | NULLARY; docstring `/-- OPEN.  No drift at depth cap105 t … -/` |
| `ci105_q8_full_linear_excess_open_obligation` | `DECLARED_OBLIGATION` | NULLARY; docstring `/-- OPEN.  The sharp linear excess bound for q = 8 … -/` |

```
PROP3 total=4 declared-obligation=3 undeclared-obligation=0 predicate-used=1
      predicate-unused=0 asserted=0 degrades=0
PROP3_NAMES DECLARED_OBLIGATION=['ci105_no_drift_open_obligation',
      'ci105_q8_full_linear_excess_open_obligation',
      'ci105_step_open_obligation'] UNDECLARED_OBLIGATION=[] 
      PREDICATE=['ci105Band0Holds'] PREDICATE_UNUSED=[] OBLIGATION_ASSERTED=[]
MODULE_VERDICT CaseI105Family18Q8ClauseTable = PASS
```

Round 39 printed, on the same bytes:

```
PARTIAL UNPRINTED_DEF_PROP=['ci105Band0Holds', 'ci105_step_open_obligation',
  'ci105_no_drift_open_obligation', 'ci105_q8_full_linear_excess_open_obligation']
  (an obligation with no axiom row: the round-29 PASS_PARTIAL case)
MODULE_VERDICT CaseI105Family18Q8ClauseTable = PASS_PARTIAL
```

so round 39 degraded the module on **four** names and round 40 degrades on **zero**. Both
numbers are pinned in one control (`pos_round39_false_positive_vs_round40_degrade` →
`4/0`): three names are advertised-open obligations and one is not an obligation at all.
`Round149RankOneCorridorTenRepair` is the mirror case — one genuine NULLARY declared
obligation (`r149_unicyclic_revisit_le_one_open`, docstring `**OPEN (NOT PROVED, NOT
REFUTED)**`) — and round 39 degraded *that* one too:

```
PROP3 total=1 declared-obligation=1 undeclared-obligation=0 predicate-used=0
      predicate-unused=0 asserted=0 degrades=0
MODULE_VERDICT Round149RankOneCorridorTenRepair = PASS      (round 39: PASS_PARTIAL)
```

**The metric did not get weaker, it got specific:** the two names that round 39 degraded on
real evidence and round 40 no longer degrades are each *printed* with the reason
(`FLAG DECLARED_OBLIGATION_UNPRINTED=…`, `FLAG PREDICATE_EXCLUDED=…`), and the names that
must still degrade still do (see §2.3 and the `PASS_PARTIAL` controls).

---

## 2. Requirement 2a — the kernel memory cap is its own axis

### 2.1 The real record

`research/gate-logs-2026-12-10-round39/gate_A314.log` — md5
`523936c234a8bc763bfcf161fac5b55b`, 6,017 bytes, 77 lines, a Lead-gate record
(`# LEAD-GATE A314CutFreeEightThirteen 2026-12-10T20:50:41+08:00 lean -M1536
-DwarningAsError=true` / `EXIT=1 wall=12s`). Measured by `--memcap` (a mode that takes any
log, any name):

```
MEMCAP_AUDIT class=kernel-oom kernel_oom_markers=22 error_lines=25
             plain_error_lines=3 tagged_error_lines=1 maxerrors_lines=0 exit=1
             distinct_from_type_error=yes
MEMCAP_SUM memcap+plain+maxerrors=22+3+0=25 error_lines=25 sums=yes
MEMCAP_PLAIN_ERRORS n=3 ['…:125:4: error: No goals to be solved',
                         '…:132:2: error: Tactic `constructor` failed: no applicable constructor found',
                         '…:220:8: error(lean.unknownIdentifier): Unknown identifier `le_rfl`']
MEMCAP_VERDICT=kernel-oom                     (exit 1: a non-PASS record)
```

`kernel-oom` is a RESOURCE refusal: the kernel emits
`(kernel) excessive memory consumption detected` **before** it checks the declaration, so no
proof was evaluated and no mathematics was refuted. `type-error` is a real rejected
declaration. The two are printed on separate fields and never added together
(`MEMCAP_SUM` shows the three fields *partition* the diagnostic lines: nothing double
counted, nothing dropped).

### 2.2 Two round-39 rulers this fixes

1. **The tagged error line.** Round 39's `ERROR_RE` was `^…\berror:…$` and could not match
   `error(lean.unknownIdentifier):`. It measured `errors=2` on a log with three
   non-memory error lines. Round 40's `ERR_LINE_RE` accepts the optional `(tag)`;
   `pos_tagged_error_line_is_counted` (→ `1`) pins it, and
   `neg_memcap_count_is_not_error_count` (→ `25 != 22`) pins that the memory count is not
   the error count.
2. **The verdict word.** Round 39 set `REJECTED_BY_MEMORY` and then let the `sorryAx` branch
   overwrite it with `FAIL`, so “the kernel refused to check” and “the proof failed”
   printed the same word. Round 40 makes the memory branch terminal and keeps the
   `sorryAx` rows on their own axis as a *consequence*:

```
REASON MEMCAP markers=22 of error_lines=25 (the kernel refused to check: a resource
       excursion, not a failed proof and not a zero to sum)
REASON SORRYAX_FROM_MEMORY_RECOVERY rows=7 (the source has sorry=0: Lean synthesised the
       axiom while recovering from the refusal -- a CONSEQUENCE, not an independent failure)
MODULE_VERDICT A314CutFreeEightThirteen = REJECTED_BY_MEMORY      (round 39: FAIL)
```

`REJECTED_BY_MEMORY` still lands in the four-name aggregate's `rejected` column, so the
campaign word is unchanged in severity; only the *name of what happened* changed.
`neg_a314_verdict_is_not_fail` (`!= FAIL`) and `neg_memcap_is_not_a_theorem_failure`
(`!= FAIL`) pin the split in both directions, and `pos_a314_source_clean_log_dirty`
(`0/7`) pins the round-39 rule-4 instance: **the source contains no `sorry`, the log has
7 `sorryAx` rows.**

### 2.3 The other defect on that record (reported, not repaired)

```
PARTIAL TARGET_SKEW targets=26 printed=23 (a declaration was asked for and no row came back)
PARTIAL UNDECLARED_OBLIGATION_UNPRINTED=a314_honesty_boundary
DEFECT OBLIGATION_ASSERTED=a314_honesty_boundary (l354: a NULLARY `def : Prop` that a
       theorem/lemma/example asserts; the file is claiming the gap closed)
DEFECT LERFL_IN_LOG_SOURCE_CLEAN (the log rejects `le_rfl` but the source on disk no longer
       contains it: the record was made against DIFFERENT source bytes -- md5 skew,
       reported, not repaired)
FLAG MEMCAP_VERDICT_IS_TERMINAL=yes
```

---

## 3. Requirement 2b — the `le_rfl` detector

This core build has **no `le_rfl`**; `Nat.le_refl` is the replacement. A source that uses it
cannot compile, and the failure is the tagged error line above — an error round 39 could not
even count. Round 40 measures it twice per source:

```
LERFL_AUDIT code_hits=0 raw_hits=0 doc_only=no nat_le_refl_hits=1 code_lines=[]
            replacement=Nat.le_refl                 (A314 source on disk)
LERFL_AUDIT code_hits=1 raw_hits=1 doc_only=no nat_le_refl_hits=0 … (fixture, positive)
LERFL_AUDIT code_hits=0 raw_hits=1 doc_only=yes …   (fixture: only a docstring mentions it)
```

`code_hits` runs on the **de-commented** text (`strip_comments`), so a docstring that says
“use `Nat.le_refl` instead of `le_rfl`” is not a hit; `raw_hits` counts the raw bytes.
The word boundary excludes `s40_le_rfl_helper` (`neg_le_rfl_in_a_longer_name_is_not_a_hit`).
The rule:

* `le_rfl` in CODE **+ a log with no error line ⇒ `LERFL_IN_SOURCE_WITH_CLEAN_LOG`**, a
  DEFECT PATH: the log cannot belong to those source bytes (a stale record). Verdict at most
  `PASS_PARTIAL`. Pinned by `pos_lerfl_in_source_with_clean_log_is_a_defect` → `1`.
* `le_rfl` in the log **while the source is clean ⇒ `LERFL_IN_LOG_SOURCE_CLEAN`**: source/log
  skew, reported as a `DEFECT` (it fires on the real A314 record, §2.3).
* `le_rfl` in code with a log that already rejects it ⇒ `FLAG` (the log already rejected the
  file).

The tool reads bytes; **it does not verify that `Nat.le_refl` exists** (it compiles nothing).
That the replacement is what the repair used is a *measurement of the source*:
`pos_a314_source_repaired_to_nat_le_refl` → `0/1` (zero `le_rfl` hits, one `Nat.le_refl`).

---

## 4. Requirement 3 — `SELFTEST_PASS=<P>/<P+N>`, `P` and `N` printed apart

`P ≠ N` **by construction** (52 vs 30), so the right shape and round 30's wrong shape are
different strings:

```
$ python3 scripts/gate_round40.py --selftest          # exit 0
SELFTEST_PASS=82/82
SELFTEST_PASS_FORMAT numerator=82 denominator=82 = P+N = 52+30; denominator_is_len_of_controls=yes
positive=52/52
negative=30/30
SELFTEST_ROUND30_SHAPE=52/82 (the WRONG shape -- numerator = pos_pass, denominator = P+N -- printed only so a reader can see it is a DIFFERENT string from SELFTEST_PASS=82/82; P != N in this file, so the two cannot be confused)
SELFTEST_DENOM_IS_P_PLUS_N=yes P=52 N=30 DENOM=82
SELFTEST_CASES=82 POSITIVE=52 NEGATIVE=30 SKIPPED=0 DISTINCT_NAMES=82 P_NE_N=yes
ARTIFACT_CHECK literal_expectation_cases=81/82 exempt=['neg_artifact_mutation_detected'] …
ARTIFACT_FLIP_CONTROLS=2/2 (each changes the COUNTED OBJECT -- a declaration's kind, a log axiom set -- never a label)
SELFTEST_DETERMINISM same_record_audited_twice_equal=yes
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0 (no expectation in this file is produced by calling the function under test for its own answer; the one exemption is named above and counted)
SELFTEST_THREE_CLASS=DECLARED_OBLIGATION|UNDECLARED_OBLIGATION|PREDICATE(+PREDICATE_UNUSED) covered_by_controls=yes
SELFTEST=OK
```

Two consecutive `--selftest` runs are **byte-identical** (`diff` empty; both
`md5 = 0ba97686f09a6c5c78510d7281332e3b` at the time of writing, and the tempdir path is
deliberately not printed). 52 positive + 30 negative controls, **none skipped** (every real
input named in `REG` exists).

### 4.1 The controls (all `PASS`)

**Positive (52):** `pos_ci105_three_class_counts`, `pos_ci105_declared_obligation_names`,
`pos_ci105_band0holds_is_a_predicate`, `pos_ci105_verdict_is_pass`,
`pos_round39_false_positive_vs_round40_degrade`, `pos_r149_three_class_counts`,
`pos_r149_verdict_is_pass`, `pos_a314_three_class_counts`,
`pos_a314_asserted_obligation_name`, `pos_a314_self_comment_contradicted`,
`pos_a314_log_memcap_counts`, `pos_a314_log_sorryax_rows`, `pos_a314_log_printed_rows`,
`pos_a314_log_wrapped_rows`, `pos_a314_log_le_rfl`,
`pos_a314_source_repaired_to_nat_le_refl`, `pos_a314_verdict_is_kernel_oom`,
`pos_a314_source_clean_log_dirty`, `pos_ghost_row_is_a_defect_path`,
`pos_fixture_three_class_counts`, `pos_fixture_declared_obligation_never_degrades`,
`pos_unused_predicate_is_partial`, `pos_undeclared_obligation_is_partial`,
`pos_asserted_obligation_is_a_defect`, `pos_asserted_obligation_is_named`,
`pos_parameterised_assertion_is_not_an_obligation`, `pos_def_row_split`,
`pos_def_prop_row_is_not_an_axiom_free_theorem`, `pos_decomment_scan`, `pos_le_rfl_in_code`,
`pos_le_rfl_replacement_is_nat_le_refl`,
`pos_lerfl_in_source_with_clean_log_is_a_defect`, `pos_memcap_class_and_counts`,
`pos_mixed_memcap_counts`, `pos_tagged_error_line_is_counted`,
`pos_typeerror_class_and_counts`, `pos_log_sorryax_with_clean_source`,
`pos_aggregate_partition`, `pos_fixmove_first_run`, `pos_fixmove_bytes_preserved`,
`pos_fixmove_refuses_a_young_file`, `pos_numeral_lines_are_not_rows`,
`pos_duplicate_rows_are_counted_separately`, `pos_r148_defrow_metric`,
`pos_r148_defrow_names`, `pos_casei103_non_row`, `pos_a310_doc_vs_name`,
`pos_a310_defrow`, `pos_parameterised_def_prop_s102`,
`pos_parameterised_def_prop_botflux`, `pos_naive_ruler_misses_both`,
`pos_ruler_rejects_non_Prop_result_types`.

**Negative (30):** `neg_ci105_band0holds_is_not_declared_obligation`,
`neg_ci105_is_not_partial`, `neg_r149_is_not_partial`, `neg_a314_verdict_is_not_fail`,
`neg_memcap_count_is_not_error_count`, `neg_memcap_is_not_a_type_error`,
`neg_type_error_is_not_kernel_oom`, `neg_fixture_declared_obligation_is_not_partial`,
`neg_unused_predicate_is_not_pass`, `neg_undeclared_obligation_is_not_pass`,
`neg_undeclared_obligation_is_not_declared`, `neg_asserted_obligation_is_not_pass`,
`neg_le_rfl_in_a_docstring_is_not_code`, `neg_le_rfl_in_a_longer_name_is_not_a_hit`,
`neg_comment_sorry_is_not_code`, `neg_clean_log_is_not_fail`,
`neg_leaky_source_is_not_pass`, `neg_memcap_is_not_a_theorem_failure`,
`neg_absent_record_is_not_pass`, `neg_def_prop_row_is_not_in_theorem_rows`,
`neg_sigma_does_not_count_def_rows_as_theorems`, `neg_fixmove_second_run_moves_nothing`,
`neg_r148_zero_theorems_is_not_sixteen`, `neg_casei103_line_count_is_not_printed`,
`neg_a310_docstring_does_not_agree`, `neg_no_wc_subprocess`, `neg_no_compile_call`,
`neg_ghost_row_is_not_pass`, `neg_a314_log_is_not_clean`,
`neg_artifact_mutation_detected` (the ONE non-literal expectation, named in
`ARTIFACT_CHECK`, counted in the denominator).

Every fixture is a TEXT fixture: no fixture is compiled, and none needs to compile. The
negative controls are all *“must not”* assertions: `neg_type_error_is_not_kernel_oom` is the
one the brief asked for explicitly — a log with two plain type errors and no marker is
`type-error`, and the detector cannot be talked into `kernel-oom`.

---

## 5. Requirement 4 — the inherited rules, kept and re-measured

| rule | printed object | pinned by |
| :--- | :--- | :--- |
| four-name aggregate, `MISSING` separate | `AGGREGATE_PARTITION`, `AGGREGATE_FOUR_NAMES`, `GATE_VERDICT`, `AGGREGATE_WART_CHECK` | `pos_aggregate_partition` → `1/0/1/0/1=REJECTED_PRESENT` |
| de-commented `sorry`/`admit` scan | `SOURCE_SORRY in_code=0 admit_in_code=0 raw_hits=4` | `pos_decomment_scan` → `0/0/4/3`, `neg_comment_sorry_is_not_code` |
| `sorryAx` from **log** bytes only | `ROW_AUDIT_SORRYAX`, `SORRYAX_FROM_MEMORY_RECOVERY` | `pos_log_sorryax_with_clean_source` → `FAIL/1/0` |
| byte-count line ruler, no `wc -l` | `ROW_AUDIT … log_lines=`, `WC_CROSSCHECK … via_newline_bytes=yes` | `neg_no_wc_subprocess`, `AST_AUDIT_WC wc_subprocess_calls=0` |
| `--fix-move` rename, byte-checked, age-guarded, idempotent | `FIX_MOVE_ITEM … BYTES_PRESERVED=yes`, `FIX_MOVE_SUMMARY moved=0` on run 2 | `pos_fixmove_first_run` → `1/1/0`, `pos_fixmove_bytes_preserved`, `neg_fixmove_second_run_moves_nothing` → `0` |
| AST audit: zero compile / zero process | `AST_AUDIT_ALLOWED … subprocess=0 … compile=0 … other=0`, `AST_AUDIT_OK=yes` | `neg_no_compile_call` → `0`, `neg_no_wc_subprocess` → `0` |
| the round-39 def-row rule (a printed `def` is not an axiom-free theorem) | `DEFROW`, `DEFROW_ZERO_AXIOM`, `DEFROW_RULE` | `pos_def_prop_row_is_not_an_axiom_free_theorem` → `3/1`, `neg_def_prop_row_is_not_in_theorem_rows` |

Live `--fix-move` probe (in `/tmp`, on a file this tool wrote itself, then removed):

```
$ … --fix-move --stray-dir /tmp/f8r40/stray --min-age 0
FIX_MOVE_ITEM module=F8Probe from=/tmp/f8r40/stray/gate_F8Probe.log to=/tmp/f8r40/arch/gate_F8Probe.log md5_before=253bcac7dd806bb7cf57dc19f71f2fa0 md5_after=253bcac7dd806bb7cf57dc19f71f2fa0 BYTES_PRESERVED=yes
FIX_MOVE_SUMMARY moved=1 eligible=1 refused=0 dry_run=no
$ … --fix-move … (second identical run)
FIX_MOVE_NOOP module=F8Probe why=DEST_PRESENT
FIX_MOVE_SUMMARY moved=0 eligible=0 refused=0 dry_run=no
```

---

## 6. The real run: `--all`

```
$ python3 scripts/gate_round40.py --all          # 221 lines, exit 0
ROUND=40 MODE=all ARCHIVE=research/gate-logs-2026-12-10-round39 modules=3
  PROP3 total=1 declared-obligation=1 … degrades=0
  MODULE_VERDICT Round149RankOneCorridorTenRepair = PASS
  PROP3 total=4 declared-obligation=3 undeclared-obligation=0 predicate-used=1 … degrades=0
  MODULE_VERDICT CaseI105Family18Q8ClauseTable = PASS
  PROP3 total=2 declared-obligation=1 undeclared-obligation=1 … asserted=1 degrades=2
  MEMCAP_AUDIT class=kernel-oom kernel_oom_markers=22 error_lines=25 plain_error_lines=3 … exit=1
  LADDER memcap=22 error_lines=25 plain_errors=3 sorryax_rows=7 printed=23 src_sorry=0 forbidden=0 axiom_decls=0 defects=2 soft=2 => REJECTED_BY_MEMORY
  MODULE_VERDICT A314CutFreeEightThirteen = REJECTED_BY_MEMORY
AGGREGATE_PARTITION all_pass=2 partial=0 rejected=1 failed=0 missing=0 (modules=3 present=3)
AGGREGATE_FOUR_NAMES=ALL_PASS|PARTIAL_PRESENT|REJECTED_PRESENT|FAIL severity=FAIL>REJECTED_PRESENT>PARTIAL_PRESENT>ALL_PASS computed_from=AGGREGATE_PARTITION
AGGREGATE_REASON=A314CutFreeEightThirteen=REJECTED_BY_MEMORY
GATE_VERDICT=REJECTED_PRESENT  (aggregate)
PROP3_SIGMA declared-obligation=4 undeclared-obligation=0 predicate-used=1 predicate-unused=0 obligation-asserted=0
SIGMA_TOTALS printed=278 theorem-rows=278 def-rows=0 def-Prop-rows=0 zero-axiom-rows=8 AXIOM-FREE-THEOREMS=8 choice-rows=15
PREDECESSOR tool=scripts/gate_round39.py md5=6bd9458866e93e47168cbdd1991c5e68 lines=1995 bytes=90426 PIN=yes
AST_AUDIT subprocess=0 os.system=0 eval=0 exec=0 compile=0 other=0
INPUT_SNAPSHOT_MD5=3fb8a2b52a68fc98a437aaacf6e16e9a (names + sizes + md5 of 6 inputs; no mtime, so a second run is identical)
MOVE_ELIGIBLE=2 (nothing was moved: `--fix-move` is never implied)
AGGREGATE_WORD_CONSISTENT=yes
ALL_EXIT_RULE_LEGACY=0 iff (GATE_VERDICT==ALL_PASS and AST clean and predecessor pin yes) -> 1
GATE_VERDICT_IS_CAMPAIGN_WORD=yes (it is NOT the exit code: GATE_VERDICT=REJECTED_PRESENT reports the CAMPAIGN's record state, including the real kernel-OOM record in this archive)
REGRESSION_EXPECT module=Round149RankOneCorridorTenRepair pinned=PASS measured=PASS match=yes
REGRESSION_EXPECT module=CaseI105Family18Q8ClauseTable pinned=PASS measured=PASS match=yes
REGRESSION_EXPECT module=A314CutFreeEightThirteen pinned=REJECTED_BY_MEMORY measured=REJECTED_BY_MEMORY match=yes
REGRESSION_EXPECT_OK=3/3 (a verdict that MOVED is a measurement that moved; it is printed, not smoothed)
ALL_EXIT_RULE=0 iff (SELFTEST=OK and own AST clean and predecessor pin yes and every REGRESSION_EXPECT matched) -> 0
ALL_EXIT_CODE_MEANS_TOOL_CONSISTENT=yes (a wrong measurement breaks a selftest control or a pinned expectation, so it cannot exit 0)
END_RUN round=40 mode=all
```

Two consecutive `--all` runs are byte-identical too. **`GATE_VERDICT=REJECTED_PRESENT` is the
truth about this archive**: one real record in it really did fail the Lead gate. A tool that
printed `ALL_PASS` over these three records would be lying about `A314`. That is why the
exit code and the campaign word are two different objects here (§7 C5).

The `--all` manifest is `Round149` + `CaseI105` + `A314CutFreeEightThirteen`, i.e. exactly the
two records whose verdict the three-class fix moves plus the one record that is a real
kernel-OOM failure. Nothing was dropped to make a green light: the red module is *in* the
aggregate.

---

## 7. CONFLICT REPORT — where the brief was wrong or imprecise

**C1. The pinned md5 of `A314CutFreeEightThirteen.lean` is stale.**
The brief gives `444a11db05cf0f80b82a799b68f96714`. The bytes on disk are
`5012fca9d73d560084bb5d6dad67e642` (19,541 bytes, 418 lines). The source mtime is
`2026-12-10 20:51:51`, i.e. **70 s after** the gate log (`20:50:41`), and the `le_rfl` the
log rejects at line 220 is gone: line 217 now reads `exact Nat.le_refl _`. So
`444a11db…` is a **pre-repair** value and the live source cannot anchor a `le_rfl` positive.
Round 40 anchors the positive on the **log byte** (`pos_a314_log_le_rfl` → `1`) plus text
fixtures, and pins the repaired source as a negative
(`pos_a314_source_repaired_to_nat_le_refl` → `0/1`).

**C2. “25 errors, 22 memcap, plus `le_rfl` and two tactic errors” — arithmetically right,
under-counted by round 39.** 22 + 3 = 25 exactly. Round 39 could only see 2 of the 3
non-memory errors because its ruler was `error:` and the `le_rfl` line is
`error(lean.unknownIdentifier):`. The brief is correct; round 39 was not.

**C3. `ci105Band0Holds` — the brief's reading is right.** One binder group `(t : Int)` before
the result `: Prop`, asserted by `theorem ci105_band0_all_hold_4 : ci105Band0Holds 4`. Round 39
counted it as a `def-Prop` obligation and degraded `CaseI105` to `PASS_PARTIAL` naming four
names; round 40 degrades none.

**C4. Class (b), applied literally, fires on a *proved* obligation in A314.**
`a314_honesty_boundary` is a NULLARY `def : Prop` whose docstring is *not* an OPEN marker
(“The file's proved facts, conjoined (a real `Prop`, never `:= True`)”), and
`theorem a314_honesty_boundary_holds : a314_honesty_boundary` asserts it. The brief says an
asserted obligation is a real defect path, so round 40 reports a `DEFECT` and caps the
verdict at `PASS_PARTIAL` **without claiming the proof is wrong** (the tool cannot see a
kernel). Worse, A314's own trailing comment (line 415) says both `def : Prop` names are
“never asserted”, which is false at line 364: the source contradicts itself, and
`pos_a314_self_comment_contradicted` measures that (`CONTRADICTED`). A reader can now hold
both facts at once instead of choosing one.

**C5. `--all`'s exit code had to change meaning, and that is flagged, not hidden.**
The brief pins no exit code for `--all`. Round 39's rule (`0` iff `ALL_PASS`) is unusable
here for an honest reason: one archive record is a genuine kernel-OOM failure, so the rule
would print a permanent `1` and train the reader to ignore the code. Round 40 keeps the
campaign word (`GATE_VERDICT`, §6) and puts the exit code on the **tool's** consistency
(selftest OK, own AST clean, predecessor pin, aggregate word consistent, every pinned
`REGRESSION_EXPECT` matched). Both rules are printed every run
(`ALL_EXIT_RULE` and `ALL_EXIT_RULE_LEGACY`), and a wrong measurement still cannot exit 0 —
it breaks a control or a pin. This is a change of **meaning**, not a weakening of the check.

**C6. A314's log has 26 row *starts* but 23 *complete* rows.** Three rows are wrapped by
`set_option format.width 200`, so a row-start ruler overstates the axiom-row count by 3;
round 39's `printed=23` is the right number and the 3 wrapped rows land in `non_row=50`.
Both are pinned (`pos_a314_log_wrapped_rows` → `26/23`).

**C7. Not a conflict, but worth stating: `--log-audit` exits 1 on a non-PASS record**
(`LOG_AUDIT_VERDICT=REJECTED_BY_MEMORY`, exit 1 on the A314 log) — the round-39 contract for
that mode, kept.

---

## 8. Reproduction — exact commands and their real output

```
$ python3 -m py_compile scripts/gate_round40.py            # exit 0, no output
$ python3 scripts/gate_round40.py --selftest               # exit 0  -> SELFTEST=OK, 82/82
$ python3 scripts/gate_round40.py --selftest | md5sum      # run twice: identical (0ba97686…)
$ python3 scripts/gate_round40.py --all                    # exit 0  -> see §6
$ python3 scripts/gate_round40.py --memcap research/gate-logs-2026-12-10-round39/gate_A314.log   # exit 0
$ python3 scripts/gate_round40.py --log-audit research/gate-logs-2026-12-10-round39/gate_A314.log # exit 1
$ python3 scripts/gate_round40.py --scan scratch-codex/persist-d/CaseI105Family18Q8ClauseTable.lean
$ python3 scripts/gate_round40.py --ast-crosscheck         # exit 0 -> AST_CROSSCHECK_OK=yes
$ python3 scripts/gate_round40.py --modules Round149RankOneCorridorTenRepair,CaseI105Family18Q8ClauseTable \
        --archive research/gate-logs-2026-12-10-round39     # ALL_PASS, exit 0
```

The last line is the *ledger* view: without the kernel-OOM record, the two fixed records are
`ALL_PASS` and `ALL_EXIT_RULE_LEGACY -> 0`. The `--all` view includes the failed record and
prints `REJECTED_PRESENT`. Same bytes, two honest questions.

---

## 9. What this tool still cannot do

* It does not decide mathematics and does not re-grade any theorem; a `PASS` is about a
  gate **record**.
* It cannot tell whether a `theorem`'s proof is correct — it reads the row Lean printed. A
  correct-looking row for a file that was never compiled is reproducible by hand.
* It cannot see a `sorry` produced through a macro, and it cannot see a `def : Prop` in an
  imported module (the three-class metric is about the gated module's own source file).
* It does not verify that `Nat.le_refl` exists: it compiles nothing.
* It cannot distinguish “the kernel ran out of memory at `-M1536`” from “the kernel would
  run out of memory at any useful cap” — it reports the marker, not a budget.
* It does not repair an archive: `--fix-move` relocates a record between two paths and never
  edits a byte of a log or a source. The A314 source/log md5 skew (§2.3, C1) is **reported,
  not repaired**.
