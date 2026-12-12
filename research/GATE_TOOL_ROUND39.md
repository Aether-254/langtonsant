# GATE_TOOL_ROUND39 — `scripts/gate_round39.py` (lane F8, round 39)

**TIER: EVIDENCE — a tool that measures bytes.** Every number below is re-derived, in
the same run, from a compile log, a `.lean` source or an archive directory listing.
`PASS` is a statement about the consistency of a gate *record*; it never asserts that a
Lean theorem is true, and nothing here upgrades evidence to a theorem. **No `.lean` file
was compiled, imported or invoked, no build was run, no `.olean` was opened, and no
process was started at all** — round 38 spent one sanctioned `subprocess.run(["wc","-l"])`;
round 39 spends none and computes the same ruler from newline bytes.

| file | `wc -l` | bytes | md5 |
| :--- | -: | -: | :--- |
| `scripts/gate_round39.py` | **1,995** | **90,426** | **`6bd9458866e93e47168cbdd1991c5e68`** |
| `research/GATE_TOOL_ROUND39.md` (this note) | — | — | in the chat hand-back (a file cannot contain its own hash) |

`scripts/gate_round38.py` is **byte-unchanged** (md5 `faec9b9c67b4fbf1a9b5237747a5aa53`,
2,295 lines, 111,919 bytes) and is *hashed, never imported and never executed* — the
round-37 tool it pinned (`9efeb330701d5738e86cecbfb59ec52e`) is untouched one rung
further up. **The instrument here is `md5sum`, not `git status`:** in this checkout
`scripts/gate_round37.py` and `scripts/gate_round38.py` are *untracked* (`??`), so git
prints their names whatever their bytes are and cannot witness "unchanged" — the two md5s
above do. The only files this lane created are the two named in the brief:

```
$ md5sum scripts/gate_round37.py scripts/gate_round38.py
9efeb330701d5738e86cecbfb59ec52e  scripts/gate_round37.py
faec9b9c67b4fbf1a9b5237747a5aa53  scripts/gate_round38.py
```

```
$ python3 scripts/gate_round39.py --selftest      # exit 0
$ python3 scripts/gate_round39.py --quiet         # exit 1  (PARTIAL_PRESENT — see §4)
$ python3 scripts/gate_round39.py --modules Round149RankOneCorridorTenRepair,CaseI105Family18Q8ClauseTable --archive /tmp/gate39   # exit 1, same reason
$ python3 scripts/gate_round39.py --ast-crosscheck
$ python3 scripts/gate_round39.py --log-audit PATH | --scan FILE.lean | --defrows FILE.lean
$ python3 scripts/gate_round39.py --modules <...> --archive DIR --fix-move [--dry-run] [--min-age N] [--stray-dir D]
```

`--quiet` exits **1** because the aggregate it computes is `PARTIAL_PRESENT`. That is the
measurement, not a bug, and §4 says why.

---

## 1. The three fixed regressions, measured on the campaign's own bytes

Each is a real file in this repository, read on every `--selftest`; if one is absent the
control is **SKIPPED and NAMED** and leaves the denominator (§5).

### (a) `Round148RankUsedCrossWordThresholds` — the printed `def` rows (round-38 D5)

```
$ python3 scripts/gate_round39.py --defrows scratch-codex/persist-c/Round148RankUsedCrossWordThresholds.lean
SCAN_TARGETS theorems=23 defs=4 abbrevs=5 print_targets=26
...
SCAN_DEF_PROP n=2 names=['r148_blank_dominates', 'r148_cross_word_global_open']
SCAN_DEF_OTHER n=2 names=['r148_threshold_def', 'r148_words_others']
```

```
case=pos_r148_defrow_metric        kind=POS PASS expected=26/23/3/2/18/15 got=26/23/3/2/18/15
case=pos_r148_defrow_names         kind=POS PASS expected=r148_blank_dominates;r148_cross_word_global_open|r148_threshold_def
case=neg_r148_zero_theorems_is_not_sixteen kind=NEG PASS expected=!=16 got=15
case=neg_def_prop_row_is_not_in_theorem_rows kind=NEG PASS expected=!=yes got=no
```

`prints/theorem-rows/def-rows/def-Prop-rows/zero-rows/zero-theorems` = **26/23/3/2/18/15**.
The log holds 26 row lines (`grep -c "depends on axioms\|does not depend on any axioms"`),
the source holds 23 `theorem`/`lemma` declarations, and **three** of the 26 printed names
are `def`s. `#print axioms` answers "does not depend on any axioms" for all three, because
a `def` has no proof to depend on axioms.

### (b) `CaseI103Family19Band0PerClause` — the log's three bare numeral lines

```
$ head -3 research/gate-logs-2026-12-10-round37/gate_CaseI103Family19Band0PerClause.log
10
10
20
```
```
case=pos_casei103_non_row                     kind=POS PASS expected=56/3/10|10|20 got=56/3/10|10|20
case=neg_casei103_line_count_is_not_printed   kind=NEG PASS expected=!=59 got=56
```

The record is 59 newline bytes, of which 56 are rows and 3 are `#eval` output lines.
A line counter says 59; the strict ruler says 56, and the three numeral lines are printed
as `ROW_AUDIT_NON_ROW` so they are counted by nothing.

### (c) `A310` — docstring `BREAKS at L = 11` vs theorem `…_breaks_at_L12`

```
$ python3 scripts/gate_round39.py --defrows scratch-codex/persist-a-width/A310CutFreeEightTwelveRepair.lean | tail -1
SCAN_DOC_VS_NAME state=CONFUSABLE pairs=[(11, 12, 1)]
```
```
case=pos_a310_doc_vs_name              kind=POS PASS expected=CONFUSABLE/11/12/1 got=CONFUSABLE/11/12/1
case=neg_a310_docstring_does_not_agree  kind=NEG PASS expected=!=agree got=disagree
case=pos_a310_defrow                   kind=POS PASS expected=134/134/0 got=134/134/0
```

The tool **measures** the pair and classifies it. `delta = name_L − doc_L = 1`, so the
docstring's "BREAKS at `L = 11`" (last `L` at which the law holds) and the theorem's
`L12` (first `L` at which it breaks) are reconcilable: the classification is
`CONFUSABLE`, **not** `CONTRADICTION`. A `delta ≠ 1` pair would print `CONTRADICTION`.
This is a quoting hazard, not a false theorem — and the record's own "zero `def : Prop`
rows printed" claim for `A310` is *still true*, because its one `def : Prop`
(`a310_honesty_boundary`) is printed nowhere at all (§4).

---

## 2. Requirement 3 — the def-row metric is now a per-module printed object

```
  DEFROW prints=26 distinct=26 theorem-rows=23 def-rows=3 (def-Prop-rows-printed=2 + def-other-rows=1) abbrev-rows=0 unmatched=0 ambiguous=0
  DEFROW_ZERO_AXIOM zero-axiom-rows=18 zero-axiom-theorems=15 def-Prop-rows-in-zero=2 def-other-rows-in-zero=1 abbrev-rows-in-zero=0 unmatched-in-zero=0 excluded-from-theorem-count=3
  DEFROW_NAMES def-Prop=['r148_blank_dominates', 'r148_cross_word_global_open'] def-other=['r148_threshold_def'] fake-body-printed=[]
  DEFROW_RULE printed-def-is-not-an-axiom-free-theorem=ENFORCED excluded=3 (a `def` prints 'does not depend on any axioms' because it has no proof, not because it has no axioms)
```

The rule is enforced in the code path that produces every total (`defrow_metric`), not
asserted in a sentence: `zero-axiom-theorems` is built only from rows whose printed name
resolves to a `theorem`/`lemma` declaration in the gated module's **source**. A printed
name with no declaration is `unmatched` → the module is `PASS_PARTIAL` and no zero-axiom
count for it may be quoted (§4). `abbrev : Prop` is counted on its own line for the same
reason. `def-Prop-rows-printed > 0` is a **FLAG and does not change the verdict** (round-38
rule); an **unprinted** `def : Prop` is a **PARTIAL** (round-29 rule, re-measured).

### 2.1 A correction this metric forces: the round-38 corrigendum is still off by one

Round-38 D5's corrected line reads **"26 printed rows / 23 theorem rows / 16 zero-axiom
theorems / 18 zero-axiom rows (2 of them `def : Prop`)"**. Measured here, on the same
log: **15** zero-axiom theorems, not 16. `18 − 3 = 15`, and the third def row is the one
the corrigendum left in the theorem column:

| printed def row | declaration | body | prints | is it a theorem? |
| :--- | :--- | :--- | :--- | :-: |
| `r148_blank_dominates` | `def : Prop` | `∀ w ∈ …, rUsedUpTo w N ≤ …` (refuted below) | "does not depend on any axioms" | no |
| `r148_cross_word_global_open` | `def : Prop` | `∀ w ∈ …, …` (open) | "does not depend on any axioms" | no |
| `r148_threshold_def` | `def : Nat` | `(List.range (r148_H+1)).findIdx …` | "does not depend on any axioms" | no |

`r148_threshold_def` is **not** a `def : Prop` (it is `Nat`-valued), so it does not inflate
the *obligation* count — but it does inflate the *zero-axiom* column, which is the column
D5 was about. `neg_r148_zero_theorems_is_not_sixteen` fails if 16 is ever reproduced.

**The brief's item 4(a) inherits the same slip**: "`Round148`'s 3 def-Prop rows" is
`3 def rows, 2 of them def : Prop`; the tool prints both numbers on separate lines
(`def-Prop-rows-printed=2 + def-other-rows=1`) so the two cannot be confused again.

---

## 3. Requirement 2 — the round-30 format defect, fixed and printed

Round 30's defect: `SELFTEST_PASS=50/44`, i.e. the numerator was `pos_pass` and the
denominator `P+N`, on adjacent lines, and a reader concatenated two totals. Round 39
prints three explicit ratios, and `P ≠ N` **by construction** (19 vs 12), so the wrong
shape cannot coincide with the right one:

```
SELFTEST_PASS=31/31
SELFTEST_PASS_FORMAT numerator=31 denominator=31 = P+N = 19+12; denominator_is_len_of_controls=yes
positive=19/19
negative=12/12
SELFTEST_ROUND30_SHAPE=19/31 (the WRONG shape -- numerator = pos_pass, denominator = P+N -- printed only so a reader can see it is a DIFFERENT string from SELFTEST_PASS=31/31; P != N in this file by construction, so the two cannot be confused)
SELFTEST_DENOM_IS_P_PLUS_N=yes P=19 N=12 DENOM=31
SELFTEST_CASES=31 POSITIVE=19 NEGATIVE=12 SKIPPED=0 DISTINCT_NAMES=31 P_NE_N=yes
```

`SELFTEST_PASS=31/31` here means *31 of 31 executed controls passed*; it is a coincidence
of a clean run that numerator and denominator are equal, and it is why the `P+N` form is
printed **from expressions** on the line below rather than typed.

---

## 4. The real round-39 run — and two classification facts the Lead should see

### 4.1 `--quiet` (default manifest, round-39 archive)

```
$ python3 scripts/gate_round39.py --quiet ; echo EXIT=$?     # EXIT=1
TIER: EVIDENCE -- every line above/below measures bytes on disk (compile log, declaration record, .lean source). It is never a theorem and no measurement here upgrades evidence to a theorem.
ROUND=39 MODE=quiet ARCHIVE=research/gate-logs-2026-12-10-round39 modules=2
DEFROW_SUMMARY module=Round149RankOneCorridorTenRepair   verdict=PASS_PARTIAL           printed=158  theorem-rows=158  def-Prop-rows=0 zero-axiom-theorems=1 flags=0
DEFROW_SUMMARY module=CaseI105Family18Q8ClauseTable      verdict=PASS_PARTIAL           printed=120  theorem-rows=120  def-Prop-rows=0 zero-axiom-theorems=7 flags=0
AGGREGATE_PARTITION all_pass=0 partial=2 rejected=0 failed=0 missing=0 (modules=2 present=2)
AGGREGATE_FOUR_NAMES=ALL_PASS|PARTIAL_PRESENT|REJECTED_PRESENT|FAIL severity=FAIL>REJECTED_PRESENT>PARTIAL_PRESENT>ALL_PASS computed_from=AGGREGATE_PARTITION
AGGREGATE_REASON=Round149RankOneCorridorTenRepair=PASS_PARTIAL, CaseI105Family18Q8ClauseTable=PASS_PARTIAL
GATE_VERDICT=PARTIAL_PRESENT  (aggregate)
AGGREGATE_WART_CHECK worst_per_module_verdict_is_not_FAIL=yes (the round-29 defect: a batch whose worst module is PASS_PARTIAL must not print FAIL)
SIGMA_TOTALS printed=278 theorem-rows=278 def-rows=0 def-Prop-rows=0 zero-axiom-rows=8 AXIOM-FREE-THEOREMS=8 choice-rows=15
PREDECESSOR tool=scripts/gate_round38.py md5=faec9b9c67b4fbf1a9b5237747a5aa53 lines=2295 bytes=111919 PIN=yes (hashed, never imported and never executed)
AST_AUDIT subprocess=0 os.system=0 eval=0 exec=0 other=0
INPUT_SNAPSHOT_MD5=fa93b9b27b67ad7d30aff1a3472194b6 (names + sizes + md5 of 4 inputs; no mtime, so a second run is identical)
MOVE_ELIGIBLE=2 (nothing was moved: `--fix-move` is never implied)
ALL_EXIT_RULE=0 iff (GATE_VERDICT==ALL_PASS and AST clean and predecessor pin yes) -> 1
END_RUN round=39
```

The row counts agree with the round-39 archive README (158/158, 120/120; axiom-free
theorems 1 and 7; `Classical.choice` 15 and 0 — the tool says 15 rows across the pair,
0 on `CaseI105`). The verdict does **not** agree with it, and the next subsection says why.

### 4.2 Five `def : Prop` obligations in round 39's own modules have **no axiom row**

From `--modules … --archive /tmp/gate39` (a copy of the two logs plus the archive README):

```
  SOURCE_DEF_PROP n=1 names=['r149_unicyclic_revisit_le_one_open']
  PARTIAL UNPRINTED_DEF_PROP=['r149_unicyclic_revisit_le_one_open'] (an obligation with no axiom row: the round-29 PASS_PARTIAL case)
  MODULE_VERDICT Round149RankOneCorridorTenRepair = PASS_PARTIAL
  SOURCE_DEF_PROP n=4 names=['ci105Band0Holds', 'ci105_step_open_obligation', 'ci105_no_drift_open_obligation', 'ci105_q8_full_linear_excess_open_obligation']
  PARTIAL UNPRINTED_DEF_PROP=['ci105Band0Holds', 'ci105_step_open_obligation', 'ci105_no_drift_open_obligation', 'ci105_q8_full_linear_excess_open_obligation'] (an obligation with no axiom row: the round-29 PASS_PARTIAL case)
  MODULE_VERDICT CaseI105Family18Q8ClauseTable = PASS_PARTIAL
```

Both README rows say "zero `def : Prop` rows printed" — which is **true of printed rows**
and is exactly the direction in which a reader of that sentence can be misled: the two
sources contain **five** `def : Prop` declarations, and none of them has a `#print axioms`
row at all. Under the round-29 rule that an obligation with no axiom row is a
`PASS_PARTIAL` (round 30's own engine, `gate_round30.py:658`), both modules are partial.
The tool prints the names, so the Lead can rule on each: `r149_unicyclic_revisit_le_one_open`
is a nullary `∀ s N, …` statement; `ci105Band0Holds` and `ci105_q8_full_linear_excess_open_obligation`
are nullary too; the other three are named `*_obligation`. **A parameterised predicate
such as `a311_matchAt` (below) is a definition, not an obligation, and this tool does not
decide that call — it prints the declaration's line and leaves the judgment in the record.**

### 4.3 The same rule moves four of the round-37 acceptances to `PASS_PARTIAL`

`--modules A310, A311, BP151, CaseI103, CaseI104, Round148 --archive research/gate-logs-2026-12-10-round37`:

```
AGGREGATE_PARTITION all_pass=2 partial=4 rejected=0 failed=0 missing=0 (modules=6 present=6)
AGGREGATE_REASON=A310CutFreeEightTwelveRepair=PASS_PARTIAL, A311CutFreeEightDeficitStructure=PASS_PARTIAL, CaseI103Family19Band0PerClause=PASS_PARTIAL, CaseI104Family17AssemblyObligation=PASS_PARTIAL
GATE_VERDICT=PARTIAL_PRESENT  (aggregate)
SIGMA_TOTALS printed=283 theorem-rows=280 def-rows=3 def-Prop-rows=2 zero-axiom-rows=92 AXIOM-FREE-THEOREMS=89 choice-rows=16
SIGMA_DEFROW_RULE zero-axiom-rows 92 = 89 theorems + 3 def rows; a Σ that printed 92 axiom-free theorems would be counting definitions and unproved obligations as proofs
```

| module | printed | theorem rows | def rows | zero-axiom rows | **axiom-free theorems** | verdict | unprinted `def : Prop` |
| :--- | -: | -: | -: | -: | -: | :--- | :--- |
| `A310` | 134 | 134 | 0 | 0 | **0** | PASS_PARTIAL | `a310_honesty_boundary` |
| `A311` | 29 | 29 | 0 | 12 | **12** | PASS_PARTIAL | `a311_matchAt`, `a311_deficit_count_identity`, `a311_cutByOnly6`, `a311_deficit_mechanism_open` |
| `BP151` | 23 | 23 | 0 | 2 | **2** | **PASS** | — |
| `CaseI103` | 56 | 56 | 0 | 52 | **52** | PASS_PARTIAL | `ci103Band0Holds` |
| `CaseI104` | 15 | 15 | 0 | 8 | **8** | PASS_PARTIAL | `ci104_step_open_obligation`, `ci104_no_drift_obligation`, `ci104_excess_obligation`, `ci104_east_b1_pred` |
| `Round148` | 26 | 23 | 3 | 18 | **15** | **PASS** | — |

**This is a classification difference on unchanged bytes, not a new defect claim about a
lane.** `Round148` is `PASS` here and `PASS_PARTIAL` nowhere; the four partials are
partial only because of the round-29 rule. If the Lead's round-37/38 reading applied a
narrower rule (only *nullary* `def : Prop` count as obligations), then `A311`'s
`a311_matchAt`/`a311_cutByOnly6` and `A310`'s nullary `a310_honesty_boundary` must be
separated — the tool prints the names precisely so that call can be made from the record
instead of from memory. `BP151` has no `def : Prop` in its source at all.

---

## 5. The controls: 19 positive + 12 negative = 31, all executed, none skipped

```
SELFTEST_PASS=31/31
positive=19/19
negative=12/12
SELFTEST_CASES=31 POSITIVE=19 NEGATIVE=12 SKIPPED=0 DISTINCT_NAMES=31 P_NE_N=yes
SELFTEST_DETERMINISM same_record_audited_twice_equal=yes
SELFTEST_ENCODES_ARTIFACT=0
```

| control | kind | pins |
| :--- | :-: | :--- |
| `pos_r148_defrow_metric` | P | (a) 26/23/3/2/18/15 from real bytes |
| `pos_r148_defrow_names` | P | (a) the three def rows, split Prop / Nat |
| `neg_r148_zero_theorems_is_not_sixteen` | N | (a) the corrigendum's 16 is unreachable |
| `pos_casei103_non_row` | P | (b) 56 rows, 3 non-rows, `10\|10\|20` |
| `neg_casei103_line_count_is_not_printed` | N | (b) `wc -l` 59 ≠ printed 56 |
| `pos_a310_doc_vs_name` | P | (c) doc `L=11`, name `L12`, delta 1 |
| `neg_a310_docstring_does_not_agree` | N | (c) the pair is not silently "agree" |
| `pos_a310_defrow` | P | A310 is 134 theorem rows, 0 def rows |
| `pos_parameterised_def_prop_s102` | P | round-30 regression 1 (`s102_decides`) |
| `pos_parameterised_def_prop_botflux` | P | round-30 regression 2 (`BotFluxOccupied`) |
| `pos_naive_ruler_misses_both` | P | `^def \w+ *: *Prop` misses both |
| `pos_parameterised_ruler_rejects_non_Prop` | P | `Prop → Prop`, `List Prop`, `Nat → Prop`, `PropX` are none of them |
| `pos_def_row_is_not_axiom_free_theorem` | P | 2 zero rows, **0** zero-axiom theorems |
| `pos_def_row_split` | P | `def-Prop=1 def-other=1` on one record |
| `pos_decomment_scan` | P | comments hold 4 `sorry` + 3 `admit`, code holds 0 + 0 |
| `neg_comment_sorry_is_not_code` | N | a docstring `sorry` is not a code token |
| `pos_log_sorryax_with_clean_source` | P | `FAIL` from LOG bytes, source clean |
| `neg_clean_log_is_not_fail` | N | a clean record is not `FAIL` |
| `neg_leaky_source_is_not_pass` | N | a code `sorry` is `REJECTED_SOURCE_SORRY` |
| `neg_memcap_is_not_a_theorem_failure` | N | memcap is `REJECTED_BY_MEMORY`, not `FAIL` |
| `pos_numeral_lines_are_not_rows` | P | 2 rows in a 5-line record |
| `neg_absent_record_is_not_pass` | N | a missing log is `MISSING`, not `PASS` |
| `neg_def_prop_row_is_not_in_theorem_rows` | N | `r148_blank_dominates` ∉ theorem rows |
| `neg_sigma_does_not_count_def_rows_as_theorems` | N | Σ theorems = 0, never 2 |
| `pos_duplicate_rows_are_counted_separately` | P | 6 row lines, 3 distinct names |
| `pos_aggregate_partition` | P | four-name aggregate `1/0/1/0/1 = REJECTED_PRESENT` |
| `pos_fixmove_first_run` | P | `moved=1 eligible=1 refused=0` |
| `neg_fixmove_second_run_moves_nothing` | N | idempotence: `moved=0` |
| `pos_fixmove_bytes_preserved` | P | md5 before == after |
| `pos_fixmove_refuses_a_young_file` | P | `min_age` guard: `REFUSED/0` |
| `neg_artifact_mutation_detected` | N | the ONE non-literal expectation (§5.1) |

### 5.1 `SELFTEST_ENCODES_ARTIFACT=0` — and the one exemption, named

```
ARTIFACT_CHECK literal_expectation_cases=30/31 exempt=['neg_artifact_mutation_detected'] (every expectation is a literal written into this file from bytes read before the control was written; the mutation probe's expectation is the UNMUTATED audit of the same record and it is counted in the denominator)
ARTIFACT_FLIP case=declaration_kind_def_to_theorem  changes=source-decl-kind   before=0    after=1    flipped=yes
ARTIFACT_FLIP case=axiom_set_made_nonempty          changes=log-axiom-set      before=2    after=1    flipped=yes
ARTIFACT_FLIP_CONTROLS=2/2 (each changes the COUNTED OBJECT -- a declaration's kind, a log axiom set -- never a label)
```

30 of 31 expectations are literals typed into the file from bytes read *before* the control
was written (`26/23/3/2/18/15`, `56/3/10|10|20`, `CONFUSABLE/11/12/1`, …). The mutation
probe's expectation is the **unmutated** audit of the same record, it passes only if the
mutation **moves** the count, and it is counted in the denominator — that is the shape
that would otherwise let a suite print `SELFTEST_PASS=40/39`. The two flips change the
counted object (a declaration's kind; a log's axiom set), never a label.

---

## 6. `--fix-move` is a rename, byte-checked, age-guarded, idempotent

Run on a `/tmp` scratch tree (`/tmp/gate39demo`), never on a real archive:

```
$ md5sum /tmp/gate39demo/stray/*.log
d58fffa22519b448fb6ad84a835b1ccd  /tmp/gate39demo/stray/gate_Round149RankOneCorridorTenRepair.log
$ python3 scripts/gate_round39.py --modules Round149RankOneCorridorTenRepair --archive /tmp/gate39demo/arch --stray-dir /tmp/gate39demo/stray --fix-move --min-age 0
FIX_MOVE archive=/tmp/gate39demo/arch modules=1 dry_run=no min_age=0s (a RENAME, never a delete; a second run must move 0)
FIX_MOVE_ITEM module=Round149RankOneCorridorTenRepair from=/tmp/gate39demo/stray/gate_Round149RankOneCorridorTenRepair.log to=/tmp/gate39demo/arch/gate_Round149RankOneCorridorTenRepair.log md5_before=d58fffa22519b448fb6ad84a835b1ccd md5_after=d58fffa22519b448fb6ad84a835b1ccd BYTES_PRESERVED=yes
FIX_MOVE_SUMMARY moved=1 eligible=1 refused=0 dry_run=no
$ python3 scripts/gate_round39.py --modules Round149RankOneCorridorTenRepair --archive /tmp/gate39demo/arch --stray-dir /tmp/gate39demo/stray --fix-move --min-age 0 ; echo EXIT=$?
FIX_MOVE_NOOP module=Round149RankOneCorridorTenRepair why=DEST_PRESENT
FIX_MOVE_SUMMARY moved=0 eligible=0 refused=0 dry_run=no
EXIT=0
```

`--fix-move` is never implied (a plain batch run prints `MOVE_ELIGIBLE=2` and moves
nothing), refuses any record younger than `--min-age` so it cannot race a compile that is
still writing, and renames into the archive's *conforming* name only.

---

## 7. What this tool cannot detect — and what in the brief I found wrong

**What it cannot detect.** It cannot tell whether a *proof* is correct: it reads the row
Lean printed, so a hand-written `'X' depends on axioms: [propext]` line in a file that was
never compiled is indistinguishable from a real one. It cannot settle **provenance** —
`PROVENANCE` quotes the label word in the archive README's own row (and, separately, the
word and line of the README's heading, e.g. `readme_heading_label=LEAD@L1`) and prints
`UNDECLARED` when the row states none; round-38 D1 showed that no byte in a log can
distinguish a Lead compile from a lane compile, so it never infers one. It cannot see a
`def : Prop` in an **imported** module (the metric is a statement about the gated file,
not its dependency cone), it cannot resolve a printed name that exists only in a
namespace it does not parse (that case is `UNMATCHED` and downgrades the module to
`PASS_PARTIAL` rather than being counted as a theorem), it cannot distinguish a
parameterised predicate (`a311_matchAt`) from a nullary obligation
(`r149_unicyclic_revisit_le_one_open`) on the obligation axis, and it cannot see a
`sorry` that Lean accepted through a macro or an `#eval`-generated declaration. Finally,
the aggregate word is a reading aid: `PARTIAL_PRESENT` says "compiled and auditable, with a
named gap", and no number here may be quoted as a proof.

**What I found to be wrong in the brief.**

1. **"`Round148`'s 3 def-Prop rows"** — three def rows, **two** of them `def : Prop`.
   `r148_threshold_def` is `def (w : State) : Nat`. The brief's phrasing repeats the
   round-38 corrigendum's error in miniature, and the corrigendum's own corrected line
   ("16 zero-axiom theorems") is **still off by one**: measured, `18 − 3 = 15` zero-axiom
   theorems. My tool prints both counts on separate lines and fails if 16 reappears.
2. **"a module whose docstring says one thing while the theorem name says another
   (`A310`)"** — the bytes are `BREAKS at ``L = 11`` ` and `…_breaks_at_L12` with
   `delta = 1`, i.e. the docstring names the last `L` that *holds* and the theorem names
   the first `L` that *breaks*; the docstring itself says "the step `11 → 12`". They are
   reconcilable, so the tool classifies the pair `CONFUSABLE` (a quoting hazard) and
   reserves `CONTRADICTION` for `delta ≠ 1`. Calling it a contradiction would itself be a
   misquote of the module.
3. **The brief's premise that round-30's format defect survived into round 38 is
   false for `gate_round38.py`** — its source (`gate_round38.py:2066-2078`) already
   printed `SELFTEST_PASS=%d/%d` with `denom = n_pos + n_neg`, plus a `SELFTEST_FORMAT`
   line asserting `DENOM_IS_P_PLUS_N` and a `SELFTEST_ROUND30_SHAPE` line printing the
   wrong shape on purpose. What round 38 did **not** print is the two per-kind ratios on
   their own lines (`positive=`, `negative=`), which round 39 adds under exactly the
   names the brief asked for. So the round-30 fix was already in; the round-39 addition
   is the pair of per-kind lines and `P != N` by construction.
4. **The round-39 README claims "zero `def : Prop` rows printed, in both"** — true, and
   incomplete in the direction that matters: the two sources hold **five** `def : Prop`
   declarations with no axiom row at all (§4.2). Nothing in the README is false; a reader
   of that sentence alone would still not know the obligations exist.

**Still open for the Lead.** Whether an unprinted *parameterised* `def : Prop`
(`a311_matchAt`, `a311_cutByOnly6`, `ci104_east_b1_pred`) is a `PASS_PARTIAL` or a
definition that needs no row. Round 30's engine treated it as an unprinted obligation, so
this tool does too, and §4.3 names every affected module so the call can be made
explicitly rather than by whichever tool is run.

---

## 8. Reproduction — the exact commands and their real output

The full `--selftest` transcript (**56 lines**, 31 case lines + the derived lines) was
captured at `/tmp/final_selftest.txt` on the machine this ran on; every load-bearing line
is quoted verbatim in §3 and §5, and `--quiet`/`--modules` were captured at
`/tmp/final_quiet.txt` and `/tmp/final_modules.txt` (16 and 44 lines). Everything above
was produced by these commands, in this order, and the tool's own `INPUT_SNAPSHOT_MD5`
lines are what a second run must reproduce:

```
$ python3 scripts/gate_round39.py --selftest            # SELFTEST=OK, exit 0
$ python3 scripts/gate_round39.py --quiet               # GATE_VERDICT=PARTIAL_PRESENT, exit 1
$ mkdir -p /tmp/gate39 && cp research/gate-logs-2026-12-10-round39/gate_Round149.log \
      research/gate-logs-2026-12-10-round39/gate_CaseI105.log \
      research/gate-logs-2026-12-10-round39/README.md /tmp/gate39/
$ python3 scripts/gate_round39.py --modules \
      Round149RankOneCorridorTenRepair,CaseI105Family18Q8ClauseTable --archive /tmp/gate39
$ python3 scripts/gate_round39.py --modules \
      A310CutFreeEightTwelveRepair,A311CutFreeEightDeficitStructure,BP151VoltageSignCountExact,\
CaseI103Family19Band0PerClause,CaseI104Family17AssemblyObligation,Round148RankUsedCrossWordThresholds \
      --archive research/gate-logs-2026-12-10-round37
```

`--selftest` prints `SELFTEST=OK` and exits 0; the two batch runs exit 1 because the
aggregate is `PARTIAL_PRESENT` and the exit rule is
`GATE_VERDICT==ALL_PASS and AST clean and predecessor pin yes`. A wrong measurement never
exits 0 — and a partial batch never prints `FAIL` either (`AGGREGATE_WART_CHECK`).
