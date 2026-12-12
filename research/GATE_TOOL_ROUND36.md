# GATE_TOOL_ROUND36 — `scripts/gate_round36.py` (lane F8)

**TIER: TOOLING — 审计工具，不产生数学定理。**

This lane produced exactly one Python file and this note:

| file | `wc -l` | bytes | md5 |
| :--- | -: | -: | :--- |
| `scripts/gate_round36.py` | **4,197** | **194,408** | **`75ab4f9ceb379071d770eeee5c6360a3`** |
| `research/gate-logs-2026-12-10-round36/gate_round36.selftest.log` | 160 | 20,182 | `794c04207495fe26c7911b82a845005a` |
| `.../gate_round36.all-round35.log` | 703 | 73,039 | `a314c32dee6cfd399f007d14e1b07b67` |
| `.../gate_round36.all-round34.log` | 508 | 49,457 | `fd4892d44e4bd66afff0717cc27a3842` |
| `.../gate_round36.archive-check-round35.log` | 16 | 1,420 | `17ebd78039401e16d95cc4f6dc3b5f2d` |
| `.../gate_round36.ledger-sigma-round35.log` | 15 | 1,227 | `cb0440ab742fe5b3364116124db45546` |
| `.../gate_round36.module-S113-round35.log` | 27 | 2,478 | `8473585e8b5f5235f822fc4df26cf8d4` |
| `.../gate_round36.predecessor-gate35-S113.log` | 19 | 1,411 | `299325a19ae1e1b8d2e9d4415e1f6687` |
| `.../gate_round36.predecessor-gate35-BP149.log` | 19 | 1,451 | `4f48fef0df5b2b79df7bdee70f5ba34d` |

`scripts/gate_round35.py` was **not modified** (md5 `4a5348a662455fe9972ee3b43baa1a8d`,
3,261 lines). `scripts/gate_round3{0,1,2,3,4,5}.py` were opened read-only for
regression comparison. No Lean file was written, compiled, imported or invoked;
no `lake build`; no `.olean` was read; no network I/O. A self-audit of the tool's
own AST prints `SUBPROCESS_IMPORTED=False`, `SUBPROCESS_CALLS=0`,
`NETWORK_IMPORTS=none`.

---

## 1. The one defect this round exists for: the witness axis graded names

Round 35 decided non-vacuity at `scripts/gate_round35.py:1540–1545` with a regex
over the **row name**:

```python
witnesses = sorted(
    (nm, ax) for nm, ax in log["rows"].items()
    if re.search(r"(?:^|[._])(witness|inhabited|nonvacuous)", nm))
wit_free = sum(1 for (_n, ax) in witnesses if not ax)
if log["exists"] and log["printed"] and not witnesses:
    bump("PASS_PARTIAL", "WITNESS_ABSENT ...")
```

That is the very `SELFTEST_ENCODES_ARTIFACT` disease the tool tests for
everywhere else. It failed in **both** directions on the round-35 archive:

* **Positive miss.** `S113.s113_period_one_impossible :
  ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N` is a 0-axiom theorem whose type *is* an
  existential, with the explicit witness `N = 0`. Its name contains no
  `witness`/`inhabited`/`nonvacuous`, so round 35 printed `WITNESS_ABSENT` and
  downgraded the module to `PASS_PARTIAL`.
* **Negative pass.** A vacuous `theorem foo_witness : ∀ t, t = t` satisfies the
  regex and states no inhabitant at all; round 35 would have counted it.

A **second, hidden cause on the same code path** was found by implementing the
fix: round 35 took the **last** depth-0 `:` of a declaration head as the
type separator. For `theorem foo : ∃ N : Nat, …` the existential's binder colon
is also at depth 0 and comes *later*, so round 35's `type_text` was
`Nat, N + 1 ≠ N` — the quantifier and the binder were cut off. Round 36 uses the
**first** depth-0 colon (`first_depth0_colon`) for the statement and keeps the
old last-colon reading only for the `def … : Prop` axis, so no inherited
behaviour was renamed.

### 1.1 The round-36 detector (structural, then 0-axiom)

`gate_round36.py` parses proposition blocks out of the **de-commented source**:
`theorem`/`lemma` name plus its complete type text, across lines, truncated
before `:=` / `where`. A declaration is a **witness candidate** when its TYPE
satisfies any one of the three criteria in the brief:

| criterion | implementation | example that fires |
| :--- | :--- | :--- |
| (a) `∃`-headed | `EXISTS_HEAD_RX` on `type_exact` (`∃`, `∃ᶠ`, `Exists`, optional outer parens) | `s113_period_one_impossible : ∃ N, s100_dirOf (N + 1) ≠ s100_dirOf N` |
| (b) explicit constructor | `⟨…⟩` present in the type | `probe_ctor : (⟨1, 2⟩ : Nat × Nat) = (1, 2)` |
| (c) closed numeric relation | `closed_numeric_type`: a depth-0 `=`/`≠`/`<`/`≤`/`>`/`≥` whose two sides use only decimal literals, `+ - * / % ^`, `.length`, and names, with no binder free in them | `probe_closed : pf 0 = 1`, `r145_blank_strict_28 : rUsedUpTo blank 27 < rUsedUpTo blank 28` |

Criterion (c) is additionally extended to **depth-0 conjunctions of closed
relations** (`closed_eval`), still rejecting any type containing `∀`/`∃`/`→`/`↔`.
This is not a loosening invented for convenience: BP149's four `decide`-checked
closed-numeral witnesses are written with `fun` / `List.range` / list literals
(`bp149_witness_fiber_total_4 : ((List.range 5).map (fun p => bp148_fiberCount 4 p)).sum = 2 ^ 4`).
Refusing them would re-grade a module the round-35 ledger records as PASS, i.e.
it would manufacture a regression with the audit tool rather than measure one.
A universal tautology is still disqualified: `∀ t, t = t` fails on the `∀`.

The **second half** of the rule is read from the LOG, never the source: the row
for that declaration must be **0-axiom**, in either emitted shape:

```
'M.thm' does not depend on any axioms
'M.thm' depends on axioms: []
```

A name match is still computed and printed, but it is **not a verdict input**.
The per-module block prints three separate lines so the two readings can never
be conflated again:

```
WITNESS_NAME_ONLY_RECLASSIFIED     n=... names=[...]   (legacy regex matched; NOT counted)
WITNESS_STRUCT_ONLY_RECLASSIFIED   n=... names=[...]   (type-read, 0-axiom; NOW counted)
WITNESS_CAND line=... axiom_free=... kinds=... name=... type=...
```

### 1.2 The two required regressions, both real, both run

From `gate_round36.selftest.log` (raw):

```
case=pos_witness_detected_structurally_even_if_name_lacks_witness kind=PASS expected=contains_s113_exists_head=True total=3 got=contains_s113_exists_head=True total=3
case=pos_s113_regraded_to_PASS_by_structural_witness kind=PASS expected=verdict=PASS witness_absent=False struct_only_has_s113=True got=verdict=PASS witness_absent=False struct_only_has_s113=True
case=neg_vacuous_named_witness_not_counted kind=PASS expected=witnesses=0 verdict=PASS_PARTIAL name_only=1 got=witnesses=0 verdict=PASS_PARTIAL name_only=1
case=neg_name_regex_alone_is_not_a_verdict_input kind=PASS expected=legacy_named=1 structurally_counted=0 got=legacy_named=1 structurally_counted=0
```

The negative fixture is built **inside** `--selftest` in a `tempfile.mkdtemp`
(`synt_wit_vacuous/`), not written into the repository:

```lean
theorem vacuous_witness : ∀ t : Nat, t = t := by intro t; rfl
#print axioms vacuous_witness
```

with the log row `'M.vacuous_witness' does not depend on any axioms`. It is
0-axiom, it is named `_witness`, and it is **not** counted.

---

## 2. `SELFTEST_ENCODES_ARTIFACT=0`, and what backs it

Raw tail of `gate_round36.selftest.log`:

```
SELFTEST_POS=72/72
SELFTEST_NEG=58/58
SELFTEST_PASS=130/130
SELFTEST_FORMAT=PASS=130/DENOM=130 (denominator is P+N=72+58=130, not the numerator)
SELFTEST_CASES=130 POSITIVE=72 NEGATIVE=58 DISTINCT_NAMES=130
SELFTEST_RECORDS_PER_CASE=1 (records=130 cases=130 distinct=130)
ARTIFACT_CHECK literal_expectation_cases_all_pass=True (129/130 expectations written as literals; exempt=['pos_artifact_mutation_detected'])
ARTIFACT_CHECK two_independent_counters_agree_on_archive=yes (18 files)
ARTIFACT_CHECK real_file_controls_use_declared_targets=10/10
ARTIFACT_FLIP case=exists_type_vs_forall_type             changes=type             before=1 after=0 flipped=yes
ARTIFACT_FLIP case=zero_axiom_vs_propext_axiom            changes=log-axiom-set    before=1 after=0 flipped=yes
ARTIFACT_FLIP case=vacuous_named_witness_vs_real_exists   changes=statement        before=0 after=1 flipped=yes
ARTIFACT_FLIP case=closed_numeric_vs_vacuous_forall       changes=statement        before=0 after=1 flipped=yes
ARTIFACT_FLIP_CONTROLS=4/4 (>=3 required; each control changes the COUNTED OBJECT -- type, log axiom set, or stated proposition -- not a label)
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST=OK
```

The four `ARTIFACT_FLIP` controls each mutate the **counted object**, never a
label, and each flips the count:

1. **type** — `∃ N : Nat, N + 1 ≠ N` → `∀ N : Nat, N + 1 ≠ N` (same name,
   same log row): witness count `1 → 0`.
2. **log axiom set** — same theorem and type, row changed from
   `does not depend on any axioms` to `depends on axioms: [propext]`: `1 → 0`.
3. **statement** — vacuous `probe_witness : ∀ t, t = t` → real
   `probe : ∃ N, N + 1 ≠ N` (the name *gains* `_witness` on the vacuous side):
   `0 → 1`.
4. **statement** — vacuous `∀ t, t = t` → closed numeric `pf 0 = 1`, same
   `probe_witness` name: `0 → 1`.

A tool fitted to "S113 is a witness" or to "the word witness is a witness"
cannot satisfy 1+3+4 simultaneously. `SELFTEST_ENCODES_ARTIFACT` is computed
from `flip_ok = len(flips) >= 3 and all(flipped)`, not asserted.

The retained `artifact_probe` mutation set (dropped zero-axiom row, planted
`sorry` in code, declared `EXIT=1`, unshaped row, planted fake obligation,
planted real obligation) still passes; only its fixture's "witness" theorem was
upgraded from `True` to a real `∃`, because a name-only `True` theorem is no
longer credited by the new axis.

---

## 3. Round-35 acceptance: before → after

### 3.1 `S113` re-graded `PASS_PARTIAL` → `PASS`

Predecessor, run read-only against the same archive
(`gate_round36.predecessor-gate35-S113.log`):

```
  witnesses   none
  BASIS (EXIT=0(declared), printed=7/7, inhabited_witness=0(axiom_free=0))
  ! WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)
  MODULE_VERDICT S113LayerTableMinimalPeriodSelfContained = PASS_PARTIAL
```

Round 36 (`gate_round36.module-S113-round35.log`):

```
  witnesses   s113_dirOf_evals=[], s113_layerTable_matrix=[], s113_period_one_impossible=[]  [0-axiom AND structurally inhabited]
  WITNESS_STRUCT candidates=3 zero_axiom=3 (TYPE-read, not name-read)
  WITNESS_CAND line=93    axiom_free=True  kinds=closed_eval                  name=s113_dirOf_evals
  WITNESS_CAND line=104   axiom_free=True  kinds=exists_head                  name=s113_period_one_impossible
  WITNESS_CAND line=166   axiom_free=True  kinds=closed_eval                  name=s113_layerTable_matrix
  WITNESS_STRUCT_ONLY_RECLASSIFIED n=3 names=['s113_dirOf_evals', 's113_layerTable_matrix', 's113_period_one_impossible'] (structurally inhabited at 0 axioms, no witness word in the name: NOW counted)
  BASIS (EXIT=0(declared), printed=7/7, inhabited_witness=3(axiom_free=3))
  MODULE_VERDICT S113LayerTableMinimalPeriodSelfContained = PASS
```

The count changed because the **type** is now read. The record bytes did not
change: source md5 `25adef0a1839b1ddda944f88861c56f9`, log md5
`228423dac51cb5b24c947feebdb99268`, exactly the round-35 values.

### 3.2 `--all --round 35` = 7/7 PASS

```
MODULE_VERDICT A306RefuteCutFreeCountingObligation = PASS
MODULE_VERDICT A307CutFreeWindowWidthSharp = PASS
MODULE_VERDICT S113LayerTableMinimalPeriodSelfContained = PASS
MODULE_VERDICT Round145RankUsedStrictIncrease = PASS
MODULE_VERDICT CaseI99Family19Q9ClauseTable = PASS
MODULE_VERDICT BP149VoltageBinomialTotal = PASS
MODULE_VERDICT CaseI100Family20Prefix = PASS
MISSING_LOG=0
AGGREGATE_7: all_pass=7 partial=0 rejected=0 failed=0
GATE_VERDICT=ALL_PASS
```

Exit code **0**. This is the module half of round 35's ledger. Round 35's
`10/10 PASS` also counts lanes F8, F9 and F10, which are tools/prose and are
not module records in this archive; the measurement here is the **7 Lean
modules = 7 PASS**, and `S113` is one of the two corrections (the other is
`BP149`, §4). The brief's `9 PASS + 1 …` phrasing does not match the round-35
archive's seven module records; the measured value is printed instead of being
fitted to the phrase.

### 3.3 New witness counts, per round-35 module (raw `WITNESS_ITEM`)

| module | structural candidates | **0-axiom witnesses (counted)** | legacy name matches |
| :--- | -: | -: | -: |
| `A306RefuteCutFreeCountingObligation` | 3 | **1** | 1 |
| `A307CutFreeWindowWidthSharp` | 14 | **11** | 1 |
| `S113LayerTableMinimalPeriodSelfContained` | 3 | **3** | 0 |
| `Round145RankUsedStrictIncrease` | 11 | **10** | 2 |
| `CaseI99Family19Q9ClauseTable` | 92 | **92** | 89 |
| `BP149VoltageBinomialTotal` | 4 | **3** | 4 |
| `CaseI100Family20Prefix` | 9 | **8** | 5 |
| **Σ** | **136** | **128** | **102** |

```
WITNESS_TOTAL struct_candidates=136 struct_zero_axiom=128 legacy_named=102 name_only_reclassified=2 struct_only_reclassified=28
```

Each counted witness is one declaration (its source line is the declaration
head line; multi-line types are parsed, not truncated at the newline). The
28 `struct_only` reclassifications are the ones the old name rule could never
see; the 2 `name_only` rows are the ones it over-credited
(`a306_refutation_inhabited`, `bp149_witness_voltage_total_4` — both are
structural candidates whose log row carries `propext`, so the 0-axiom half
fails and the legacy name rule counted them anyway).

---

## 4. A second real defect, found by running the tool: `sorryAx: 0` counted as 1

Round 35's log reader used

```python
len(re.findall(r"sorryAx", text)) + len(re.findall(r"\bsorry\b", text))
```

BP149's own log contains the line `  sorryAx: 0`. Round 35 therefore printed
`SORRYAX_IN_LOG=1` and `MODULE_VERDICT BP149VoltageBinomialTotal = FAIL`, even
though the log states zero. Round 36 reads a `sorryAx: N` / `sorryAx = N` line
as a **declaration of a count** and counts occurrences otherwise (a real
`depends on axioms: [sorryAx]` row still counts). Raw before/after:

```
--- gate_round35 --module BP149 (predecessor, unmodified; gate_round36.predecessor-gate35-BP149.log) ---
  sorryAx     1  (log bytes only)
  ! SORRYAX_IN_LOG=1 (log only; a `sorry` in the source is a separate axis)
  MODULE_VERDICT BP149VoltageBinomialTotal = FAIL

--- gate_round36 --module BP149 ---
  sorryAx     0  (log bytes only)
  MODULE_VERDICT BP149VoltageBinomialTotal = PASS
```

Pinned by `pos_sorryAx_declaration_zero_is_not_an_occurrence`,
`pos_bp149_no_longer_FAILs_on_its_own_header_line`,
`neg_declared_sorryAx_zero_is_zero` and `neg_real_sorryAx_row_still_counts`
(raw case lines in §2 and the self-test log).

---

## 5. `--ledger-remeasure` SIGMA mode (the `Σ 2,807+` machine guard)

`python3 scripts/gate_round36.py --ledger-remeasure --round 35` with **no FILE
and no manifest** recomputes the whole round from the archive:

* `Σ printed` and `Σ zero-axiom` from the seven archived **logs**;
* `Σ lines` from the seven **sources**, measured as `blob.count(b"\n")`
  (`wc -l`, newline bytes).

Raw (`gate_round36.ledger-sigma-round35.log`):

```
SIGMA_ITEM module=A306RefuteCutFreeCountingObligation    printed=8      zero_axiom=1      lines=269    [MEASURED]
SIGMA_ITEM module=A307CutFreeWindowWidthSharp            printed=43     zero_axiom=14     lines=753    [MEASURED]
SIGMA_ITEM module=S113LayerTableMinimalPeriodSelfContained printed=7      zero_axiom=3      lines=195    [MEASURED]
SIGMA_ITEM module=Round145RankUsedStrictIncrease         printed=19     zero_axiom=12     lines=395    [MEASURED]
SIGMA_ITEM module=CaseI99Family19Q9ClauseTable           printed=99     zero_axiom=95     lines=911    [MEASURED]
SIGMA_ITEM module=BP149VoltageBinomialTotal              printed=19     zero_axiom=5      lines=351    [MEASURED]
SIGMA_ITEM module=CaseI100Family20Prefix                 printed=42     zero_axiom=10     lines=976    [MEASURED]
SIGMA_PRINTED=237
SIGMA_ZERO_AXIOM=140
SIGMA_LINES=3850
SIGMA_REFUSED=0
SIGMA_VERDICT=MEASURED
```

These three numbers agree with the Lead's independent Σ in the round-36 archive
README (`lines 269+753+195+395+911+351+976 = 3850`, `theorems … = 237`,
`zero-axiom … = 140`), which is corroboration between two readings, not a
substitution.

If **any** cell is unmeasured (missing log, missing source, no `wc -l`), the
mode prints the per-module `—` cell, a
`SIGMA_INPUT_UNMEASURED module=… field=… why=…` line, `SIGMA_REFUSED=1`, and
**no `SIGMA_*=` sum at all**, exit 1. Raw self-test case:

```
case=neg_sigma_refuses_to_sum_an_unmeasured_cell kind=PASS expected=sums=None rc=1 unmeasured=2 refused=True no_sigma=True got=sums=None rc=1 unmeasured=2 refused=True no_sigma=True
case=neg_sigma_names_the_unmeasured_input kind=PASS expected=has=True field=printed,zero_axiom got=has=True field=printed,zero_axiom
```

The old file/manifest mode of `--ledger-remeasure` is unchanged (still pins the
round-33 BP146 `287 vs 248` transcription error in the self-test).

---

## 6. Everything else retained, and how it is pinned

| item | state in round 36 | pin |
| :--- | :--- | :--- |
| `AST_AUDIT lines == wc -l` | kept (`blob.count(b"\n")`) | `pos_ast_lines_is_wc_l`, `pos_round36_ast_lines_equals_newline_byte_count`, `pos_round36_wc_l_equals_split_pieces_minus_one`, `neg_round34_lines_was_one_too_many` (`delta=1`) |
| `SELFTEST_PASS=<P>/<P+N>` | kept | `SELFTEST_PASS=130/130`, `SELFTEST_FORMAT=…DENOM=130 (72+58)` |
| `FAKE_OBLIGATION` vs real `def … : Prop` | kept split: fake is a verdict input (`PASS_PARTIAL`), stated is `FLAG DEF_PROP_STATED` only | `pos_fake_obligation_is_its_own_reason`, `pos_parameterised_obligation_is_FLAG_ONLY`, `neg_real_obligation_never_downgrades_the_verdict`, `neg_real_bare_obligation_is_flag_not_partial` |
| `sorryAx` only from the log | kept (source never scanned for it), with the §4 value fix | `pos_sorryAx_from_log_only`, §4 cases |
| `--archive-check` | kept; a missing log is `MISSING_LOG`, never back-filled | §7 raw; `pos_a_archive_check_counts_missing_and_empty`, `neg_missing_log_is_never_borrowed_from_a_sibling_round` |
| `--fix-move` idempotence, dry by default | kept | `pos_d_fixmove_moves_once_then_zero`, `neg_d_fixmove_second_run_leaves_digest_identical`, `neg_fixmove_dry_run_is_the_default_in_main`; real archive dry run below |
| `--all --json` | kept, extended with `witness_candidates`, `witness_name_only`, `witness_struct_only` | `--all --round 35 --json` parsed, aggregate `ALL_PASS`, 7 modules |
| ≥12 positive / ≥12 negative controls | **72 positive / 58 negative** (130 total) | `SELFTEST_CASES=130` |

Real-archive `--fix-move` dry run (no `--apply`):

```
FIX_MOVE_MODE=DRY_RUN (default; pass --apply to move)
MOVE_ELIGIBLE=0
DIR_DIGEST_BEFORE=f0fe250c58ea22b24e2218e1536b1e55
DIR_DIGEST_AFTER =f0fe250c58ea22b24e2218e1536b1e55
DIR_UNCHANGED=yes
```

---

## 7. `--archive-check --round 35` and `--all --round 34` (measured, both archived)

`--archive-check --round 35` — exit **0**:

```
LOG_PRESENT=7
LOG_EMPTY=0
MISSING_LOG=0
MISSING_DECL=0 (informational; a missing `<M>.summary` or `<M>.lean.summary` is NOT a missing log)
ARCHIVE_CHECK_VERDICT=COMPLETE
```

`--all --round 34` — exit **1**, and this is a **forward-rule consequence, not a
tool error**:

```
MODULE_VERDICT A304CutFreeClosedFormEight = PASS_PARTIAL
MODULE_VERDICT A304bCutFreeTransferMatrix = PASS
MODULE_VERDICT A305CutFreeEqualityRegion = PASS_PARTIAL
MODULE_VERDICT S112CandidateGeomResidueZeroCriterion = PASS
MODULE_VERDICT BP148PortVoltageFiberCardinality = PASS
MODULE_VERDICT Round144RankUsedLadderSixSevenEight = PASS
MODULE_VERDICT CaseI98Family19ClauseTable = PASS
AGGREGATE_7: all_pass=5 partial=2 rejected=0 failed=0
GATE_VERDICT=PARTIAL_PRESENT
```

Why the two partials:

| module | structural witness rows | of which 0-axiom |
| :--- | :--- | -: |
| `A304CutFreeClosedFormEight` | 8 (`a304_cutFree_witness_L8` etc.) | **0** — these rows carry `propext` / `Quot.sound` |
| `A305CutFreeEqualityRegion` | 4 | **0** — same |

The round-36 brief requires the witness row itself to be 0-axiom, in either
emitted form. A304/A305's inhabited `∃` theorems use only standard kernel
axioms, but they are **not** 0-axiom, so under this rule they are candidates,
not witnesses. Round 35 credited them by name and printed `ALL_PASS` for round
34. Round 36 therefore reports round 34 as **5 PASS + 2 PASS_PARTIAL**. This is
not a claim that A304/A305 are wrong: their `printed/targets/md5/zero-axiom`
cells still reproduce, and no module is `FAIL`/`REJECTED`. It is the new axis
being stricter than the old one; the raw per-module `WITNESS_ITEM` lines are in
`gate_round36.all-round34.log`, so a later round can decide whether the 0-axiom
requirement should be relaxed only for `∃`-shaped statements (which would need
its own before/after evidence, not a silent edit).

---

## 8. Commands actually run (exit codes taken with `cmd; echo $?`, never through a pipe)

| # | command | exit | headline |
| :-: | :--- | :-: | :--- |
| 1 | `python3 scripts/gate_round36.py --selftest` | **0** | `SELFTEST_PASS=130/130`, `SELFTEST_ENCODES_ARTIFACT=0`, 130 case records |
| 2 | `... --all --round 35` | **0** | `GATE_VERDICT=ALL_PASS`, 7/7 PASS, `WITNESS_TOTAL … struct_zero_axiom=128` |
| 3 | `... --all --round 34` | **1** | `GATE_VERDICT=PARTIAL_PRESENT`, 5 PASS + 2 PASS_PARTIAL (0-axiom witness rule; §7) |
| 4 | `... --archive-check --round 35` | **0** | `MISSING_LOG=0`, `ARCHIVE_CHECK_VERDICT=COMPLETE` |
| 5 | `... --ledger-remeasure --round 35` | **0** | `SIGMA_PRINTED=237`, `SIGMA_ZERO_AXIOM=140`, `SIGMA_LINES=3850` |
| 6 | `... --module S113LayerTableMinimalPeriodSelfContained --round 35` | **0** | `MODULE_VERDICT … = PASS` |
| 7 | `python3 scripts/gate_round35.py --module S113… --round 35` | **0** | predecessor: `PASS_PARTIAL` / `WITNESS_ABSENT` (read-only comparison) |
| 8 | `python3 scripts/gate_round35.py --module BP149… --round 35` | **1** | predecessor: `SORRYAX_IN_LOG=1` → `FAIL` (read-only comparison) |

Full stdout for 1–7 is in `research/gate-logs-2026-12-10-round36/`
(`gate_round36.selftest.log`, `.all-round35.log`, `.all-round34.log`,
`.archive-check-round35.log`, `.ledger-sigma-round35.log`,
`.module-S113-round35.log`, `.predecessor-gate35-S113.log`,
`.predecessor-gate35-BP149.log`).

---

## 9. Scope and limits

* **No mathematics.** `PASS` is a statement about the consistency of a gate
  *record* (source bytes, log bytes, declared counts). It never asserts that a
  Lean theorem is true, and the tool does not compile, does not read `.olean`,
  and does not start a process.
* **Deterministic, additive.** `SELFTEST_PASS` is `passed/(P+N)`; every
  expectation in a literal case is written into the source and compared as a
  string; the only non-literal case is the mutation probe, whose expectation is
  derived from the unmutated audit of the same record.
* **No back-fill.** A missing log is `MISSING_LOG`, never borrowed from a
  sibling round; `--archive-check` exits 1 exactly on a missing/empty log.
* **No unmeasured sum.** A `Σ` is printed only when every cell was measured;
  otherwise `SIGMA_INPUT_UNMEASURED` and no sum.
* **Round-36 Lean modules** (the seven `*.lean.log` names in the round-36
  archive README) are **not** in this tool's manifest; this lane's acceptance
  evidence is the round-35 archive, as the brief specified. The round-36 archive
  already contained another lane's `A308…lean.log` compile error when these
  logs were captured; it is unrelated to this tool and was not read as evidence.
