# GATE_TOOL_ROUND37 — `scripts/gate_round37.py` (lane F8, round 37)

**TIER: EVIDENCE — a tool that measures bytes.** Every number this tool prints is
re-derived, in the same run, from a source file, a compile log or a declaration
record on disk. `PASS` is a statement about the consistency of a gate *record*.
It never asserts that a Lean theorem is true; nothing here upgrades evidence to a
theorem. No `.lean` file was compiled, imported, invoked or read as an `.olean`;
no `lake build`; no network I/O.

| file | `wc -l` | bytes | md5 |
| :--- | -: | -: | :--- |
| `scripts/gate_round37.py` | **5,102** | **242,663** | **`9efeb330701d5738e86cecbfb59ec52e`** |
| `research/GATE_TOOL_ROUND37.md` (this note) | — | — | md5 in the chat hand-back (a file cannot contain its own hash) |

`scripts/gate_round36.py` was **not modified** — still 4,197 lines, md5
`75ab4f9ceb379071d770eeee5c6360a3`, i.e. the md5 round 36's own note recorded.
`scripts/gate_round3{0..5}.py` were only *executed* (read-only comparison); no
Lean file was written or touched.

Self-audit of the tool's own source, printed by `--selftest`:

```
AST_AUDIT tool=scripts/gate_round37.py md5=9efeb330701d5738e86cecbfb59ec52e lines=5102 bytes=242663
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
```

`wc -l scripts/gate_round37.py` = **5102**, the same number the tool prints, because
the ruler is `blob.count(b"\n")`.

---

## 1. The defect this round exists for: the witness axis still graded the wrong object

Round 36 replaced round 35's name regex with a **type** read — and then kept a
second artefact on the same axis: it required the witness's `#print axioms` row to
be **0-axiom**. A genuine inhabited `∃` closed with `propext` / `Quot.sound` (a real
`rw`, a real `mem` rewrite, a real `decide` leaf) was therefore reported
`WITNESS_ABSENT`. Measured on the archived round-34 record with the
**unmodified** round-36 tool:

```
$ python3 scripts/gate_round36.py --all --round 34
  MODULE_VERDICT A304CutFreeClosedFormEight = PASS_PARTIAL
  MODULE_VERDICT A305CutFreeEqualityRegion   = PASS_PARTIAL
AGGREGATE_7: all_pass=5 partial=2 rejected=0 failed=0
GATE_VERDICT=PARTIAL_PRESENT
```

with, per module:

```
WITNESS_ITEM module=A304CutFreeClosedFormEight   struct_candidates=8  struct_zero_axiom=0
WITNESS_ITEM module=A305CutFreeEqualityRegion    struct_candidates=4  struct_zero_axiom=0
```

Both modules state real inhabitants (`∃ w, w ∈ a296_cutFreeList 5 8`, discharged by
`refine ⟨#v[false, …], ?_⟩`) whose rows are `[propext]` / `[propext, Quot.sound]` /
`[propext, Classical.choice, Quot.sound]`. Round 36 could not see them.

Round 37 splits the axis. Only one half is a verdict input:

| axis | definition | role |
| :--- | :--- | :--- |
| `WITNESS_PRESENT` | the module has an `∃`-headed theorem whose **proof** uses `⟨…⟩`, or a **closed** numeric equality/inequality about a concrete object, and that declaration's `#print axioms` row carries **neither `sorryAx` nor a custom axiom** | **VERDICT INPUT** (`propext`, `Quot.sound`, `Classical.choice` ALLOWED) |
| `WITNESS_ZERO_AXIOM` | candidates whose row is `[]` | **INFORMATIONAL ONLY** — printed, totalled, and read by no `bump()` |

Two things round 36 conflated are now separate in the code, in the counters, and in
the output lines (never merged into one reason string):

```
  WITNESS_PRESENT   n=57  state=PRESENT  (VERDICT INPUT; propext / Quot.sound / Classical.choice ALLOWED, sorryAx+custom axiom rejected)
  WITNESS_ZERO_AXIOM n=57 of 57 candidates  (INFORMATIONAL ONLY; printed, never a verdict input)
  WITNESS_STRUCT candidates=57 eligible=57 (TYPE+PROOF read, not name-read)
  BASIS (EXIT=0(declared), printed=68/68, witness_present=57, witness_zero_axiom=57(informational))
```

The axiom classifier is a whitelist read off the archives, not chosen to make a
module pass: across `research/gate-logs-2026-12-10-round3{1..6}/*.log` every row is
`[]`, or one of `[propext]` (276×), `[propext, Quot.sound]` (560×),
`[propext, Classical.choice, Quot.sound]` (103×), and the only other names that ever
appear are `sorryAx` and module-local `a309_*` axioms — i.e. exactly the two
disqualifiers in the brief:

```
$ grep -ho "depends on axioms: \[.*\]$" research/gate-logs-2026-12-10-round3*/*.log | sort | uniq -c | sort -rn | head -4
    560 depends on axioms: [propext, Quot.sound]
    276 depends on axioms: [propext]
    103 depends on axioms: [propext, Classical.choice, Quot.sound]
      2 depends on axioms: [propext, a309_cutFree8_L6]
```

### 1.1 The `∃` criterion is now a fact about the PROOF

`theorem foo : ∃ N, … := h` forwards somebody else's existential and exhibits no
term; `theorem foo (h : 8 ≤ l.length) : ∃ a b, l = a :: b :: …` is a *conditional*
statement proved by induction. Neither is an inhabitant, and round 36 counted both
(a missing `∀`-guard also let `∀ t, f t = ⟨1,2⟩` in). Round 37 requires `⟨…⟩` in the
declaration's **body** for the `∃` branch, and requires the `⟨…⟩`-in-type branch to
be a **closed** statement:

Real output for A304 (`--module A304CutFreeClosedFormEight --round 34`), all eight
candidates, nothing filtered:

```
  WITNESS_PRESENT    n=7  state=PRESENT
  WITNESS_ZERO_AXIOM n=0 of 8 candidates  (INFORMATIONAL ONLY)
  WITNESS_CAND line=76    present=False axiom_class=ALLOWED kind=exists_without_ctor zero_axiom=False hyps=True  name=a304_exists_cons_eight
  WITNESS_CAND line=139   present=True  axiom_class=ALLOWED kind=closed_eval         zero_axiom=False hyps=True  name=a304_extend_pop
  WITNESS_CAND line=156   present=True  axiom_class=ALLOWED kind=exists_head         zero_axiom=False hyps=True  name=a304_extend_surjective
  WITNESS_CAND line=367   present=True  axiom_class=ALLOWED kind=closed_numeric      zero_axiom=False hyps=False name=a304_sanity_L8_decide
  WITNESS_CAND line=374   present=True  axiom_class=ALLOWED kind=closed_eval         zero_axiom=False hyps=False name=a304_consistency_table
  WITNESS_CAND line=389   present=True  axiom_class=ALLOWED kind=exists_head         zero_axiom=False hyps=False name=a304_cutFree_witness_L8
  WITNESS_CAND line=398   present=True  axiom_class=ALLOWED kind=exists_head         zero_axiom=False hyps=False name=a304_nonCutFree_witness_L8
  WITNESS_CAND line=412   present=True  axiom_class=ALLOWED kind=exists_head         zero_axiom=False hyps=False name=a304_cutFree_witness_L12
```

`a304_exists_cons_eight` is `{l} → 8 ≤ l.length → ∃ a b c d e f g k rest,
l = a :: …`, proved by `induction` — `exists_without_ctor`, so **not** present, and
`hyps=True` says why a reader should look. `WITNESS_ZERO_AXIOM=0` on this module while
`WITNESS_PRESENT=7` is the whole round in one line: the *verdict* is unaffected.

A candidate whose shape is right but whose row is disqualified is printed with the
offending names, never silently dropped:

```
case=neg_sorryAx_row_is_not_an_inhabitant kind=PASS expected=present=0 axiom_class=FORBIDDEN forbidden=['sorryAx'] got=…
case=neg_custom_axiom_row_is_not_an_inhabitant kind=PASS expected=present=0 axiom_class=FORBIDDEN forbidden=['a37_custom_axiom'] got=…
```

A record with no axiom audit (missing log / 0-byte log / compile-error log with 0
rows) gets `state=UNMEASURED` and **cannot** produce `WITNESS_PRESENT=0`:

```
case=neg_missing_log_never_becomes_WITNESS_ABSENT kind=PASS expected=state=UNMEASURED witness_absent_reason=False got=…
```

---

## 2. The third flip control, on the real module (pinned in `--selftest`)

`a304_cutFree_witness_L8` — `scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean`,
lines 389–394, copied **byte-for-byte** into a temp fixture (declaration line
through its own `#print axioms` line, 6 lines), with its real row copied out of the
archived round-34 log:

```
row_before : 'LangtonsAnt.A304.a304_cutFree_witness_L8' depends on axioms: [propext, Quot.sound]
row_after  : 'LangtonsAnt.A304.a304_cutFree_witness_L8' depends on axioms: []
```

Nothing else changes — same source bytes, same targets, same declaration record:

```
ARTIFACT_FLIP_REALMODULE module=A304CutFreeClosedFormEight witness=a304_cutFree_witness_L8 source=scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean log=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log decl_line=389 slice_lines=6
ARTIFACT_FLIP_REALMODULE axis=WITNESS_ZERO_AXIOM before=0 after=1 moved=yes (INFORMATIONAL axis)
ARTIFACT_FLIP_REALMODULE axis=WITNESS_PRESENT before=1 after=1 moved=NO (VERDICT axis: must NOT move)
ARTIFACT_FLIP_REALMODULE axis=verdict before=PASS after=PASS moved=NO (must NOT move)
```

The same single-row flip, replayed through the **unmodified round-36 tool**
(read-only, same fixture, its own 0-axiom side spelled `does not depend on any
axioms` because round 36 does not treat `depends on axioms: []` as 0-axiom):

```
gate_round36 row='depends on axioms: [propext, Quot.sound]'  verdict=PASS_PARTIAL  witnesses=0  ['WITNESS_ABSENT …']
gate_round36 row='does not depend on any axioms'             verdict=PASS           witnesses=1  []
```

That is the defect and its fix, on one row of one real module: round 36 let the same
fact (the row is `[]`) move a **verdict**; round 37 moves only the informational
axis, and the verdict is unchanged.

`--selftest` also carries the synthetic version of that control
(`ARTIFACT_SPLIT`, `present=1->1 held=yes zero_axiom=1->0 moved=yes`) so the split is
pinned even if the A304 module is ever edited.

---

## 3. Everything round 36 had, re-verified (not assumed)

| item | state in round 37 | pin |
| :--- | :--- | :--- |
| four-name aggregate (`ALL_PASS` / `PARTIAL_PRESENT` / `REJECTED_PRESENT` / `FAIL`) | kept unchanged | `AGGREGATE_6: …` + `GATE_VERDICT=…` in every `--all` run |
| de-commented `sorry` / `admit` / `axiom` / `native_decide` / `ofReduceBool` / `trustCompiler` / `implemented_by` scan | kept; comments and header prose still do not fire | `pos_sorry_*`, `pos_admit`, `pos_custom_axiom_decl`, `neg_block_comment_sorry`, `neg_trustCompiler_in_header_prose_is_not_a_hit`, … |
| parameterised `def … : Prop` detection | kept, with the four round-34/35 regressions **plus** the two the Lead named | §3.1 |
| `sorryAx` read from the LOG only (declared `sorryAx: 0` is a value, not an occurrence) | kept | `pos_sorryAx_from_log_only`, `neg_declared_sorryAx_zero_is_zero`, `neg_real_sorryAx_row_still_counts`, `pos_bp149_no_longer_FAILs_on_its_own_header_line` |
| idempotent `--fix-move`, dry by default | kept | `pos_d_fixmove_moves_once_then_zero`, `neg_d_fixmove_second_run_leaves_digest_identical`, `neg_fixmove_dry_run_is_the_default_in_main` + §7.4 |
| AST audit of `subprocess.run` sites | kept, now also asserts the **call name and line** | `pos_ast_finds_subprocess_in_compile_helper`, `pos_ast_names_the_subprocess_run_site` (`call=subprocess.run line=3`), `neg_ast_no_subprocess_in_this_tool` |
| `lines == wc -l` | kept | `pos_ast_lines_is_wc_l`, `neg_round34_lines_was_one_too_many`, `pos_round36_wc_l_equals_split_pieces_minus_one` |
| fake obligation (`:= True`) is a verdict input; a real stated `def … : Prop` is a FLAG | kept | `pos_fake_obligation_is_its_own_reason`, `pos_parameterised_obligation_is_FLAG_ONLY`, `neg_real_obligation_never_downgrades_the_verdict` |

### 3.1 The two fixed `defs_prop` regressions the Lead named

Both are parameterised predicate definitions in real modules (not fixtures). They
must be *found*, typed `Prop`, marked `parameterised`, **not** `fake`, and their own
body — not the next declaration's — must be the one read:

```
case=neg_defs_prop_s102_decides_detected_as_parameterised   kind=PASS expected=found=1 type=Prop params=True fake=False body_has_eq=True got=…
case=pos_defs_prop_s102_decides_counts_as_param_real        kind=PASS expected=param_real=1 fake=0 got=…
case=neg_defs_prop_BotFluxOccupied_detected_as_parameterised kind=PASS expected=found=1 type=Prop params=True fake=False body_has_eq=True got=…
case=pos_defs_prop_BotFluxOccupied_counts_as_param_real      kind=PASS expected=param_real=1 fake=0 got=…
```

`S102BotOccupiedArcWordDecision.lean:150` (`def s102_decides (m P : Nat) (w : Nat → Bool) : Prop := s102_botPhaseCount P w = m`)
and `S98BotOccupiedWordCharacterization.lean:101` (`def BotFluxOccupied … : Prop := upDepartures P w (botLayer P w) = m`).
The round-34 regressions (`a298_MatchAtUniform` parameterised, `s106_open` bare,
`caseI97_*` fake×2) are still pinned in the same loop.

---

## 4. `SELFTEST_PASS=<P>/<P+N>`, and what backs `SELFTEST_ENCODES_ARTIFACT=0`

```
SELFTEST_POS=83/83
SELFTEST_NEG=69/69
SELFTEST_PASS=152/152
SELFTEST_FORMAT=PASS=152/DENOM=152 with P=83 N=69; DENOM_IS_P_PLUS_N=yes DENOM_IS_NOT_P=yes (the denominator is the number of CONTROLS P+N=83+69, never the numerator `passed` and never `P` alone)
SELFTEST_CASES=152 POSITIVE=83 NEGATIVE=69 DISTINCT_NAMES=152
SELFTEST_RECORDS_PER_CASE=1 (records=152 cases=152 distinct=152)
ARTIFACT_CHECK literal_expectation_cases_all_pass=True (151/152 expectations written as literals; exempt=['pos_artifact_mutation_detected'])
ARTIFACT_CHECK two_independent_counters_agree_on_archive=yes (18 files)
ARTIFACT_CHECK real_file_controls_use_declared_targets=10/10
ARTIFACT_FLIP_CONTROLS=7/7 (>=3 required; each control changes the COUNTED OBJECT -- type, proof term, log axiom set, or stated proposition -- not a label; 5 count flips + 1 axis splits + 1 real-module control)
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0
```

**152 controls: 83 positive, 69 negative** (the brief asked for ≥6 of each). The
denominator is `len(cases)`, and the next line decomposes it as `P+N` from `len(pos)`
and `len(neg)` — round 30's `SELFTEST_PASS=50/44` (numerator `pos_pass`, denominator
`P+N`) cannot be produced here, and `DENOM_IS_NOT_P=yes` says so explicitly on every
run.

The seven controls, each of which changes the **counted object**, never a label:

```
ARTIFACT_FLIP case=exists_type_vs_forall_type              changes=type             before=1 after=0 flipped=yes
ARTIFACT_FLIP case=allowed_axiom_vs_custom_axiom           changes=log-axiom-set    before=1 after=0 flipped=yes
ARTIFACT_FLIP case=vacuous_named_witness_vs_real_exists    changes=statement        before=0 after=1 flipped=yes
ARTIFACT_FLIP case=closed_numeric_vs_vacuous_forall        changes=statement        before=0 after=1 flipped=yes
ARTIFACT_FLIP case=exists_without_ctor_vs_exists_with_ctor changes=proof-term       before=0 after=1 flipped=yes
ARTIFACT_SPLIT case=zero_axiom_vs_propext_axiom            changes=log-axiom-set    present=1->1 held=yes zero_axiom=1->0 moved=yes
ARTIFACT_FLIP_REALMODULE … (the A304 control, §2)
```

A tool fitted to "0 axioms is the witness" fails `ARTIFACT_SPLIT` and the A304
control; a tool fitted to "any `∃` is a witness" fails `allowed_axiom_vs_custom_axiom`,
`exists_without_ctor_vs_exists_with_ctor` and `exists_type_vs_forall_type`. The
`SELFTEST_ENCODES_ARTIFACT_WHY` line records *why*, and states the one property that
is grep-checkable in the source: `WITNESS_ZERO_AXIOM` occurs in print/report/JSON
paths and in the control rows, and in **no** `bump()` call.

The one non-literal expectation is the mutation probe, whose expectation is the
*unmutated* audit of the same record (a mutation probe, not consent). Every other
expectation is a literal string written into the file and compared as a string.

---

## 5. `--archive-check`: both spellings, and which one matched

Both names of **both** records are accepted and the match is printed per module
(`log_spelling=` / `decl_spelling=`; `NONE` = both absent):

```
ARCHIVE_CHECK_SPELLING_RULE: both accepted spellings are tried for BOTH records and the one that MATCHED is printed per module …
LOG_OK  module=BP150VoltageHalfMassIdentity path=…/BP150VoltageHalfMassIdentity.lean.log spelling=<M>.lean.log size=1309
DECL_OK module=BP150VoltageHalfMassIdentity path=…/BP150VoltageHalfMassIdentity.summary    spelling=<M>.summary
SPELLING_MATCH log_plain=<M>.log:0 log_lean=<M>.lean.log:5 log_none=1
SPELLING_MATCH decl_plain=<M>.summary:3 decl_lean=<M>.lean.summary:0 decl_none=3
PHANTOM_MISSING_AVOIDED=0 (declarations found under the `.lean.summary` spelling: a one-spelling ruler would have called these missing)
SPELLING_ALSO_PRESENT log_both=0 decl_both=0 (modules filed under BOTH spellings; the first-tried one is the one printed above …)
MISSING_DECL=3 (informational; a missing `<M>.summary` or `<M>.lean.summary` is NOT a missing log …)
```

Pinned by four new cases — `<M>.summary`-only, `<M>.lean.summary`-only, both present,
and a declaration absent under either spelling (which must stay `MISSING_LOG=0`):

```
case=pos_archive_check_spelling_plainonly_accepted kind=PASS expected=state=OK log=<M>.lean.log decl=<M>.summary missing=0 decl_missing=0 got=…
case=pos_archive_check_spelling_leanonly_accepted  kind=PASS expected=state=OK log=<M>.lean.log decl=<M>.lean.summary missing=0 decl_missing=0 got=…
case=pos_archive_check_spelling_both_accepted      kind=PASS expected=state=OK log=<M>.log decl=<M>.summary missing=0 decl_missing=0 got=…
case=neg_missing_declaration_is_not_a_missing_log  kind=PASS expected=missing_log=0 decl_missing=1 decl_spelling=NONE got=…
case=pos_archive_check_prints_the_matched_spelling  kind=PASS expected=log_spelling=True decl_spelling=True phantom=True tier=True got=…
```

Measured on the four archives (this is where the round-36 phantom lived):

| round | `log_plain` | `log_lean` | `log_none` | `decl_plain` | `decl_lean` | `decl_none` | verdict |
| :-: | -: | -: | -: | -: | -: | -: | :--- |
| 34 | 0 | 7 | 0 | 1 | **6** | 0 | COMPLETE |
| 35 | 0 | 7 | 0 | 3 | **4** | 0 | COMPLETE |
| 36 | 0 | 6 | 1 | 3 | 0 | 4 | INCOMPLETE |
| 37 (same dir) | 0 | 5 | 1 | 3 | 0 | 3 | INCOMPLETE |

So the spelling axis is worth **6 phantom declarations on round 34 and 4 on round 35**
(`PHANTOM_MISSING_AVOIDED=6` / `=4`), and it was worth **0** on this round's own
archive. The three declarations that *are* reported absent in
`research/gate-logs-2026-12-10-round36/` (`A308…`, `Round146…`, `Round139…`) are
absent under **both** spellings **and** absent anywhere in the repository (searched
by filename: `find . -name '*A308*' -o -name '*Round146*' -o -name '*Round139*'`), so
they are genuinely unwritten records, not a spelling artefact — and `MISSING_DECL`
stays informational, so none of them can inflate `MISSING_LOG`.

---

## 6. `SIGMA_INPUT_UNMEASURED`: the machine that refuses a `Σ`

Unchanged from round 36 for `printed` / `zero_axiom`, extended in two directions this
round, and pinned by four cases (`neg_sigma_refuses_to_sum_an_unmeasured_cell`,
`neg_sigma_names_the_unmeasured_input`, `neg_sigma_refuses_on_an_unmeasured_LINES_cell`,
`neg_sigma_refuses_on_a_zero_row_log`):

1. a `—` **`lines`** cell (`SOURCE_UNRESOLVED`) refuses exactly like a `—` `printed` cell;
2. a log with **non-empty bytes but zero `#print axioms` rows** measures *nothing* —
   a compile error is not an axiom audit, so it may not contribute a zero.

Round 35's Σ still reproduces exactly (three sums, no cell `—`):

```
SIGMA_PRINTED=237
SIGMA_ZERO_AXIOM=140
SIGMA_LINES=3850
SIGMA_REFUSED=0
SIGMA_VERDICT=MEASURED
```

Round 37's own manifest refuses, and names the inputs and the fields — **6**
`SIGMA_INPUT_UNMEASURED` lines, one per unmeasured field (abridged here to 4 of the 6
`SIGMA_ITEM` rows and 4 of the 6 `SIGMA_INPUT_UNMEASURED` lines; the run's own count
is `grep -c '^SIGMA_INPUT_UNMEASURED' = 6`, and `grep -c SIGMA_PRINTED = 0`):

```
SIGMA_ITEM module=Round146RankUsedPrefixLadder           printed=—      zero_axiom=—      lines=358    [UNMEASURED]
SIGMA_ITEM module=A308CutFreeLOneMinimalRefutation       printed=—      zero_axiom=—      lines=179    [UNMEASURED]
SIGMA_ITEM module=Round139RankOneRungNine                printed=—      zero_axiom=—      lines=856    [UNMEASURED]
SIGMA_INPUT_UNMEASURED module=Round146RankUsedPrefixLadder field=printed why=NO_MEASURED_LOG
SIGMA_INPUT_UNMEASURED module=A308CutFreeLOneMinimalRefutation field=printed why=NO_MEASURED_LOG
SIGMA_INPUT_UNMEASURED module=A308CutFreeLOneMinimalRefutation field=zero_axiom why=NO_MEASURED_LOG
SIGMA_INPUT_UNMEASURED module=Round139RankOneRungNine field=zero_axiom why=NO_MEASURED_LOG
SIGMA_REFUSED=1 (no Σ is printed while any input cell is unmeasured)
SIGMA_VERDICT=UNMEASURED
```

Exit code **1**. No `SIGMA_PRINTED=` line exists in that output.

---

## 7. The six modules the Lead accepted in round 36 — measured verdicts

**I was told** that two of the six carry a `LEAD_MICROFIX` (A308 binder annotations;
Round146 a stray `omega` removed). The tool does not care about, look for, or apply a
microfix: it reads the source bytes and the archived log bytes as they are. Stated
here because it is context a reader needs, not because any number below uses it.

Command (no round-37 archive exists; the records live in the round-36 archive, and
the header says so: `ROUND_NOTE=round-37: the six modules accepted in round 36,
audited against the round-36 archive (no round-37 archive exists)`):

```
python3 scripts/gate_round37.py --all --round 37
```

Exit **1**, `AGGREGATE_6: all_pass=3 partial=0 rejected=1 failed=2`,
`GATE_VERDICT=FAIL`, `ARCHIVE=research/gate-logs-2026-12-10-round36`,
`INPUT_SNAPSHOT_MD5=80b31f011dc9f4f77d92c6d3b8e64bb8`.

| module | verdict | `WITNESS_PRESENT` | `WITNESS_ZERO_AXIOM` | witness state | why the verdict is what it is |
| :--- | :--- | -: | -: | :--- | :--- |
| `BP150VoltageHalfMassIdentity` | **PASS** | 2 | 2 | PRESENT | record complete (`<M>.lean.log` 1309 B + `<M>.summary`) |
| `CaseI101Family19Band23KernelSweep` | **PASS** | 57 | 57 | PRESENT | printed 68/68, zero_axiom 60 |
| `CaseI102Family18Band1Assembly` | **PASS** | 4 | 4 | PRESENT | printed 14/14, zero_axiom 11 |
| `Round146RankUsedPrefixLadder` | **FAIL** | 0 | 0 | UNMEASURED | `LOG_EMPTY …Round146RankUsedPrefixLadder.lean.log is 0 bytes` |
| `A308CutFreeLOneMinimalRefutation` | **FAIL** | 0 | 0 | UNMEASURED | `LOG_ERROR … :1:0: error: unknown module prefix 'A229WidthParityMaster'` → `NO_PRINTED_ROWS`, `UNPRINTED_TARGETS printed=0 targets=6` |
| `Round139RankOneRungNine` | **MISSING_LOG** | 0 | 0 | UNMEASURED | no log bytes for this module in this archive |

Not one of these six verdicts is moved by the witness axis, and that is the correct
result: three are `UNMEASURED` because the **record** is absent or unusable
(0-byte log / compile-error log / log not in this archive), which the tool reports as
such instead of inventing a `WITNESS_PRESENT=0`. The three verdicts that are not
`PASS` are **archive defects, not module re-grades**, and they are byte-verifiable:
`stat -c%s Round146…lean.log` = 0; `head -1 A308…lean.log` is the compiler error
above; `ls Round139*` in that directory prints nothing.

### 7.1 `Round139` audited against the archive that *does* hold its record

Its log was archived in round **31** (`Round139RankOneRungNine.lean.log`, 4640 B) and
its declaration in round 31 too. Auditing *that* archive is a separate, clearly
labelled measurement — it is not a back-fill into round 37:

```
python3 scripts/gate_round37.py --module Round139RankOneRungNine \
    --archive research/gate-logs-2026-12-10-round31 \
    --decl-dir research/gate-logs-2026-12-10-round31,research/gate-logs-2026-12-10-round30,scratch-codex/persist-c
```

Exit **0**:

```
  log         research/gate-logs-2026-12-10-round31/Round139RankOneRungNine.lean.log  size=4640 md5=61262ee8b85aabd3b4a2900667ab1ae5
  printed     63  = 62 `depends on axioms` + 1 `does not depend on any axioms`
  zero_axiom  1 of 63 rows (rounded to `[]`)
  targets     63
  WITNESS_PRESENT   n=2  state=PRESENT
  WITNESS_ZERO_AXIOM n=1 of 2 candidates  (INFORMATIONAL ONLY)
  WITNESS_CAND line=534 present=True axiom_class=ALLOWED kind=closed_numeric zero_axiom=False name=allLists9_decomp
  WITNESS_CAND line=765 present=True axiom_class=ALLOWED kind=closed_eval    zero_axiom=True  name=tb_N9_rank_one_witness
  MODULE_VERDICT Round139RankOneRungNine = PASS
```

`PRESENT=2 > ZERO_AXIOM=1`: the module states two inhabitants, only one of which is
0-axiom. Round 36 would have counted 1 — this is the split axis doing its job on a
third real module, and it is the same number its own summary declared
(`zero_axiom=1`).

---

## 8. Before → after on the two archives that can show the change

Both runs are on **unchanged** record bytes; the tool is the only variable.

| archive | `gate_round36.py` (predecessor, read-only) | `gate_round37.py` |
| :--- | :--- | :--- |
| round **34** (7 modules) | `all_pass=5 partial=2` → `PARTIAL_PRESENT`, exit **1**; A304/A305 `PASS_PARTIAL` (`struct_zero_axiom=0`) | `all_pass=7 partial=0` → **`ALL_PASS`**, exit **0**; A304 `present=7 zero=0`, A305 `present=2 zero=0` |
| round **35** (7 modules) | `all_pass=7` → `ALL_PASS`; `struct_zero_axiom=128` | `all_pass=7` → `ALL_PASS`, exit 0; `WITNESS_PRESENT_TOTAL=133`, `WITNESS_ZERO_AXIOM_TOTAL=128` |

Round 35, per module (`present` vs the old 0-axiom count):

| module | round 36 `struct_zero_axiom` | round 37 `WITNESS_PRESENT` |
| :--- | -: | -: |
| `A306RefuteCutFreeCountingObligation` | 1 | **3** |
| `A307CutFreeWindowWidthSharp` | 11 | 11 |
| `S113LayerTableMinimalPeriodSelfContained` | 3 | 3 |
| `Round145RankUsedStrictIncrease` | 10 | **11** |
| `CaseI99Family19Q9ClauseTable` | 92 | 92 |
| `BP149VoltageBinomialTotal` | 3 | **4** |
| `CaseI100Family20Prefix` | 8 | **9** |
| Σ | 128 | **133** |

The five recovered rows are exactly the ones round 36 printed as
`WITNESS_NAME_ONLY_RECLASSIFIED` (`name_only_reclassified=2` in round 36's total,
now `0`), e.g.

```
  WITNESS_PRESENT_LINE module=A306RefuteCutFreeCountingObligation line=237 kind=exists_head axioms=['propext'] name=a306_refutation_inhabited
  WITNESS_PRESENT_LINE module=BP149VoltageBinomialTotal         line=317 kind=closed_eval axioms=['propext'] name=bp149_witness_voltage_total_4
```

Round 36 called those "name-only reclassifications" — a row with a witness word in
its name whose row is not 0-axiom, therefore *not counted*. They are inhabited
statements closed with `propext`; round 37 counts them, and `propext` is allowed by
the brief.

Round 34 (7/7 PASS, `present` per module):

```
WITNESS_ITEM module=A304CutFreeClosedFormEight   present=7  zero_axiom=0  struct_candidates=8  legacy_name=3 state=PRESENT
WITNESS_ITEM module=A304bCutFreeTransferMatrix   present=17 zero_axiom=1  struct_candidates=19 legacy_name=2 state=PRESENT
WITNESS_ITEM module=A305CutFreeEqualityRegion    present=2  zero_axiom=0  struct_candidates=4  legacy_name=2 state=PRESENT
WITNESS_ITEM module=S112CandidateGeomResidueZeroCriterion  present=7 zero_axiom=4 …
WITNESS_ITEM module=BP148PortVoltageFiberCardinality       present=5 zero_axiom=4 …
WITNESS_ITEM module=Round144RankUsedLadderSixSevenEight    present=26 zero_axiom=26 …
WITNESS_ITEM module=CaseI98Family19ClauseTable             present=15 zero_axiom=15 …
WITNESS_PRESENT_TOTAL=79 (VERDICT INPUT; informational sums below)
WITNESS_ZERO_AXIOM_TOTAL=50 (INFORMATIONAL ONLY; not a verdict input)
```

### 8.1 One more defect found by running the tool (`ZERO_AXIOM_DRIFT` vs itself)

Building the A304 control exposed a latent inconsistency inherited from round 36:
`#print axioms` states a 0-axiom row in two shapes, and round 36 counted them with
two different rulers — the number it *printed* as `zero_axiom` was the **list** count
(`rows[name] == []`), while the `ZERO_AXIOM_DRIFT` check compared a declared
`zero_axiom=N` against the **shape** count (`does not depend on any axioms` only). A
log that spells a 0-axiom row `depends on axioms: []` therefore produced a phantom
`REJECTED ZERO_AXIOM_DRIFT`. Round 37 tries both readings and prints which matched:

```
* FLAG ZERO_AXIOM_CONVENTION declared=1 matched=LIST shape_rows=0 list_rows=1 (this log spells a 0-axiom row as `depends on axioms: []`; both shapes state the same fact, so this is a FLAG, not a drift)
```

Only a number matching **neither** reading is a drift (`neg_…` case unchanged:
`ZERO_AXIOM_DRIFT declared=0 recounted=1`). Without this fix the A304 control would
have moved the verdict `PASS → REJECTED` for a reason that has nothing to do with the
witness axis, which is precisely the kind of artefact this lane exists to remove.

---

## 9. Commands actually run (exit codes taken with `cmd; echo $?`, never through a pipe)

| # | command | exit | headline |
| :-: | :--- | :-: | :--- |
| 1 | `python3 scripts/gate_round37.py --selftest` | **0** | `SELFTEST_PASS=152/152`, `POSITIVE=83 NEGATIVE=69`, `ARTIFACT_FLIP_CONTROLS=7/7`, `SELFTEST_ENCODES_ARTIFACT=0` |
| 2 | `python3 scripts/gate_round37.py --selftest` (2nd) | **0** | `cmp` of the two runs: **byte-identical** |
| 3 | `… --all --round 37` | **1** | 3 PASS + 2 FAIL + 1 MISSING_LOG → `GATE_VERDICT=FAIL` (§7) |
| 4 | `… --all --round 36` | **1** | `all_pass=3 rejected=1 failed=3` (A309 FAIL on `sorryAx` rows, Round147 absent, …) |
| 5 | `… --all --round 35` | **0** | `GATE_VERDICT=ALL_PASS`, 7/7 PASS |
| 6 | `… --all --round 34` | **0** | `GATE_VERDICT=ALL_PASS`, 7/7 PASS (round 36: 5+2) |
| 7 | `… --archive-check --round 34 / 35 / 36 / 37` | **0 / 0 / 1 / 1** | `COMPLETE`, `COMPLETE`, `INCOMPLETE`, `INCOMPLETE`; spellings §5 |
| 8 | `… --ledger-remeasure --round 35` | **0** | `SIGMA_PRINTED=237`, `SIGMA_ZERO_AXIOM=140`, `SIGMA_LINES=3850` |
| 9 | `… --ledger-remeasure --round 37` | **1** | `SIGMA_REFUSED=1`, `SIGMA_VERDICT=UNMEASURED`, no Σ printed |
| 10 | `… --module Round139RankOneRungNine --archive …round31 --decl-dir …` | **0** | `MODULE_VERDICT … = PASS`, `present=2 zero_axiom=1` |
| 11 | `… --fix-move --round 36` (dry, ×2) | **0**, **0** | `MOVE_ELIGIBLE=0`, `DIR_UNCHANGED=yes`, both digests `219e1aaf…` |
| 12 | `… --all --round 37 --json` | **1** | parses; `tier`, `witness_present_n`, `witness_zero_axiom_n`, `witness_state`, `witness_not_covered` per module |
| 13 | `… --scan scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean` | **0** | `targets=25`, `WITNESS_CANDIDATES=8 eligible_for_WITNESS_PRESENT=7` |
| 14 | `… --strip scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean` | **0** | `LENGTH_PRESERVED=True NEWLINES_PRESERVED=True` |
| 15 | `python3 scripts/gate_round36.py --all --round 34` (predecessor, read-only) | **1** | the §8 "before" column |

`--fix-move` with an explicit manifest reports `MOVE_ELIGIBLE=12` and
`DIR_DIGEST_BEFORE = DIR_DIGEST_AFTER = 219e1aafa24ea9359303e6ba13d78bc4` on two
consecutive dry runs: the default path cannot move a file. The apply-path
idempotence (`run1=2 run2=0`, identical digests) is pinned on a temp directory by
`pos_d_fixmove_moves_once_then_zero` / `neg_d_fixmove_second_run_leaves_digest_identical`.

---

## 10. The one axis of this tool I still do not trust

**The "closed numeric equality about a concrete object" whitelist.** It is a
*syntactic* test (`literals`, `+ - * / % ^`, `.length`, names, no free binder, at
least one side carrying numeric evidence), and it is the only place where a real
statement can be silently *missed*:

* it does not cover a **bare application** statement — `theorem w : band1 (4 : Int)
  (47 : Int)` or `pred96 (4 : Int) (47 : Int) .east` are closed, decidable,
  inhabited facts with no relation symbol, and no criterion fires on them. I print
  them (`WITNESS_NOT_COVERED`, `not_covered_bare_application=7` on the six-module
  run — 5 in `CaseI102`, 2 in `CaseI101`) rather than let them be invisible, but on a
  module whose *only* inhabitant had that shape the tool would report
  `WITNESS_PRESENT=0` and produce a `PASS_PARTIAL` that is not true;
* it counts an `∃` under a **hypothesis** (`{l} → 8 ≤ l.length → ∃ …`) as present if
  the proof builds a term, so a conditional existential can stand in for a
  non-vacuity claim — I print `hyps=True/False` per candidate so a reader can see it,
  but the *verdict* does not distinguish the two;
* its numeric-evidence heuristic can over-accept a statement about a `def` that is
  not really "concrete" (`a304_consistency_table` is a statement about
  `a296_cutFreeList`, a computable list — arguably concrete, arguably not).

I did not widen the whitelist to cover these: every widening weakens the axis, and
the round-34/35/31 evidence above shows the current rule is sufficient for every
module in this campaign's archives. The honest description is: `WITNESS_PRESENT` is
**sound** (it never credits a vacuous or disqualified row) but not **complete**
(7 statements across the six modules are inhabited and not counted). A later round
that wants completeness should add a bare-application criterion *with its own flip
control*, not a quiet edit.

---

## 11. Scope

* **No mathematics.** `PASS` describes the consistency of a gate *record*.
* **Deterministic.** `SELFTEST_PASS` is `passed/(P+N)`; a second run is
  byte-identical (`cmp` exit 0); the A304 control reads real bytes and writes only
  into a `tempfile.mkdtemp`.
* **No back-fill.** A missing log is `MISSING_LOG`; a missing declaration is
  `MISSING_DECL`; neither is borrowed from a sibling round (the Round139 measurement
  in §7.1 names its own archive and is reported as a *separate run*).
* **No unmeasured sum.** `SIGMA_REFUSED=1` and no `SIGMA_PRINTED=` while any cell is `—`.
* **Owned files only.** `scripts/gate_round37.py` and this note. No `.lean` file was
  created, edited, compiled or imported; `CAMPAIGN_STATE.md` untouched;
  `scripts/gate_round36.py` still md5 `75ab4f9ceb379071d770eeee5c6360a3`.
