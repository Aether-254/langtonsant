# GATE_TOOL_ROUND41 — `scripts/gate_round41.py` (lane F8, round 41)

**TIER: EVIDENCE — a tool that measures bytes.** Every number below is re-derived, in the
same run, from a compile log, a `.lean` source or an archive directory listing. `PASS` is a
statement about the consistency of a gate *record*; it never asserts that a Lean theorem is
true, and nothing here upgrades evidence to a theorem.

> **SCOPE: this tool compiles nothing and claims no theorem is true.**
> Printed by every mode, immediately under the two TIER lines. It stays true in round 41
> even though the file now contains **exactly one approved process spawn** (`gate_one`,
> AST-attributed and printed on every run): **this lane spawned `lean` zero times**, ran
> `lake build` zero times, imported no `.lean` file and opened no `.olean`.

| file | lines | bytes | md5 |
| :--- | -: | -: | :--- |
| `scripts/gate_round41.py` | **3,944** | **190,157** | **`e7b2530235c0d53ed794978313da4458`** |
| `research/GATE_TOOL_ROUND41.md` (this note) | — | — | in the chat hand-back (a file cannot contain its own hash) |

Predecessors, **byte-unchanged, hashed on every run, never imported and never executed**
(`PREDECESSOR … PIN=yes`, printed by every mode):

```
scripts/gate_round40.py   3b83e06a2aa818b10077ac593a90ee52   2961 lines   139842 B   (direct parent)
scripts/gate_round39.py   6bd9458866e93e47168cbdd1991c5e68   1995 lines    90426 B   (one rung up)
```

All probing was done in `/tmp` (`tempfile.mkdtemp`). `SingleBlackEarly` / `SingleBlackFull`
were not touched, `scripts/gate_round40.py` was not edited, and no workbook file other than
the two named above was written.

---

## 0. The three required commands, exit codes as printed

```
$ python3 -m py_compile scripts/gate_round41.py                     -> PYC_EXIT=0
$ python3 scripts/gate_round41.py --selftest ; echo "ST_EXIT=$?"    -> SELFTEST=OK   ST_EXIT=0
                        SELFTEST_PASS=114/114   positive=72/72   negative=42/42   failed=0
$ python3 scripts/gate_round41.py --modules A318CutFreeTenCollapseRange,\
      Round151CorridorElevenStepLaw,BP154BallotFirstPassage --archive /tmp/gate41 \
      ; echo "GATE_EXIT=$?"                                        -> GATE_VERDICT=ALL_PASS  GATE_EXIT=0
                        UNPRINTED=0   INPUT_MD5_BEFORE == INPUT_MD5_AFTER   INPUT_MD5_STABLE=yes
```

Two consecutive identical invocations are **byte-identical** (`cmp` empty; the
`ARCHIVE_ARG` line is a function of the arguments, so the exact-archive run differs from the
`/tmp/gate41` run only on the provenance lines quoted in §6.3).

---

## 1. Diff against round 40 (2,961 → 3,944 lines)

Nothing was removed: every round-40 mode, control and printed field still exists. The
changes are additions plus four reworked functions.

| area | round 40 | round 41 |
| :--- | :--- | :--- |
| `sigma()` | dropped non-`PASS`/`PASS_PARTIAL` modules silently | keeps them with a machine-readable reason; adds `carry` (what the excluded modules hold) |
| Σ printing | `SIGMA included/excluded` + one total block | `SIGMA_SCOPE=ARCHIVE|SUBSET`, `SIGMA_EXCLUDED_CARRY`, and **`excluded_modules=[…]` repeated on `PROP3_SIGMA`, `SIGMA_TOTALS` and the `WITHHELD` line** |
| `SELFTEST_PASS` | printed `<pass>/<P+N>` plus positive/negative | shape computed in `pass_shape()`; adds numerator/denominator lines, a `SELFTEST_PASS_SHAPE_OK` check and the *labelled* round-30 string |
| `def : Prop` | three classes + `DEF_PROP_PRINTED` flag | adds `DEF_PROP_CLASS` (nullary/parameterised counts), `PARAMETERISED_DEF_PROP`, **`DEF_PROP_PRINT_AUDIT`** (which `def : Prop` rows are in the `#print axioms` block, with log line numbers) and `AXIOM_BLOCK_ROW_SPLIT` |
| `asserted` ruler | name occurs in a theorem statement | name **is a top-level `∧` conjunct** of a statement (`asserted`); a mere occurrence is `mentioned` and is printed as a FLAG |
| `find_log()` | returned `(path, state)`; first/unique match | returns a dict; **ranked** candidates, `shadows=[…]` with each loser's class, `FALLBACK_*` states |
| `--archive` | the only place a record may be | falls back to the round archives, **named**; `--no-archive-fallback` makes absence a `MISSING` |
| process spawns | 0 | **1**, in `gate_one`, AST-attributed; a second spawn anywhere fails `AST_AUDIT_OK` |
| AST audit | counts calls | attributes every spawn to its **enclosing function** and prints the sites |
| inputs | `INPUT_SNAPSHOT_MD5` | `INPUT_MD5_BEFORE` / `INPUT_MD5_AFTER` / `INPUT_MD5_STABLE` |
| pinned inputs | none | `INPUT_PIN` table (11 inputs), `drift_skip()` turns a moved byte into a **named SKIP**, never a silent pass and never a tool failure |
| `--modules` empty | fell back to the manifest silently | `MODULES_SELECTION=EMPTY`, `GATE_VERDICT=NONE`, **exit 2**, no substitution |
| controls | 52 + 30 | **72 + 42 = 114**, 12 named skips (§10.4) |

---

## 2. Defect 1 — `SIGMA_SCOPE`: a subset Σ can no longer be read as an archive Σ

**The round-40 defect, restated in its own numbers.** `sigma()` aggregated only
`PASS`/`PASS_PARTIAL` and printed the excluded set nowhere, so a batch whose *only* defect
sat in a `REJECTED_*` module printed `PROP3_SIGMA … obligation-asserted=0` — a clean bill of
health for a set that excluded the patient.

**The fix, in three parts.**

1. `sigma()` no longer drops a module: each excluded module keeps `verdict` and gains
   `_sigma_excluded_why` (`VERDICT_NOT_IN_SIGMA_CLASS` / `NO_LOG`), and `s["carry"]` counts
   what the excluded modules hold (`printed`, `asserted`, `defects`, `soft`).
2. `excluded_modules_str()` is the single formatter used by **every** Σ line, so `[]` is
   printed (never omitted) when the Σ really is the whole archive.
3. `scope=archive|subset` is printed on `PROP3_SIGMA`, `SIGMA_TOTALS` and the `WITHHELD`
   line, together with `SIGMA_SCOPE=… sigma_covers=i/n`.

```
SIGMA_SCOPE=subset included=1 excluded=1 archive_modules=2 sigma_covers=1/2
SIGMA_SCOPE_RULE a Sigma over a SUBSET may never be read as a Sigma over the archive: every Sigma line below repeats excluded_modules=[S41Asserted:REJECTED_BY_MEMORY]
SIGMA_INCLUDED_MODULES=['S41Ok']
SIGMA_EXCLUDED_MODULES=[S41Asserted:REJECTED_BY_MEMORY] reasons=[('S41Asserted', 'VERDICT_NOT_IN_SIGMA_CLASS')]
SIGMA_EXCLUDED_CARRY printed-rows=0 obligation-asserted=1 defects=2 soft=0 modules=1 …
PROP3_SIGMA declared-obligation=1 … obligation-asserted=0 scope=subset excluded_modules=[S41Asserted:REJECTED_BY_MEMORY]
SIGMA_TOTALS … scope=subset excluded_modules=[S41Asserted:REJECTED_BY_MEMORY]
```

`obligation-asserted=0` is still printed — because it *is* 0 over the included modules — but
it can no longer be read as a statement about the archive: the excluded module is named on
the same line, and `SIGMA_EXCLUDED_CARRY obligation-asserted=1` states the number the Σ does
not contain. (Output above is from the fixture pair that reproduces the case; the exact
strings are asserted by `pos_sigma_scope_prints_excluded_modules`,
`pos_sigma_excluded_carry_is_the_a314_defect` and `neg_sigma_excluded_assertion_is_not_in_the_total`.)

**On the real bytes** the same defect is now measured where it still exists — see §5.

---

## 3. Defect 2 — `SELFTEST_PASS=<P>/<P+N>`

Round 30 printed `SELFTEST_PASS=50/44`: numerator = positive passes, denominator = **N**.
The shape is now produced by one function and self-checked:

```
SELFTEST_PASS=114/114
SELFTEST_PASS_NUMERATOR=114 (= positive=72 + negative=42)
SELFTEST_PASS_DENOMINATOR=114 (= P=72 + N=42)
positive=72/72
negative=42/42
SELFTEST_PASS_SHAPE_OK=yes numerator==positive+negative=yes denominator==P+N=yes numerator!=positive_count=yes P!=N=yes (round 30 concatenated the two totals into `72/42`, which reads as a failure rate; the string above is `114/114`)
SELFTEST_ROUND30_SHAPE=72/42 (the WRONG shape of THIS run …)
SELFTEST_DENOM_IS_P_PLUS_N=yes P=72 N=42 DENOM=114
```

`P = 72 ≠ N = 42`, so the two strings cannot collide, and the wrong one is printed **only**
with the label that says it is wrong. `pos_pass_shape_is_p_plus_n`, the historical
`pos_round30_artifact_reproduced` (`50/44 -> 94/94`) and
`neg_pass_shape_is_not_the_round30_string` pin both directions.

---

## 4. Defect 3 — `def : Prop`: parameterised vs theorem vs printed-in-the-block

Three separate measurements, never one number:

```
DEF_PROP_CLASS nullary=2 parameterised=0 (a PARAMETERISED `def f (x : T) : Prop` is a PREDICATE, not an obligation …)
PARAMETERISED_DEF_PROP n=0 names=[] excluded_from_obligation_count=yes
DEF_PROP_PRINT_AUDIT printed_in_axiom_block=2 names=['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] log_lines=[14, 15] unprinted=0 names=[] zero_rows_in_block=2 rule=VIOLATION
AXIOM_BLOCK_ROW_SPLIT printed_rows=15 theorem_rows=13 def_prop_rows=2 def_other_rows=0 abbrev_rows=0 unmatched_rows=0 grep_wc_l_overcounts_by=2 (only theorem_rows are theorems: `grep -c "does not depend" | wc -l` counts definitions too)
PRINT_COVERAGE targets=15 printed=15 UNPRINTED=0 missing=[]
```

So for `Round151` the honest reading is now on one screen: **15 printed rows are 13 theorems
+ 2 `def : Prop`, 3 rows say "does not depend on any axioms" and only 1 of them is a
theorem**, and a `grep | wc -l` over the block overcounts by exactly 2 — with the two names
and the two log line numbers printed. `A318`'s single `def : Prop` is correctly reported as
`printed_in_axiom_block=0 … unprinted=1 names=['a318_cutFree10_L16_first_cell']`, and
`BP154` as `nullary=0 parameterised=0`.

**And the second half of requirement 3, the ruler itself.** Round 40 asked "does the name
occur in the statement?", which fires on `theorem t : obligation ↔ P` — a theorem that proves
an *equivalence* and asserts neither side. Measured on the round-41 bytes:

| name | module | round-40 ruler | round-41 ruler |
| :--- | :--- | :--- | :--- |
| `a314_honesty_boundary` | A314 | `ASSERTED` | `ASSERTED` — `theorem a314_honesty_boundary_holds : a314_honesty_boundary`, the statement **is** the name |
| `r151_N11_step_obstruction_firstEdge` | Round151 | `ASSERTED` → verdict forced to `PASS_PARTIAL` | `MENTIONED` — it is one side of `… ↔ (∀ s, …)`; verdict untouched, and the mention is printed as a FLAG |

Round 41 computes `is_conjunct_of()`: strip binders, split the statement on top-level `∧`,
and require one part to be *exactly* the name. So an assertion is still caught (A314,
`theorem s41_and : (1 = 1) ∧ s40_open`), and an equivalence is not convicted
(`theorem s41_iff : s40_open ↔ (∀ n, n = n + 0)`). Both directions are controls:
`pos_a314_exact_statement_is_still_an_assertion`, `pos_conjunct_statement_is_an_assertion`,
`pos_iff_statement_is_not_an_assertion`, `neg_r151_mention_is_not_an_assertion`.

---

## 5. A record that no longer exists: the round-39 `A314` kernel-OOM log was **replaced**

This was found by the round-40 control failing, not by reading prose.

```
INPUT_PIN ok=10 drifted=1 absent=0 total=11
INPUT_PIN_DRIFTED key=a314_log path=research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e pinned=523936c234a8bc763bfcf161fac5b55b
```

`gate_A314.log` was overwritten **in place** at `2026-12-10 21:27:49 +08:00`; its new bytes
are byte-identical to `r41_A314CutFreeEightThirteen.lean.log` (26 clean rows, md5
`05d3fe74…`). The record round 40 quoted as its decisive evidence — 77 lines, 6,017 bytes,
22 memcap markers, md5 `523936c2…` — **is now quoted nowhere but in prose**: a `grep` over
the repository finds that md5 only inside `GATE_TOOL_ROUND40.md`, `PREPRINT_V11_DELTA_V13.md`
and the two gate scripts. The A314 *source* moved as well (md5 `36dc2a95…`, re-pinned).

Consequences, stated plainly:

* 11 round-40 controls written against those two files are now **SKIPPED and NAMED**
  (`reason=INPUT_DRIFT … != pinned …`) and excluded from the `-/-` denominator — never
  passed silently, never reported as a tool failure. `SELFTEST_SKIPPED_NAMES` lists them.
* The memcap axis itself is **not** left untested: the fixture group
  (`pos_memcap_class_and_counts`, `pos_mixed_memcap_counts`,
  `pos_tagged_error_line_is_counted`, `pos_typeerror_class_and_counts`,
  `neg_memcap_is_not_a_theorem_failure`) plus a **real record that is still on disk**,
  `research/gate-logs-2026-12-10-round37/REJECTED_Round147_memcap100.log`
  (`pos_round147_memcap_record -> kernel-oom/101/100/0/1`), carry it.
* The drift itself is a control: `pos_a314_round39_record_was_replaced` and
  `pos_a314_record_is_now_the_r41_success_log`.

**This lane did not repair or restore that record** — see §11.

---

## 6. New in round 41 besides the three required fixes

### 6.1 `LOG_SHADOW` — two records for one module

The round-41 archive holds a *failed* first attempt and a *successful* re-gate for the same
module. A first-match ruler would print `REJECTED_COMPILE_ERROR` for a module the Lead
re-gated as `PASS`. Candidates are ranked (exact legacy name, then the `.lean.log` success
convention, then the rest) and the loser is printed with its own class:

```
  RECORD log=research/gate-logs-2026-12-10-round41/r41_A317CutFreeEightThirteenSymbolic.lean.log lookup=TIER src=…
  FLAG LOG_SHADOW chosen=r41_A317CutFreeEightThirteenSymbolic.lean.log ignored=[('r41_A317CutFreeEightThirteenSymbolic.log', 'type-error', 0)] SHADOW_CLASS_DIFFERS=[…] (two records name this module: the ranking prefers the `.lean.log` success convention, and the loser is PRINTED with its own class -- this tool does not decide which record is the record of truth)
```

### 6.2 `INPUT_PIN` / `drift_skip()` / `INPUT_MD5_STABLE`

Eleven inputs are pinned by md5. A moved input is named on every control it invalidates and
on every run (`INPUT_PIN_DRIFTED …`). The batch hashes its inputs before and after and
prints `INPUT_MD5_BEFORE` / `INPUT_MD5_AFTER` / `INPUT_MD5_STABLE`.

### 6.3 `--archive` fallback, named (this is why the brief's command works)

`/tmp/gate41` **does not exist**, so the literal reading of the brief returns three `MISSING`
records and `GATE_VERDICT=FAIL`:

```
ARCHIVE_ARG=/tmp/gate41 exists=no fallback=on modules=3
ARCHIVE_ARG_EXISTS=no (the directory the caller named does not exist; … `--no-archive-fallback` turns this batch into MISSING records -- never into a PASS)
  RECORD log=research/gate-logs-2026-12-10-round41/r41_A318…lean.log lookup=NAMED src=…
  FLAG RECORD_ARCHIVE_FALLBACK requested=/tmp/gate41 used=research/gate-logs-2026-12-10-round41 (…)
```

Pointed at the real archive the same batch prints `lookup=NAMED`, `archive-byte-identical
numbers`, and **no** `RECORD_ARCHIVE_FALLBACK` flag. The two runs differ on those provenance
lines only. `--no-archive-fallback` reproduces the strict reading:

```
  RECORD log=MISSING lookup=NO_ARCHIVE src=scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean
  MODULE_VERDICT A318CutFreeTenCollapseRange = MISSING
  RECORD log=MISSING lookup=NO_ARCHIVE src=scratch-codex/persist-c/Round151CorridorElevenStepLaw.lean
  MODULE_VERDICT Round151CorridorElevenStepLaw = MISSING
  RECORD log=MISSING lookup=NO_ARCHIVE src=scratch-codex/persist-bprime/BP154BallotFirstPassage.lean
  MODULE_VERDICT BP154BallotFirstPassage = MISSING
AGGREGATE_PARTITION all_pass=0 partial=0 rejected=0 failed=0 missing=3 (modules=3 present=0)
AGGREGATE_FOUR_NAMES=ALL_PASS|PARTIAL_PRESENT|REJECTED_PRESENT|FAIL severity=FAIL>REJECTED_PRESENT>PARTIAL_PRESENT>ALL_PASS computed_from=AGGREGATE_PARTITION
MISSING=3 (no record: not a FAIL and not evidence; named, never silently skipped)
GATE_VERDICT=FAIL  (aggregate)
BATCH_EXIT_RULE=0 iff (GATE_VERDICT==ALL_PASS and own AST clean and both predecessor pins yes and INPUT_MD5_STABLE=yes) -> 1
```

### 6.4 `gate_one` — the ONE approved spawn

`gate_one(path, archive=…, dry_run=…)` builds
`['lean', '-M1536', '-DwarningAsError=true', <rel path>]`, prints it, and (unless
`--gate-dry-run`) runs it **once** and writes a log; it computes **no verdict**. The AST audit
attributes every `subprocess.*` call to its enclosing function:

```
AST_AUDIT_ALLOWED subprocess_run_call_sites=1 approved_in=['gate_one'] unapproved=0 os.system=0 eval=0 exec=0 compile=0 imports_of_spawn_modules=1 other=0 (exactly ONE approved spawn, inside gate_one; everything else must be 0)
AST_AUDIT_SITES=[('gate_one', 2400, 'subprocess.run')]
AST_AUDIT_OK=yes
```

Four synthetic (in-memory, never written, never executed) sources prove the audit **refuses**
as well as allows: a second spawn outside `gate_one`, an `os.system`, a `compile()`.

```
$ python3 scripts/gate_round41.py --gate scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean --gate-dry-run
GATE_ONE source=… md5=3eaa010183a9144d4d5099ce535e71a7 argv=['lean', '-M1536', '-DwarningAsError=true', '…A318CutFreeTenCollapseRange.lean'] cwd=/root/langtonsant LEAN_PATH=inherited from the environment log=not written (no --gate-archive)
GATE_ONE_DRY_RUN=yes spawned=0 (nothing was executed: the argv above is what WOULD run, and it is the only spawn this file can make)
```

### 6.5 `--modules ""` is refused

```
ROUND=41 MODE=batch ARCHIVE=research/gate-logs-2026-12-10-round41
MODULES_SELECTION=EMPTY modules=0 (--modules was given and named no module; this tool will NOT substitute the manifest -- a silently different selection is exactly how a Sigma over three modules gets read as a Sigma over the archive)
AGGREGATE_PARTITION=NOT_PRINTED (nothing was measured, so there is no partition to print and no verdict to read)
GATE_VERDICT=NONE (an empty record set is not a PASS and not a FAIL: it is an empty record set)
BATCH_EXIT_RULE=2 iff MODULES_SELECTION=EMPTY -> 2
```

---

## 7. Self-test output, verbatim (`--selftest`, exit 0)

```
TIER: EVIDENCE -- every line above/below measures bytes on disk (compile log, declaration record, .lean source). It is never a theorem and no measurement here upgrades evidence to a theorem.
TIER: TOOLING -- an audit tool for gate RECORDS; it derives no mathematical theorem.
SCOPE: this tool compiles nothing and claims no theorem is true -- it reads bytes (a log, a .lean source, an archive listing) and prints what they measure; PASS is a statement about a gate RECORD, never a proof.
ROUND=41 MODE=selftest
AST_AUDIT tool=scripts/gate_round41.py md5=e7b2530235c0d53ed794978313da4458 lines=3944 bytes=190157
AST_AUDIT_ALLOWED subprocess_run_call_sites=1 approved_in=['gate_one'] unapproved=0 os.system=0 eval=0 exec=0 compile=0 imports_of_spawn_modules=1 other=0 (exactly ONE approved spawn, inside gate_one; everything else must be 0)
AST_AUDIT_SITES=[('gate_one', 2403, 'subprocess.run')]
AST_AUDIT_WC wc_literal_nodes=2 wc_spawns=0 (the line ruler is byte arithmetic: n_lines counts 0x0A bytes; no `wc -l` subprocess exists)
AST_AUDIT_OK=yes (a build, a Lean invocation or a dynamic call cannot hide in this file: every spawn is attributed to its enclosing function and printed above)
PREDECESSOR tool=scripts/gate_round40.py md5=3b83e06a2aa818b10077ac593a90ee52 lines=2961 bytes=139842 PIN=yes (hashed, never imported and never executed)
PREDECESSOR tool=scripts/gate_round39.py md5=6bd9458866e93e47168cbdd1991c5e68 lines=1995 bytes=90426 PIN=yes (hashed, never imported and never executed)
PREDECESSOR_CHAIN_PINNED=yes (a moved ancestor means the engine named in the header is not the engine on disk)
INPUT_PIN ok=10 drifted=1 absent=0 total=11 (a DRIFTED input is a fact about the ARCHIVE, printed here and named on every control it invalidates; it is never folded into a verdict)
INPUT_PIN_DRIFTED key=a314_log path=research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e pinned=523936c234a8bc763bfcf161fac5b55b
SELFTEST_FIXTURES=tempdir (the path is deliberately not printed: a byte-identical second run must not see one)
SELFTEST_CASE_LIST_BEGIN
case=pos_ci105_three_class_counts                         kind=POS PASS expected=4/3/1/0 got=4/3/1/0
case=pos_ci105_declared_obligation_names                  kind=POS PASS expected=ci105_no_drift_open_obligation;ci105_q8_full_linear_excess_open_obligation;ci105_step_open_obligation got=ci105_no_drift_open_obligation;ci105_q8_full_linear_excess_open_obligation;ci105_step_open_obligation
case=pos_ci105_band0holds_is_a_predicate                  kind=POS PASS expected=PREDICATE got=PREDICATE
case=pos_ci105_verdict_is_pass                            kind=POS PASS expected=PASS got=PASS
case=pos_round39_false_positive_vs_round40_degrade        kind=POS PASS expected=4/0 got=4/0
case=pos_r149_three_class_counts                          kind=POS PASS expected=1/1/0/0 got=1/1/0/0
case=pos_r149_verdict_is_pass                             kind=POS PASS expected=PASS got=PASS
case=pos_a314_three_class_counts                          kind=POS PASS expected=2/1/1/1 got=2/1/1/1
case=pos_a314_asserted_obligation_name                    kind=POS PASS expected=a314_honesty_boundary got=a314_honesty_boundary
case=pos_a314_self_comment_contradicted                   kind=POS PASS expected=CONTRADICTED got=CONTRADICTED
case=pos_a314_log_memcap_counts                           kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_a314_log_sorryax_rows                            kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_a314_log_printed_rows                            kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_a314_log_wrapped_rows                            kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_a314_log_le_rfl                                  kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_a314_source_repaired_to_nat_le_refl              kind=POS PASS expected=0/1 got=0/1
case=pos_a314_verdict_is_kernel_oom                       kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_a314_source_clean_log_dirty                      kind=POS SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=pos_ghost_row_is_a_defect_path                       kind=POS PASS expected=s40_ghost got=s40_ghost
case=pos_fixture_three_class_counts                       kind=POS PASS expected=2/1/1/0 got=2/1/1/0
case=pos_fixture_declared_obligation_never_degrades       kind=POS PASS expected=PASS got=PASS
case=pos_unused_predicate_is_partial                      kind=POS PASS expected=PASS_PARTIAL got=PASS_PARTIAL
case=pos_undeclared_obligation_is_partial                 kind=POS PASS expected=PASS_PARTIAL got=PASS_PARTIAL
case=pos_asserted_obligation_is_a_defect                  kind=POS PASS expected=PASS_PARTIAL got=PASS_PARTIAL
case=pos_asserted_obligation_is_named                     kind=POS PASS expected=s40_open got=s40_open
case=pos_parameterised_assertion_is_not_an_obligation     kind=POS PASS expected=0 got=0
case=pos_def_row_split                                    kind=POS PASS expected=def-Prop=1 def-other=1 got=def-Prop=1 def-other=1
case=pos_def_prop_row_is_not_an_axiom_free_theorem        kind=POS PASS expected=3/1 got=3/1
case=pos_decomment_scan                                   kind=POS PASS expected=0/0/4/3 got=0/0/4/3
case=pos_le_rfl_in_code                                   kind=POS PASS expected=1/0 got=1/0
case=pos_le_rfl_replacement_is_nat_le_refl                kind=POS PASS expected=0/1 got=0/1
case=pos_lerfl_in_source_with_clean_log_is_a_defect       kind=POS PASS expected=1 got=1
case=pos_memcap_class_and_counts                          kind=POS PASS expected=kernel-oom/3/2/0/none got=kernel-oom/3/2/0/none
case=pos_mixed_memcap_counts                              kind=POS PASS expected=kernel-oom/4/2/2/1 got=kernel-oom/4/2/2/1
case=pos_tagged_error_line_is_counted                     kind=POS PASS expected=1 got=1
case=pos_typeerror_class_and_counts                       kind=POS PASS expected=type-error/2/0/2/none got=type-error/2/0/2/none
case=pos_log_sorryax_with_clean_source                    kind=POS PASS expected=FAIL/1/0 got=FAIL/1/0
case=pos_aggregate_partition                              kind=POS PASS expected=1/0/1/0/1=REJECTED_PRESENT got=1/0/1/0/1=REJECTED_PRESENT
case=pos_fixmove_first_run                                kind=POS PASS expected=1/1/0 got=1/1/0
case=pos_fixmove_bytes_preserved                          kind=POS PASS expected=1caaa5b307113e369f868581130261cc got=1caaa5b307113e369f868581130261cc
case=pos_fixmove_refuses_a_young_file                     kind=POS PASS expected=REFUSED/0 got=REFUSED/0
case=pos_numeral_lines_are_not_rows                       kind=POS PASS expected=2/5 got=2/5
case=pos_duplicate_rows_are_counted_separately            kind=POS PASS expected=3/3 got=3/3
case=pos_r148_defrow_metric                               kind=POS PASS expected=26/23/3/2/18/15 got=26/23/3/2/18/15
case=pos_r148_defrow_names                                kind=POS PASS expected=r148_blank_dominates;r148_cross_word_global_open|r148_threshold_def got=r148_blank_dominates;r148_cross_word_global_open|r148_threshold_def
case=pos_casei103_non_row                                 kind=POS PASS expected=56/3/10|10|20 got=56/3/10|10|20
case=pos_a310_doc_vs_name                                 kind=POS PASS expected=CONFUSABLE/11/12/1 got=CONFUSABLE/11/12/1
case=pos_a310_defrow                                      kind=POS PASS expected=134/134/0 got=134/134/0
case=pos_parameterised_def_prop_s102                      kind=POS PASS expected=PREDICATE:s102_decides got=PREDICATE:s102_decides
case=pos_parameterised_def_prop_botflux                   kind=POS PASS expected=PREDICATE_UNUSED:BotFluxOccupied got=PREDICATE_UNUSED:BotFluxOccupied
case=pos_naive_ruler_misses_both                          kind=POS PASS expected=missed_both got=missed_both
case=pos_ruler_rejects_non_Prop_result_types              kind=POS PASS expected=none got=none
case=neg_ci105_band0holds_is_not_declared_obligation      kind=NEG PASS expected=!=DECLARED_OBLIGATION got=PREDICATE
case=neg_ci105_is_not_partial                             kind=NEG PASS expected=!=PASS_PARTIAL got=PASS
case=neg_r149_is_not_partial                              kind=NEG PASS expected=!=PASS_PARTIAL got=PASS
case=neg_a314_verdict_is_not_fail                         kind=NEG SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=neg_memcap_count_is_not_error_count                  kind=NEG SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=neg_memcap_is_not_a_type_error                       kind=NEG SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=neg_type_error_is_not_kernel_oom                     kind=NEG PASS expected=!=kernel-oom got=type-error
case=neg_fixture_declared_obligation_is_not_partial       kind=NEG PASS expected=!=PASS_PARTIAL got=PASS
case=neg_unused_predicate_is_not_pass                     kind=NEG PASS expected=!=PASS got=PASS_PARTIAL
case=neg_undeclared_obligation_is_not_pass                kind=NEG PASS expected=!=PASS got=PASS_PARTIAL
case=neg_undeclared_obligation_is_not_declared            kind=NEG PASS expected=!=DECLARED_OBLIGATION got=UNDECLARED_OBLIGATION
case=neg_asserted_obligation_is_not_pass                  kind=NEG PASS expected=!=PASS got=PASS_PARTIAL
case=neg_le_rfl_in_a_docstring_is_not_code                kind=NEG PASS expected=!=2 got=0
case=neg_le_rfl_in_a_longer_name_is_not_a_hit             kind=NEG PASS expected=!=1 got=0
case=neg_comment_sorry_is_not_code                        kind=NEG PASS expected=!=2 got=0
case=neg_clean_log_is_not_fail                            kind=NEG PASS expected=!=FAIL got=PASS
case=neg_leaky_source_is_not_pass                         kind=NEG PASS expected=!=PASS got=REJECTED_SOURCE_SORRY
case=neg_memcap_is_not_a_theorem_failure                  kind=NEG PASS expected=!=FAIL got=REJECTED_BY_MEMORY
case=neg_absent_record_is_not_pass                        kind=NEG PASS expected=!=PASS got=MISSING
case=neg_def_prop_row_is_not_in_theorem_rows              kind=NEG PASS expected=!=yes got=no
case=neg_sigma_does_not_count_def_rows_as_theorems        kind=NEG PASS expected=!=3 got=1
case=neg_fixmove_second_run_moves_nothing                 kind=NEG PASS expected=!=1 got=0
case=neg_r148_zero_theorems_is_not_sixteen                kind=NEG PASS expected=!=16 got=15
case=neg_casei103_line_count_is_not_printed               kind=NEG PASS expected=!=59 got=56
case=neg_a310_docstring_does_not_agree                    kind=NEG PASS expected=!=agree got=disagree
case=neg_no_wc_spawn                                      kind=NEG PASS expected=!=1 got=0
case=neg_no_compile_call                                  kind=NEG PASS expected=!=1 got=0
case=neg_ghost_row_is_not_pass                            kind=NEG PASS expected=!=PASS got=PASS_PARTIAL
case=neg_a314_log_is_not_clean                            kind=NEG SKIPPED reason=INPUT_DRIFT research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e != pinned 523936c234a8bc763bfcf161fac5b55b (the archive or the source moved: this control is NAMED and excluded, never silently passed)
case=neg_artifact_mutation_detected                       kind=NEG PASS expected=!=2 got=1
case=pos_sigma_scope_prints_excluded_modules              kind=POS PASS expected=[S41Asserted:REJECTED_BY_MEMORY]:subset got=[S41Asserted:REJECTED_BY_MEMORY]:subset
case=pos_sigma_excluded_carry_is_the_a314_defect          kind=POS PASS expected=0/1/2 got=0/1/2
case=pos_sigma_real_a314_defect_outside_sigma             kind=POS SKIPPED reason=True
case=pos_sigma_scope_is_archive_when_nothing_excluded     kind=POS PASS expected=archive/[]/48/0 got=archive/[]/48/0
case=pos_sigma_r41_zero_axiom_split                       kind=POS PASS expected=5/3/2 got=5/3/2
case=pos_pass_shape_is_p_plus_n                           kind=POS PASS expected=82/82 got=82/82
case=pos_round30_artifact_reproduced                      kind=POS PASS expected=50/44->94/94 got=50/44->94/94
case=pos_r151_def_prop_nullary_vs_parameterised           kind=POS PASS expected=2/0 got=2/0
case=pos_r151_def_prop_printed_in_axiom_block             kind=POS PASS expected=2/[14, 15] got=2/[14, 15]
case=pos_r151_axiom_block_row_split                       kind=POS PASS expected=15/13/2/0/0/2 got=15/13/2/0/0/2
case=pos_r151_zero_axiom_rows_vs_theorems                 kind=POS PASS expected=3/1 got=3/1
case=pos_a318_def_prop_is_unprinted_and_named             kind=POS PASS expected=0/['a318_cutFree10_L16_first_cell'] got=0/['a318_cutFree10_L16_first_cell']
case=pos_bp154_has_no_def_prop                            kind=POS PASS expected=0/0 got=0/0
case=pos_unprinted_is_print_coverage_not_def_prop         kind=POS PASS expected=0/1 got=0/1
case=pos_r41_three_verdicts                               kind=POS PASS expected=PASS;PASS;PASS got=PASS;PASS;PASS
case=pos_log_shadow_pair_is_named                         kind=POS PASS expected=TIER/[ got=TIER/[
case=pos_log_shadow_chosen_is_the_success_record          kind=POS PASS expected=13 got=13
case=pos_archive_fallback_is_named                        kind=POS PASS expected=FALLBACK_NAMED|r41_A318CutFreeTenCollapseRange.lean.log got=FALLBACK_NAMED|r41_A318CutFreeTenCollapseRange.lean.log
case=pos_ast_single_approved_spawn                        kind=POS PASS expected=1/0/yes got=1/0/yes
case=pos_ast_synthetic_gate_one_is_approved               kind=POS PASS expected=gate_one/yes got=gate_one/yes
case=pos_r151_obligation_mention_is_not_an_assertion      kind=POS PASS expected=1/0 got=1/0
case=pos_a314_exact_statement_is_still_an_assertion       kind=POS PASS expected=asserted/a314_honesty_boundary got=asserted/a314_honesty_boundary
case=pos_iff_statement_is_not_an_assertion                kind=POS PASS expected=PASS/0 got=PASS/0
case=pos_conjunct_statement_is_an_assertion               kind=POS PASS expected=PASS_PARTIAL/1 got=PASS_PARTIAL/1
case=pos_round147_memcap_record                           kind=POS PASS expected=kernel-oom/101/100/0/1 got=kernel-oom/101/100/0/1
case=pos_input_pins_measured                              kind=POS PASS expected=10/11/1 got=10/11/1
case=pos_a314_round39_record_was_replaced                 kind=POS PASS expected=05d3fe74a9d624826252992cbec9af2e|drift=yes got=05d3fe74a9d624826252992cbec9af2e|drift=yes
case=pos_a314_record_is_now_the_r41_success_log           kind=POS PASS expected=identical got=identical
case=neg_sigma_excluded_assertion_is_not_in_the_total     kind=NEG PASS expected=!=1 got=0
case=neg_sigma_scope_is_not_archive_for_that_pair         kind=NEG PASS expected=!=archive got=subset
case=neg_pass_shape_is_not_the_round30_string             kind=NEG PASS expected=!=50/44 got=94/94
case=neg_pass_numerator_is_not_the_positive_count         kind=NEG PASS expected=!=50 got=94
case=neg_r151_def_prop_rows_are_not_theorems              kind=NEG PASS expected=!=15 got=13
case=neg_a318_def_prop_is_not_printed                     kind=NEG PASS expected=!=1 got=0
case=neg_shadow_failed_record_is_not_the_chosen_one       kind=NEG PASS expected=!=r41_A317CutFreeEightThirteenSymbolic.log got=r41_A317CutFreeEightThirteenSymbolic.lean.log
case=neg_strict_lookup_is_not_pass                        kind=NEG PASS expected=!=PASS got=MISSING
case=neg_ast_synthetic_second_spawn_is_not_ok             kind=NEG PASS expected=!=yes got=no
case=neg_ast_synthetic_os_system_is_not_ok                kind=NEG PASS expected=!=yes got=no
case=neg_ast_synthetic_compile_is_not_ok                  kind=NEG PASS expected=!=yes got=no
case=neg_sigma_excluded_obligation_is_not_an_assertion    kind=NEG PASS expected=!=yes got=no
case=neg_r151_mention_is_not_an_assertion                 kind=NEG PASS expected=!=1 got=0
case=neg_iff_statement_is_not_an_assertion                kind=NEG PASS expected=!=1 got=0
case=neg_memcap_record_is_not_clean                       kind=NEG PASS expected=!=clean got=kernel-oom
case=neg_drifted_input_is_not_ok                          kind=NEG PASS expected=!=ok got=DRIFTED
SELFTEST_CASE_LIST_END
SELFTEST_PASS=114/114
SELFTEST_PASS_NUMERATOR=114 (= positive=72 + negative=42)
SELFTEST_PASS_DENOMINATOR=114 (= P=72 + N=42)
positive=72/72
negative=42/42
SELFTEST_PASS_SHAPE_OK=yes numerator==positive+negative=yes denominator==P+N=yes numerator!=positive_count=yes P!=N=yes (round 30 concatenated the two totals into `72/42`, which reads as a failure rate; the string above is `114/114`)
SELFTEST_ROUND30_SHAPE=72/42 (the WRONG shape of THIS run: numerator = positive passes, denominator = NEGATIVE count -- printed only so a reader can see it is a DIFFERENT string from SELFTEST_PASS=114/114; P!=N here, so the two cannot be confused)
SELFTEST_DENOM_IS_P_PLUS_N=yes P=72 N=42 DENOM=114
SELFTEST_CASES=114 POSITIVE=72 NEGATIVE=42 SKIPPED=12 DISTINCT_NAMES=114 P_NE_N=yes
SELFTEST_SKIPPED_NAMES=['pos_a314_log_memcap_counts', 'pos_a314_log_sorryax_rows', 'pos_a314_log_printed_rows', 'pos_a314_log_wrapped_rows', 'pos_a314_log_le_rfl', 'pos_a314_verdict_is_kernel_oom', 'pos_a314_source_clean_log_dirty', 'neg_a314_verdict_is_not_fail', 'neg_memcap_count_is_not_error_count', 'neg_memcap_is_not_a_type_error', 'neg_a314_log_is_not_clean', 'pos_sigma_real_a314_defect_outside_sigma'] (the input was ABSENT or its bytes MOVED since the control was written: the control is NAMED with its reason and excluded from the denominator, never silently passed and never silently counted)
ARTIFACT_CHECK literal_expectation_cases=113/114 exempt=['neg_artifact_mutation_detected'] (every expectation is a literal written into this file from bytes read before the control was written; the mutation probe's expectation is the UNMUTATED audit of the same record and it is counted in the denominator)
ARTIFACT_FLIP case=declaration_kind_def_to_theorem  changes=source-decl-kind   before=1    after=2    flipped=yes
ARTIFACT_FLIP case=axiom_set_made_nonempty          changes=log-axiom-set      before=2    after=1    flipped=yes
ARTIFACT_FLIP_CONTROLS=2/2 (each changes the COUNTED OBJECT -- a declaration's kind, a log axiom set -- never a label)
SELFTEST_DETERMINISM same_record_audited_twice_equal=yes
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST_ENCODES_ARTIFACT_BY_CONSTRUCTION=0 (no expectation in this file is produced by calling the function under test for its own answer; the one exemption is named above and counted)
SELFTEST_THREE_CLASS=DECLARED_OBLIGATION|UNDECLARED_OBLIGATION|PREDICATE(+PREDICATE_UNUSED) covered_by_controls=yes
SELFTEST_ROUND41_FIXES SIGMA_SCOPE=pos_sigma_scope_prints_excluded_modules,pos_sigma_excluded_carry_is_the_a314_defect,neg_sigma_excluded_assertion_is_not_in_the_total PASS_SHAPE=pos_pass_shape_is_p_plus_n,pos_round30_artifact_reproduced,neg_pass_shape_is_not_the_round30_string DEFPROP_PRINT=pos_r151_def_prop_printed_in_axiom_block,pos_r151_axiom_block_row_split,pos_a318_def_prop_is_unprinted_and_named,neg_r151_def_prop_rows_are_not_theorems all_named_controls_exist=yes
SELFTEST=OK
```

---

## 8. Real run output, verbatim (`--modules … --archive /tmp/gate41`, exit 0)

```
TIER: EVIDENCE -- every line above/below measures bytes on disk (compile log, declaration record, .lean source). It is never a theorem and no measurement here upgrades evidence to a theorem.
TIER: TOOLING -- an audit tool for gate RECORDS; it derives no mathematical theorem.
SCOPE: this tool compiles nothing and claims no theorem is true -- it reads bytes (a log, a .lean source, an archive listing) and prints what they measure; PASS is a statement about a gate RECORD, never a proof.
ROUND=41 MODE=batch ARCHIVE=/tmp/gate41 modules=3
ARCHIVE_ARG=/tmp/gate41 exists=no fallback=on modules=3
ARCHIVE_ARG_EXISTS=no (the directory the caller named does not exist; every record found elsewhere is NAMED with RECORD_ARCHIVE_FALLBACK, and `--no-archive-fallback` turns this batch into MISSING records -- never into a PASS)
MODULE A318CutFreeTenCollapseRange
  RECORD log=research/gate-logs-2026-12-10-round41/r41_A318CutFreeTenCollapseRange.lean.log lookup=FALLBACK_NAMED src=scratch-codex/persist-a-width/A318CutFreeTenCollapseRange.lean
  ROW_AUDIT module=A318CutFreeTenCollapseRange printed=19 = 17 `depends on axioms: [...]` + 2 `does not depend on any axioms` zero=2 distinct=19 dup=0 non_row=0 prose=0 row_starts=19 log_lines=19 log_bytes=1626 log_md5=06ad81dc5d975915453ae1a580023734
  PROVENANCE row_label=UNDECLARED readme_state=NOT_NAMED readme_line=None readme_heading_label=none readme_file=LEAD_RECHECK.md quote='' (a label in a text file, never a byte measurement)
  ROW_AUDIT_CHOICE rows=0 of 19 (measured from the log; `Classical.choice` is an ALLOWED axiom)
  ROW_AUDIT_SORRYAX rows=0 word_hits=0 (LOG bytes only)
  MEMCAP_AUDIT class=clean kernel_oom_markers=0 error_lines=0 plain_error_lines=0 tagged_error_lines=0 maxerrors_lines=0 exit=none distinct_from_type_error=n/a
  MEMCAP_RULE a `(kernel) excessive memory consumption detected` line means the kernel refused to check: a RESOURCE excursion, not a failed proof and not a zero to sum. Counted on its own axis, never added to plain_error_lines=0.
  MEMCAP_SUM memcap+plain+maxerrors=0+0+0=0 error_lines=0 sums=yes (the three fields partition the diagnostic lines: nothing is double counted and nothing is dropped)
  DEFROW prints=19 distinct=19 theorem-rows=19 def-rows=0 (def-Prop-rows-printed=0 + def-other-rows=0) abbrev-rows=0 unmatched=0 ambiguous=0
  DEFROW_ZERO_AXIOM zero-axiom-rows=2 zero-axiom-theorems=2 def-Prop-rows-in-zero=0 def-other-rows-in-zero=0 abbrev-rows-in-zero=0 unmatched-in-zero=0 excluded-from-theorem-count=0
  DEFROW_RULE printed-def-is-not-an-axiom-free-theorem=ENFORCED excluded=0 (a `def` prints 'does not depend on any axioms' because it has no proof, not because it has no axioms)
  DEF_PROP_CLASS nullary=1 parameterised=0 (a PARAMETERISED `def f (x : T) : Prop` is a PREDICATE, not an obligation: it is counted apart and never enters the obligation count)
  PARAMETERISED_DEF_PROP n=0 names=[] excluded_from_obligation_count=yes
  DEF_PROP_PRINT_AUDIT printed_in_axiom_block=0 names=[] log_lines=[] unprinted=1 names=['a318_cutFree10_L16_first_cell'] zero_rows_in_block=0 rule=OK
  AXIOM_BLOCK_ROW_SPLIT printed_rows=19 theorem_rows=19 def_prop_rows=0 def_other_rows=0 abbrev_rows=0 unmatched_rows=0 grep_wc_l_overcounts_by=0 (only theorem_rows are theorems: `grep -c "does not depend" | wc -l` counts definitions too)
  PRINT_COVERAGE targets=19 printed=19 UNPRINTED=0 missing=[] (targets minus printed: a `#print axioms X` the source asks for that produced no row.  This is the ONLY field named UNPRINTED -- a `def : Prop` with no axiom row is counted in DEF_PROP_PRINT_AUDIT instead)
  SOURCE md5=3eaa010183a9144d4d5099ce535e71a7 lines=353 bytes=18423 theorems=19 defs=1 abbrevs=0 print_targets=19
  SOURCE_SORRY in_code=0 admit_in_code=0 raw_hits=1 (comments and string literals BLANKED before the scan)
  PROP3 total=1 declared-obligation=1 undeclared-obligation=0 predicate-used=0 predicate-unused=0 asserted=0 mentioned=0 degrades=0
  PROP3_NAMES DECLARED_OBLIGATION=['a318_cutFree10_L16_first_cell'] UNDECLARED_OBLIGATION=[] PREDICATE=[] PREDICATE_UNUSED=[] OBLIGATION_ASSERTED=[] OBLIGATION_MENTIONED=[]
  PROP3_RULE (a) nullary+docstring OPEN/obligation => DECLARED_OBLIGATION, NEVER degrades; (b) printed-name-with-no-declaration or an ASSERTED obligation => DEFECT PATH, verdict <= PASS_PARTIAL; (c) parameterised `def : Prop` => PREDICATE, excluded from the partial class unless no theorem uses it
  LERFL_AUDIT code_hits=0 raw_hits=0 doc_only=no nat_le_refl_hits=0 code_lines=[] replacement=Nat.le_refl
  FLAG RECORD_ARCHIVE_FALLBACK requested=/tmp/gate41 used=research/gate-logs-2026-12-10-round41 (the --archive argument did not hold this record and the fallback is NAMED; `--no-archive-fallback` makes it MISSING instead)
  FLAG UNPRINTED_DEF_PROP=['a318_cutFree10_L16_first_cell'] (round 39 degraded every name here; round 40 split them into the three classes; round 41 names which of them were PRINTED into the axiom block in DEF_PROP_PRINT_AUDIT -- and only the unadvertised ones may still degrade)'
  FLAG DECLARED_OBLIGATION_UNPRINTED=a318_cutFree10_L16_first_cell (docstring declares OPEN: an advertised obligation, verdict unchanged)
  LADDER memcap=0 error_lines=0 plain_errors=0 sorryax_rows=0 printed=19 src_sorry=0 forbidden=0 axiom_decls=0 defects=0 soft=0 => PASS
  MODULE_VERDICT A318CutFreeTenCollapseRange = PASS
MODULE Round151CorridorElevenStepLaw
  RECORD log=research/gate-logs-2026-12-10-round41/r41_Round151CorridorElevenStepLaw.lean.log lookup=FALLBACK_NAMED src=scratch-codex/persist-c/Round151CorridorElevenStepLaw.lean
  ROW_AUDIT module=Round151CorridorElevenStepLaw printed=15 = 12 `depends on axioms: [...]` + 3 `does not depend on any axioms` zero=3 distinct=15 dup=0 non_row=0 prose=0 row_starts=15 log_lines=15 log_bytes=1403 log_md5=c409063b263b8fcb61315c62b752ee54
  PROVENANCE row_label=UNDECLARED readme_state=NOT_NAMED readme_line=None readme_heading_label=none readme_file=LEAD_RECHECK.md quote='' (a label in a text file, never a byte measurement)
  ROW_AUDIT_CHOICE rows=4 of 15 (measured from the log; `Classical.choice` is an ALLOWED axiom)
  ROW_AUDIT_SORRYAX rows=0 word_hits=0 (LOG bytes only)
  MEMCAP_AUDIT class=clean kernel_oom_markers=0 error_lines=0 plain_error_lines=0 tagged_error_lines=0 maxerrors_lines=0 exit=none distinct_from_type_error=n/a
  MEMCAP_RULE a `(kernel) excessive memory consumption detected` line means the kernel refused to check: a RESOURCE excursion, not a failed proof and not a zero to sum. Counted on its own axis, never added to plain_error_lines=0.
  MEMCAP_SUM memcap+plain+maxerrors=0+0+0=0 error_lines=0 sums=yes (the three fields partition the diagnostic lines: nothing is double counted and nothing is dropped)
  DEFROW prints=15 distinct=15 theorem-rows=13 def-rows=2 (def-Prop-rows-printed=2 + def-other-rows=0) abbrev-rows=0 unmatched=0 ambiguous=0
  DEFROW_ZERO_AXIOM zero-axiom-rows=3 zero-axiom-theorems=1 def-Prop-rows-in-zero=2 def-other-rows-in-zero=0 abbrev-rows-in-zero=0 unmatched-in-zero=0 excluded-from-theorem-count=2
  DEFROW_NAMES def-Prop=['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] def-other=[] fake-body-printed=[]
  DEFROW_RULE printed-def-is-not-an-axiom-free-theorem=ENFORCED excluded=2 (a `def` prints 'does not depend on any axioms' because it has no proof, not because it has no axioms)
  DEF_PROP_CLASS nullary=2 parameterised=0 (a PARAMETERISED `def f (x : T) : Prop` is a PREDICATE, not an obligation: it is counted apart and never enters the obligation count)
  PARAMETERISED_DEF_PROP n=0 names=[] excluded_from_obligation_count=yes
  DEF_PROP_PRINT_AUDIT printed_in_axiom_block=2 names=['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] log_lines=[14, 15] unprinted=0 names=[] zero_rows_in_block=2 rule=VIOLATION
  AXIOM_BLOCK_ROW_SPLIT printed_rows=15 theorem_rows=13 def_prop_rows=2 def_other_rows=0 abbrev_rows=0 unmatched_rows=0 grep_wc_l_overcounts_by=2 (only theorem_rows are theorems: `grep -c "does not depend" | wc -l` counts definitions too)
  PRINT_COVERAGE targets=15 printed=15 UNPRINTED=0 missing=[] (targets minus printed: a `#print axioms X` the source asks for that produced no row.  This is the ONLY field named UNPRINTED -- a `def : Prop` with no axiom row is counted in DEF_PROP_PRINT_AUDIT instead)
  SOURCE md5=7d4ee5d677f0edc09a5bce8b3d539410 lines=387 bytes=19045 theorems=13 defs=2 abbrevs=0 print_targets=15
  SOURCE_SORRY in_code=0 admit_in_code=0 raw_hits=1 (comments and string literals BLANKED before the scan)
  PROP3 total=2 declared-obligation=2 undeclared-obligation=0 predicate-used=0 predicate-unused=0 asserted=0 mentioned=1 degrades=0
  PROP3_NAMES DECLARED_OBLIGATION=['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] UNDECLARED_OBLIGATION=[] PREDICATE=[] PREDICATE_UNUSED=[] OBLIGATION_ASSERTED=[] OBLIGATION_MENTIONED=['r151_N11_step_obstruction_firstEdge']
  PROP3_RULE (a) nullary+docstring OPEN/obligation => DECLARED_OBLIGATION, NEVER degrades; (b) printed-name-with-no-declaration or an ASSERTED obligation => DEFECT PATH, verdict <= PASS_PARTIAL; (c) parameterised `def : Prop` => PREDICATE, excluded from the partial class unless no theorem uses it
  LERFL_AUDIT code_hits=0 raw_hits=0 doc_only=no nat_le_refl_hits=0 code_lines=[] replacement=Nat.le_refl
  FLAG RECORD_ARCHIVE_FALLBACK requested=/tmp/gate41 used=research/gate-logs-2026-12-10-round41 (the --archive argument did not hold this record and the fallback is NAMED; `--no-archive-fallback` makes it MISSING instead)
  FLAG DEF_PROP_PRINTED_IN_AXIOM_BLOCK=['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] log_lines=[14, 15] (a `def : Prop` row prints 'does not depend on any axioms' exactly like an axiom-free THEOREM; it is a NON-THEOREM row, it is excluded from every theorem total, and it inflates any `grep | wc -l` over the block -- rule=VIOLATION)
  FLAG DECLARED_OBLIGATION_PRINTED=r151_N11_step_obstruction_firstEdge (docstring declares OPEN: an advertised obligation, verdict unchanged)
  FLAG DECLARED_OBLIGATION_PRINTED=r151_rank_one_envelope_unconditional_open (docstring declares OPEN: an advertised obligation, verdict unchanged)
  FLAG OBLIGATION_MENTIONED_NOT_ASSERTED=['r151_N11_step_obstruction_firstEdge'] (the name occurs in a theorem STATEMENT but never as a top-level `∧` conjunct -- e.g. as one side of a `↔`; round 40's ruler read any mention as an assertion and would have degraded this module)
  FLAG DEF_PROP_PRINTED=2 ['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] (an unproved OBLIGATION prints 'does not depend on any axioms' exactly like an axiom-free theorem; EXCLUDED from zero-axiom-theorems, verdict unchanged)
  LADDER memcap=0 error_lines=0 plain_errors=0 sorryax_rows=0 printed=15 src_sorry=0 forbidden=0 axiom_decls=0 defects=0 soft=0 => PASS
  MODULE_VERDICT Round151CorridorElevenStepLaw = PASS
MODULE BP154BallotFirstPassage
  RECORD log=research/gate-logs-2026-12-10-round41/r41_BP154BallotFirstPassage.lean.log lookup=FALLBACK_NAMED src=scratch-codex/persist-bprime/BP154BallotFirstPassage.lean
  ROW_AUDIT module=BP154BallotFirstPassage printed=14 = 14 `depends on axioms: [...]` + 0 `does not depend on any axioms` zero=0 distinct=14 dup=0 non_row=0 prose=0 row_starts=14 log_lines=14 log_bytes=1148 log_md5=2f0cd0d32f1abba6dc7bf13927063339
  PROVENANCE row_label=UNDECLARED readme_state=NOT_NAMED readme_line=None readme_heading_label=none readme_file=LEAD_RECHECK.md quote='' (a label in a text file, never a byte measurement)
  ROW_AUDIT_CHOICE rows=0 of 14 (measured from the log; `Classical.choice` is an ALLOWED axiom)
  ROW_AUDIT_SORRYAX rows=0 word_hits=0 (LOG bytes only)
  MEMCAP_AUDIT class=clean kernel_oom_markers=0 error_lines=0 plain_error_lines=0 tagged_error_lines=0 maxerrors_lines=0 exit=none distinct_from_type_error=n/a
  MEMCAP_RULE a `(kernel) excessive memory consumption detected` line means the kernel refused to check: a RESOURCE excursion, not a failed proof and not a zero to sum. Counted on its own axis, never added to plain_error_lines=0.
  MEMCAP_SUM memcap+plain+maxerrors=0+0+0=0 error_lines=0 sums=yes (the three fields partition the diagnostic lines: nothing is double counted and nothing is dropped)
  DEFROW prints=14 distinct=14 theorem-rows=14 def-rows=0 (def-Prop-rows-printed=0 + def-other-rows=0) abbrev-rows=0 unmatched=0 ambiguous=0
  DEFROW_ZERO_AXIOM zero-axiom-rows=0 zero-axiom-theorems=0 def-Prop-rows-in-zero=0 def-other-rows-in-zero=0 abbrev-rows-in-zero=0 unmatched-in-zero=0 excluded-from-theorem-count=0
  DEFROW_RULE printed-def-is-not-an-axiom-free-theorem=ENFORCED excluded=0 (a `def` prints 'does not depend on any axioms' because it has no proof, not because it has no axioms)
  DEF_PROP_CLASS nullary=0 parameterised=0 (a PARAMETERISED `def f (x : T) : Prop` is a PREDICATE, not an obligation: it is counted apart and never enters the obligation count)
  PARAMETERISED_DEF_PROP n=0 names=[] excluded_from_obligation_count=yes
  DEF_PROP_PRINT_AUDIT printed_in_axiom_block=0 names=[] log_lines=[] unprinted=0 names=[] zero_rows_in_block=0 rule=OK
  AXIOM_BLOCK_ROW_SPLIT printed_rows=14 theorem_rows=14 def_prop_rows=0 def_other_rows=0 abbrev_rows=0 unmatched_rows=0 grep_wc_l_overcounts_by=0 (only theorem_rows are theorems: `grep -c "does not depend" | wc -l` counts definitions too)
  PRINT_COVERAGE targets=14 printed=14 UNPRINTED=0 missing=[] (targets minus printed: a `#print axioms X` the source asks for that produced no row.  This is the ONLY field named UNPRINTED -- a `def : Prop` with no axiom row is counted in DEF_PROP_PRINT_AUDIT instead)
  SOURCE md5=e62ceb044d6d26f11b10926306d00901 lines=411 bytes=17400 theorems=14 defs=3 abbrevs=0 print_targets=14
  SOURCE_SORRY in_code=0 admit_in_code=0 raw_hits=1 (comments and string literals BLANKED before the scan)
  PROP3 total=0 declared-obligation=0 undeclared-obligation=0 predicate-used=0 predicate-unused=0 asserted=0 mentioned=0 degrades=0
  PROP3_NAMES DECLARED_OBLIGATION=[] UNDECLARED_OBLIGATION=[] PREDICATE=[] PREDICATE_UNUSED=[] OBLIGATION_ASSERTED=[] OBLIGATION_MENTIONED=[]
  PROP3_RULE (a) nullary+docstring OPEN/obligation => DECLARED_OBLIGATION, NEVER degrades; (b) printed-name-with-no-declaration or an ASSERTED obligation => DEFECT PATH, verdict <= PASS_PARTIAL; (c) parameterised `def : Prop` => PREDICATE, excluded from the partial class unless no theorem uses it
  LERFL_AUDIT code_hits=0 raw_hits=0 doc_only=no nat_le_refl_hits=0 code_lines=[] replacement=Nat.le_refl
  FLAG RECORD_ARCHIVE_FALLBACK requested=/tmp/gate41 used=research/gate-logs-2026-12-10-round41 (the --archive argument did not hold this record and the fallback is NAMED; `--no-archive-fallback` makes it MISSING instead)
  LADDER memcap=0 error_lines=0 plain_errors=0 sorryax_rows=0 printed=14 src_sorry=0 forbidden=0 axiom_decls=0 defects=0 soft=0 => PASS
  MODULE_VERDICT BP154BallotFirstPassage = PASS
AGGREGATE_PARTITION all_pass=3 partial=0 rejected=0 failed=0 missing=0 (modules=3 present=3)
AGGREGATE_FOUR_NAMES=ALL_PASS|PARTIAL_PRESENT|REJECTED_PRESENT|FAIL severity=FAIL>REJECTED_PRESENT>PARTIAL_PRESENT>ALL_PASS computed_from=AGGREGATE_PARTITION
GATE_VERDICT=ALL_PASS  (aggregate)
AGGREGATE_WART_CHECK worst_per_module_verdict_is_not_FAIL=yes (the round-29 defect: a batch whose worst module is PASS_PARTIAL must not print FAIL)
SIGMA_SCOPE=ARCHIVE included=3 excluded=0 archive_modules=3 sigma_covers=3/3 (scope=archive means the Sigma is the WHOLE record set; scope=subset means it is NOT and the excluded modules are named below and never in the totals)
SIGMA_SCOPE_RULE a Sigma over a SUBSET may never be read as a Sigma over the archive: every Sigma line below repeats excluded_modules=[]
SIGMA_INCLUDED_MODULES=['A318CutFreeTenCollapseRange', 'Round151CorridorElevenStepLaw', 'BP154BallotFirstPassage']
SIGMA_EXCLUDED_MODULES=[] reasons=[]
SIGMA_EXCLUDED_CARRY printed-rows=0 obligation-asserted=0 defects=0 soft=0 modules=0 (these numbers are OUTSIDE the Sigma below and are printed here so an excluded defect cannot be read as a zero)
PROP3_SIGMA declared-obligation=3 undeclared-obligation=0 predicate-used=0 predicate-unused=0 obligation-asserted=0 scope=archive excluded_modules=[] (the three-class totals over the modules named in SIGMA_INCLUDED_MODULES; only the undeclared/unused ones may degrade a verdict)
SIGMA_TOTALS printed=48 theorem-rows=46 def-rows=2 def-Prop-rows=2 zero-axiom-rows=5 AXIOM-FREE-THEOREMS=3 choice-rows=4 scope=archive excluded_modules=[]
SIGMA_DEFROW_RULE zero-axiom-rows 5 = 3 theorems + 2 def rows; a SIGMA that printed 5 axiom-free theorems would be counting definitions and unproved obligations as proofs
PRINT_COVERAGE_TOTAL modules_measured=3 targets=48 printed=48 UNPRINTED=0 (print-coverage: a `#print axioms X` a source asks for with no row back; NOT a `def : Prop` count -- see DEF_PROP_PRINT_TOTAL)
DEF_PROP_PRINT_TOTAL modules_with_def_prop=2 printed_in_axiom_block=2 names_in_block=['r151_N11_step_obstruction_firstEdge', 'r151_rank_one_envelope_unconditional_open'] nullary=3 parameterised=0 grep_wc_l_overcounts_by=2 (requirement 3, summed over measured modules)
PREDECESSOR tool=scripts/gate_round40.py md5=3b83e06a2aa818b10077ac593a90ee52 lines=2961 bytes=139842 PIN=yes (hashed, never imported and never executed)
PREDECESSOR tool=scripts/gate_round39.py md5=6bd9458866e93e47168cbdd1991c5e68 lines=1995 bytes=90426 PIN=yes (hashed, never imported and never executed)
PREDECESSOR_CHAIN_PINNED=yes (a moved ancestor means the engine named in the header is not the engine on disk)
INPUT_PIN ok=10 drifted=1 absent=0 total=11 (a DRIFTED input is a fact about the ARCHIVE, printed here and named on every control it invalidates; it is never folded into a verdict)
INPUT_PIN_DRIFTED key=a314_log path=research/gate-logs-2026-12-10-round39/gate_A314.log md5=05d3fe74a9d624826252992cbec9af2e pinned=523936c234a8bc763bfcf161fac5b55b
AST_AUDIT tool=scripts/gate_round41.py md5=e7b2530235c0d53ed794978313da4458 lines=3944 bytes=190157
AST_AUDIT_ALLOWED subprocess_run_call_sites=1 approved_in=['gate_one'] unapproved=0 os.system=0 eval=0 exec=0 compile=0 imports_of_spawn_modules=1 other=0 (exactly ONE approved spawn, inside gate_one; everything else must be 0)
AST_AUDIT_SITES=[('gate_one', 2403, 'subprocess.run')]
AST_AUDIT_WC wc_literal_nodes=2 wc_spawns=0 (the line ruler is byte arithmetic: n_lines counts 0x0A bytes; no `wc -l` subprocess exists)
AST_AUDIT_OK=yes (a build, a Lean invocation or a dynamic call cannot hide in this file: every spawn is attributed to its enclosing function and printed above)
INPUT_SNAPSHOT_MD5=3349c105c58c343994c06c6574204f31 (names + sizes + md5 of 6 inputs; no mtime, so a second run is identical)
INPUT_MD5_BEFORE=3349c105c58c343994c06c6574204f31
INPUT_MD5_AFTER=3349c105c58c343994c06c6574204f31
INPUT_MD5_STABLE=yes (md5-before == md5-after over 6 inputs: the batch moved not one byte of a log or a source)
MOVE_ELIGIBLE=0 (nothing was moved: `--fix-move` is never implied)
AGGREGATE_WORD_CONSISTENT=yes (GATE_VERDICT reprinted from the same partition it printed)
BATCH_EXIT_RULE=0 iff (GATE_VERDICT==ALL_PASS and own AST clean and both predecessor pins yes and INPUT_MD5_STABLE=yes) -> 0
```

---

## 9. Known limitations

1. **`--modules` given but empty** → `MODULES_SELECTION=EMPTY modules=0`, `GATE_VERDICT=NONE`,
   **exit 2**; the tool never substitutes the manifest. **`--modules` omitted entirely** →
   the built-in `MANIFEST` (A318 / Round151 / BP154) is used and `ARCHIVE_ARG` prints so the
   reader knows which selection ran. `--modules` entries are split on `,`, and a name may be
   given as `Name:path/File.lean`; a bare name is searched in `SOURCE_DIRS`.
2. **`lean` is a 2-slot resource, not a lock.** The brief calls it "a 2-slot flock"; there is
   **no flock wrapper anywhere in this repository** (`scripts/gate_one.sh` has none — verified
   by reading it, md5 `8cb4b1b2f9cfbfcc836f3cd30ead33ec`). The 2-slot limit is the Lead's
   concurrency *policy*. Consequently `gate_one` serialises nothing: N parallel `--gate`
   invocations will exceed two concurrent `lean` processes unless the caller throttles. The
   ranked/fuzzy archive lookup is also **not** atomic against a concurrent writer — that is
   what the age guard in `--fix-move` and `INPUT_MD5_BEFORE/AFTER` are for, and neither can
   stop a rename, only report it.
3. **`gate_one` is not exercised by `--selftest`.** Only its call-site count is AST-audited
   and its argv is printed under `--gate-dry-run`. A self-test that compiles Lean would make
   the tool's own consistency depend on a compiler, i.e. on the thing it is auditing.
   `gate_one`'s *output* is audited by the same byte readers as any other log.
4. **12 of 126 controls are skipped**, all for one reason: the round-39 `A314` log and source
   were replaced after round 40 (§5). They are named with `reason=INPUT_DRIFT …`, listed in
   `SELFTEST_SKIPPED_NAMES`, and excluded from the denominator. They will come back the day
   the pinned bytes come back.
5. **`LOG_SHADOW` is reported, never resolved.** The tool does not decide which of two
   records is the record of truth; it ranks, prints both, and names the class difference.
6. **`--archive` fallback is ON by default.** Every record found that way carries
   `RECORD_ARCHIVE_FALLBACK requested=… used=…` as a FLAG, and `--no-archive-fallback` gives
   the strict reading. A caller who needs "the record must be in THIS directory" must pass it.
7. **`asserted` is a syntactic ruler.** It detects a name standing as a whole top-level `∧`
   conjunct of a theorem statement. An obligation smuggled through a `have`/`let` inside a
   proof, or asserted only inside `∃`, is **not** detected (it is also not a statement-level
   assertion). A `def : Prop` living in an *imported* module is invisible — this tool reads
   one file.
8. **`Nat.le_refl` is never verified to exist.** The `le_rfl` detector reads tokens; the tool
   compiles nothing, so it cannot know a replacement is valid.
9. **Determinism** is byte-for-byte for identical arguments (`cmp` empty across two runs).
   Different `--archive` arguments necessarily print different `ARCHIVE_ARG`/`RECORD` lines.
10. **The self-test's one non-literal expectation** is the mutation probe
    (`neg_artifact_mutation_detected`); it is named in `ARTIFACT_CHECK` and counted in the
    denominator (`SELFTEST_ENCODES_ARTIFACT=0`, `literal_expectation_cases=113/114` over the
    controls that ran).

---

## 10. What this lane did **not** fix

* **The lost `A314` record (§5) is not restored.** Its bytes exist only as an md5 in three
  documents. Recovering it would mean re-running a kernel-OOM compile on purpose, or
  reconstructing a log from prose — both are worse than reporting the loss. **The Lead must
  decide** whether that record is re-made (and how it is then written *beside*, not *over*,
  the old one) or dropped from round 40's evidence chain.
* **`scripts/gate_round40.py`, `gate_round39.py` and `scripts/gate_one.sh` are untouched**
  (byte-for-byte), so round 40's own `neg_a314_log_is_not_clean` control is still broken in
  round 40; round 41 replaces it with a drift-guarded control rather than editing history.
* **`DECLARED_OBLIGATION` still never degrades a verdict** (inherited by design): an
  advertised-open obligation is a FLAG. This is round 40's deliberate rule and changing it
  is a campaign ruling, not a tool fix.
* **No flock was added** (§9.2), and no concurrency guard was invented for `gate_one`.
* **No module was re-graded, compiled or re-judged.** No `.olean` was opened, no `lake build`
  was run, and `SingleBlackEarly` / `SingleBlackFull` were not touched.
* **`readme_provenance` still labels from a text file.** The round-41 index
  (`LEAD_RECHECK.md`) is now read, but it names rows by a shortened path, so the three
  manifest records print `readme_state=NOT_NAMED`. That is honest (the label is not a byte
  measurement) and it is not repaired by guessing at substrings.

---

## 11. Conflict report (where the round-41 brief was imprecise)

* **C1** `--archive /tmp/gate41` does not exist, while the brief also requires
  `GATE_VERDICT=ALL_PASS`. Resolved by the **named** fallback (§6.3); both readings are
  quoted, and `--no-archive-fallback` shows the strict one (3 `MISSING`, `FAIL`).
* **C2** `UNPRINTED=0` is true only on the **print-coverage** axis (48/48 targets). The
  `def : Prop` axis is `1` (A318's DECLARED obligation). Both are printed under distinct
  names; the word `UNPRINTED` is used for exactly one of them (§4).
* **C3** There is no 2-slot `flock` in this repository (§9.2). Recorded rather than invented.
* **C4** The brief's own example modules are gated in
  `research/gate-logs-2026-12-10-round41/LEAD_RECHECK.md` as 19 / 15 / 14 rows with 2 / 3 / 0
  zero-axiom rows. Measured here from the bytes: **19 / 15 / 14 rows, 2 / 3 / 0 zero-axiom
  rows, of which 2 / 1 / 0 are theorems** — identical except that round 40's table counts
  *rows* where the honest count of *theorems* is smaller by exactly the number of printed
  `def : Prop` rows. That is requirement 3, on the Lead's own numbers.

---

## LEAD AMENDMENT (2026-12-10 22:20 +08:00), by the Lead, not by lane F8

**Lane F8's hand-back is accepted and its three fixes are verified working.** The
self-test is `SELFTEST_PASS=114/114` / `SELFTEST=OK` / `ST_EXIT=0` with 12
*named* skips, and a real 4-module batch on this round's own modules returns
`GATE_VERDICT=ALL_PASS`, `PRINT_COVERAGE_TOTAL printed=107 targets=107
UNPRINTED=0`, `INPUT_MD5_STABLE=yes`, `GATE_EXIT=0`. The tool additionally and
independently prints the round-39 `a314_log` drift with both digests
(`INPUT_PIN_DRIFTED key=a314_log md5=05d3fe74… pinned=523936c2…`), which is the
durable form of this round's archive finding.

### One defect in the delivered tool, fixed by the Lead

`gate_one` computed its log path as `gate_<stem>.log` **with no existence
check**. That is the same naming class that lost round 39's `A314` rejection
record, so the accident remained reachable through the *new* tool. Fixed in
place (13 lines), md5 `e7b2530235c0d53ed794978313da4458` → **`b44fddfe6b335857893d0057ec44ba37`**,
3,944 → 3,957 lines:

    base = "gate_%s" % stem
    log_path = os.path.join(abspath(archive), base + ".log")
    if os.path.exists(log_path):
        log_path = os.path.join(abspath(archive), "%s_%s.log" % (base, md5_file(p)[:8]))
        print("GATE_LOG_COLLISION_AVOIDED existing=… written=…")

Verified: with a colliding `gate_S118LayerTableOrbitAction.log` present in a
scratch archive, `--gate-dry-run` prints
`GATE_LOG_COLLISION_AVOIDED existing=/tmp/collide41/gate_S118LayerTableOrbitAction.log written=/tmp/collide41/gate_S118LayerTableOrbitAction_6f362f6f.log`
and leaves the existing file at its original 0 bytes. `--selftest` and the
4-module batch both re-run clean afterwards (`SELFTEST=OK`, `GATE_VERDICT=ALL_PASS`).
**A gate record is now append-only by construction, not by convention.**

### Two corrections to the hand-back's own prose

1. **"there is no 2-slot `flock` anywhere in the repo" is true but the
   conclusion "`gate_one` serialises nothing" is false on this machine.**
   `LEAN_BIN = "lean"` is PATH-resolved and `/usr/local/bin/lean` *is* the
   2-slot `flock` wrapper over `/root/lean-4.36.0-linux/bin/lean`
   (`which -a lean` → `/usr/local/bin/lean` first). So `gate_one` inherits the
   two-slot gate here. That is a *safety property*, not a gap, and disclaiming
   it understates the tool.
2. **The round-39 overwrite did not come from `gate_one`.** That file was
   `gate_A314.log`, a *truncated* name, which `gate_one` would never produce
   (`gate_A314CutFreeEightThirteen.log`). It came from a shell redirect in the
   round-40 session. The mechanism matters because it means the fix has to live
   in **both** places — the tool (done above) and the round-41 policy that
   `research/gate-logs-*` paths are never a redirect target (recorded in
   `CAMPAIGN_STATE.md`).

### Ruling requested by the lane, granted

**Do not reconstruct the round-39 `A314` kernel-OOM log.** Re-running a
deliberate OOM to reproduce a log, or rebuilding a log from narrative, are both
worse than reporting the loss — the first manufactures evidence, the second forges
it. The record stays **`[P]` — prose-only, no surviving bytes**, the 11 dependent
controls stay **named skips**, and the memcap axis stays re-anchored on
`REJECTED_Round147_memcap100.log`. No future round may cite the A314 rejection as
a gated row.
