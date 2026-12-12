FILE=scripts/gate_round34.py LANE=F8 ROUND=34
md5=41d6c1c2a5bcdde42900c78baaaf621a
lines=2865 (`wc -l`; 2866 `len(src.split("\n"))`), bytes=128755

# GATE_TOOL_ROUND34

Round-34 lane F8. `scripts/gate_round34.py` is an **incremental evolution** of
`scripts/gate_round33.py` (2188 lines, md5 `358a335f98ff…`, left byte-unchanged):
same architecture, same interface, three new axes. Nothing round 33 printed was
renamed or removed.

| item | value |
| :--- | :--- |
| tool | `scripts/gate_round34.py` |
| tool md5 | `41d6c1c2a5bcdde42900c78baaaf621a` |
| tool lines | 2865 `wc -l`, 128755 bytes |
| self-test | **`SELFTEST_PASS=93/93`** (`SELFTEST_POS=52/52`, `SELFTEST_NEG=41/41`) |
| record integrity | `SELFTEST_RECORDS_PER_CASE=1` (`records=93 cases=93 distinct=93`) |
| artifact | `SELFTEST_ENCODES_ARTIFACT=0`, five mutation probes, probe `m5` is the new fake-obligation axis |
| AST audit | `AST_AUDIT_SUBPROCESS_CALLS=0`, `AST_AUDIT_OUTSIDE_COMPILE_HELPER=0`, `SUBPROCESS_IMPORTED=False`, `NETWORK_IMPORTS=none` |
| round-33 `--all` (real modules) | `GATE_VERDICT=PARTIAL_PRESENT` (3 PASS + 4 PASS_PARTIAL), `MISSING_LOG=0`, `DEF_PROP all=7 bare=3 fake=2` |
| round-34 `--archive-check` | `MISSING_LOG=7`, exit 1 — **the correct answer for an archive whose seven lane logs do not exist yet** |
| round-34 `--all` | `GATE_VERDICT=REJECTED_PRESENT`, exit 1, `MISSING_LOG=7` |
| `--ledger-remeasure` | refutes the round-33 ledger's `BP146` claim of 287 lines: measured **248**, `LEDGER_MISMATCH=1`, exit 1 |

---

## 0. SCOPE — read this before any number below

> **did not compile anything / does not claim any theorem is true**

* The tool **never starts a process**. It does not import `subprocess`, does not
  call `lake`, `lean`, or any `.olean` producer — asserted on its own source by
  `AST_AUDIT_SUBPROCESS_CALLS=0`, `AST_AUDIT_OUTSIDE_COMPILE_HELPER=0`,
  `SUBPROCESS_IMPORTED=False` (and by the negative control
  `neg_ast_no_subprocess_in_this_tool`).
* It **does not decide any mathematics**. `PASS` means *"the archived record is
  internally consistent and auditable"*. It never means *"the theorem is true"*.
  `#print axioms` rows are counted from log **bytes**; whether a row's axiom list
  is *acceptable* is the Lead's policy, not this tool's verdict.
* It **never treats an `.olean` as evidence**. Control
  `neg_olean_present_is_not_evidence` builds a module that has a compiled
  `.olean` on disk and no log, and the verdict is still `REJECTED` with
  `MISSING_LOG` — the object file is not even opened. The reason strings of that
  audit contain no `.olean` mention (`olean_mentions=0`).
* It **never reuses a transcribed number**. Every count printed by `--all` is
  re-derived from bytes in that same run. A lane's `.summary` claim is compared
  against the recount and reported as `*_DRIFT`; control
  `neg_lane_claim_is_not_observation` (a summary that claims `printed=99` over a
  two-row log) shows the audit printing the **measured** 2 and `REJECTED`.
* It does **no network access**: `NETWORK_IMPORTS=none`, control
  `neg_ast_no_network_import_in_this_tool`.
* `--ledger-remeasure` is a **transcription check of line counts**, not evidence
  about any file's content. Its stdout says so in `LEDGER_SCOPE:`.

Trust boundary, stated exactly: the audit trusts (1) the bytes of the archived
logs/summaries it is pointed at, (2) the bytes of the sources, (3) its own
recount. It does **not** trust the compiler, the Lead's table, the lane's
self-report, or the presence of build artifacts. Consequently a `PASS` from this
tool is **not** a proof that a module compiles, and green does not mean true.

---

## 1. The three round-34 axes (round-33 defects, one per item)

### 1.1 FAKE_OBLIGATION — `def foo : Prop := True` is not an open question

Round 33 counted every `def ... : Prop` as an obligation. `--scan` on the
round-33 module `CaseI97BandOneNoSelfLoop` (which stays byte-unchanged) shows
exactly the defect:

```
SCAN scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean
  md5=fb24175f72a74becd2969de0eca61f06 bytes=9688 lines=232
  strip={'block': 25, 'line': 4, 'string': 1, 'char': 0}
  targets=13 (column-0 `#print axioms`) indented=0 theorems=13
  HIT none
  DEF_PROP caseI97_family18_unproved line 208 parameterised=False type='Prop'
  DEF_PROP caseI97_pred95_band1_defect_unfixed line 212 parameterised=False type='Prop'
  DEF_PROP_COUNT=2 (parameterised=0 bare=2)
```

Both of those definitions have the body `True`. They state nothing; counting
them as bare obligations inflates the openness of the lane. Round 34 counts body
and splits:

```
SCAN scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean
  md5=fb24175f72a74becd2969de0eca61f06 bytes=9688 lines=232
  strip={'block': 25, 'line': 4, 'string': 1, 'char': 0}
  targets=13 (column-0 `#print axioms`) indented=0 theorems=13
  HIT none
  DEF_PROP caseI97_family18_unproved line 208 parameterised=False type='Prop'
  DEF_PROP caseI97_pred95_band1_defect_unfixed line 212 parameterised=False type='Prop'
  DEF_PROP_COUNT=2 (parameterised=0 bare=0 fake=2)
  DEF_PROP all=2 bare=0 fake=2
```

The rule: `is_fake_obligation(body)` is true iff the de-commented body, with
whitespace collapsed, is **exactly** `True`. `True ∧ False`, `Truth`,
`True = True` and `by trivial` are **not** fake and stay real (negative control
`neg_fake_detector_does_not_overreach`: `DEF_PROP all=4 bare=4 fake=0`).

Fixed output shape (one line, recounted, never declared)::

    DEF_PROP all=<n> bare=<n> fake=<n>

with `all = param_real + bare_real + fake` spelled out on the next line
(`DEF_PROP_DETAIL`), so `all` can never silently disagree with its parts. In
`--all` the aggregate line has exactly that shape and each module gets
`DEF_PROP_ITEM module=<M> DEF_PROP all=… bare=… fake=…`.

Severity: a fake obligation is `PASS_PARTIAL`, never `FAIL`. It is a
record-honesty defect, not a compile failure — and it is reported as its **own
reason** (`FAKE_OBLIGATION n=… names=[…]`), separate from
`DEF_PROP_OBLIGATION` (real bare/parameterised obligations).

Two fixed regression cases, both real declarations in real files (self-test
cases `neg_reg_bare_caseI97_family18_unproved` and
`neg_reg_bare_caseI97_pred95_band1_defect_unfixed`):

| case | line | expected |
| :--- | :-: | :--- |
| `caseI97_family18_unproved` | 208 | `type=Prop params=False fake=True` |
| `caseI97_pred95_band1_defect_unfixed` | 212 | `type=Prop params=False fake=True` |
| `s106_open` (must stay REAL) | 199 | `type=Prop params=False fake=False` |
| `a298_MatchAtUniform` (parameterised, real) | 66 | `type=Prop params=True fake=False` |

`case=pos_fake_regression_caseI97_counts expected=DEF_PROP all=2 bare=0 fake=2`
is asserted verbatim, and `pos_fake_obligation_is_its_own_reason` feeds a
synthetic module carrying one `:= True` through the full `audit_module` path.

### 1.2 `--ledger-remeasure` — the only defence against a hand-copied table

Round 33's closeout table recorded `BP146PortVoltageExtremalStructure.lean` as
**287** lines, twice. The file is **248** lines. Prose cannot catch that; a ruler
can. `--ledger-remeasure` takes paths, or a manifest of `path` /
`path  expected_lines` lines, and re-measures:

```
LEDGER_MANIFEST path=../../tmp/round34_ledger.txt entries=2
ROUND_RESOLVED=34 (source=default)
LEDGER_REMEASURE files=2
LEDGER_RULE: lines = newline BYTES (`wc -l`); `expected` comes from the ledger, never from the file; expected=- means the ledger did not state a count
LEDGER_SCOPE: --ledger-remeasure reads BYTES ONLY: newline count (`wc -l` semantics), byte size and md5.  It is a transcription check, never a mathematical one: no file measured here is evidence for any theorem.
scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.lean lines=248 expected=287 md5=486837fd396e47dea5336e3a47171869 MISMATCH
  ledger_bytes=10880 delta=-39
scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean lines=231 expected=232 md5=fb24175f72a74becd2969de0eca61f06 MISMATCH
  ledger_bytes=9688 delta=-1
LEDGER_MATCH=0
LEDGER_NO_EXPECTED=0 (informational; not a mismatch)
LEDGER_MISMATCH=2
LEDGER_VERDICT=MISMATCH
```

`LEDGER_MISMATCH=2` → exit 1. The `287` claim is refuted with the delta printed
(`delta=-39`); the `232` claim for CaseI97 is off by one because `wc -l`
(newline bytes) and `len(text.split("\n"))` differ on a trailing newline — the
tool measures `wc -l` semantics and says so in `LEDGER_RULE`.

Without any expectation the same mode just measures and never fails:

```
ROUND_RESOLVED=34 (source=default)
LEDGER_REMEASURE files=1
LEDGER_RULE: lines = newline BYTES (`wc -l`); `expected` comes from the ledger, never from the file; expected=- means the ledger did not state a count
LEDGER_SCOPE: --ledger-remeasure reads BYTES ONLY: newline count (`wc -l` semantics), byte size and md5.  It is a transcription check, never a mathematical one: no file measured here is evidence for any theorem.
scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.lean lines=248 expected=- md5=486837fd396e47dea5336e3a47171869 NO_EXPECTED
  ledger_bytes=10880 delta=n/a
LEDGER_MATCH=0
LEDGER_NO_EXPECTED=1 (informational; not a mismatch)
LEDGER_MISMATCH=0
LEDGER_VERDICT=CLEAN
```

Rules, all asserted in the self-test:

* `lines` = number of `\n` bytes = `wc -l`
  (`pos_ledger_measures_wc_lines_not_split`, `pos_ledger_no_trailing_newline_is_one_less`).
* A file that does not exist is `MISMATCH`, never a silent match
  (`neg_ledger_missing_file_is_never_a_match`).
* An entry with no expected count is `NO_EXPECTED` and does **not** increment
  `LEDGER_MISMATCH` (`neg_ledger_no_expected_is_not_a_mismatch`) — an unchecked
  row is not a failed row.
* The real-file control `neg_real_bp146_refutes_the_ledger_claim_of_287` pins the
  exact defect: expected `287`, measured `248`, `MISMATCH`, exit 1, `delta=-39`.
  `pos_real_bp146_matches_its_measured_248` shows the same file passing when the
  ledger states the true value.
* **Nothing measured here is evidence for a theorem** — printed as
  `LEDGER_SCOPE:` on every run.

### 1.3 `SELFTEST_PASS` format and `SELFTEST_RECORDS_PER_CASE`

Round 33 already fixed the `<P>/<P+N>` denominator; round 34 keeps it and adds
the per-case record shape:

```
case=<name> kind=PASS|FAIL expected=<...> got=<...>
```

Every case is a **string equality between a literal written in the self-test and
a value observed by the code under test**; cases whose expectation is not a
literal are marked `literal=False` and there is exactly one (the mutation probe,
which by construction derives its expectation from the *unmutated* audit of the
same record). `SELFTEST_RECORDS_PER_CASE=1` asserts three things at once —
`records == cases == distinct case names` — so the number of printed case lines
can never drift away from the number of cases counted in `SELFTEST_PASS`.

---

## 2. Interface (superset of round 33 — nothing removed)

| flag | meaning |
| :--- | :--- |
| `--all` | audit every module of the selected manifest; per-module blocks, table, `DEF_PROP` block, completeness block, aggregate, input snapshot, `AST_AUDIT` |
| `--selftest`, `--self-test` | run the 93-case self-test (optionally followed by `--all`) |
| `--selftest-only` | run only the self-test |
| `--archive-check` | print `MISSING_LOG=<n>` plus one `MISSING_LOG_ITEM module=… expected=… alt=…` per missing log; exit 1 if any log is missing or empty |
| `--modules M1,M2,…` | override the manifest |
| `--module M` | audit exactly one module |
| `--round {31,32,33,34}` | select a manifest; default is inferred from the `--archive` basename (`…-round34` → 34), else **34** (`ROUND_RESOLVED=<k> (source=flag|archive-name|default)`) |
| `--archive DIR`, `--decl-dir D[,D2,…]` | archive and declaration search paths |
| `--ledger-remeasure [FILE …]` | **new.** re-measure `wc -l`, bytes, md5; `LEDGER_MISMATCH=<n>`; exit 1 when `n > 0` |
| `--ledger-manifest FILE` | **new.** the same manifest via a named flag; `--manifest FILE` is accepted as an alias **in ledger mode** |
| `--fix-move [--dry-run] [--min-age S]`, `--manifest a,b,c` | relocate non-manifest records (idempotent; `--manifest` still means the comma list of subjects here) |
| `--scan FILE`, `--strip FILE`, `--table`, `--json` | unchanged in meaning; `--scan` now also prints `DEF_PROP all=… bare=… fake=…` |

Exit codes: `--selftest` 0 iff `SELFTEST=OK`; `--all` 0 iff the aggregate is
`ALL_PASS` (any other aggregate is a *result*, not a tool error, and exits 1);
`--archive-check` 1 iff `MISSING_LOG > 0` or a log is empty;
`--ledger-remeasure` 1 iff `LEDGER_MISMATCH > 0`.

Round-34 manifest (`ROUND34_MODULES`) is transcribed from
`research/gate-logs-2026-12-10-round34/README.md` (A304, A304b, A305, S112,
BP148, Round144, CaseI98) — the archive the Lead created *before* dispatch, so
round 32's empty-archive defect cannot repeat. A cited source path is a **claim**;
the tool re-verifies existence and prints `SOURCE_UNRESOLVED` when the lane has
not written it yet.

---

## 3. Self-test — full stdout

`python3 scripts/gate_round34.py --selftest` (exit 0):

```
case=pos_b_zero_axiom_rows_are_counted kind=PASS expected=printed=5 n_ax=2 n_noax=3 got=printed=5 n_ax=2 n_noax=3
case=pos_b_naive_counter_would_undercount kind=PASS expected=naive=2 shortfall=3 got=naive=2 shortfall=3
case=pos_b_second_counter_agrees_with_first kind=PASS expected=char_scan=5 printed=5 got=char_scan=5 printed=5
case=pos_b_zero_axiom_only_log_counts_three kind=PASS expected=printed=3 n_ax=0 n_noax=3 got=printed=3 n_ax=0 n_noax=3
case=pos_b_zero_axiom_only_log_defeats_naive_zero kind=PASS expected=naive=0 printed=3 got=naive=0 printed=3
case=neg_b_union_is_not_the_naive_counter kind=PASS expected=naive=0 union=3 char=3 got=naive=0 union=3 char=3
case=pos_sorry_plain kind=PASS expected=hits=['sorry'] def:Prop=[] got=hits=['sorry'] def:Prop=[]
case=pos_sorry_after_line_comment kind=PASS expected=hits=['sorry'] def:Prop=[] got=hits=['sorry'] def:Prop=[]
case=pos_admit kind=PASS expected=hits=['admit'] def:Prop=[] got=hits=['admit'] def:Prop=[]
case=pos_custom_axiom_decl kind=PASS expected=hits=['custom axiom decl'] def:Prop=[] got=hits=['custom axiom decl'] def:Prop=[]
case=pos_native_decide kind=PASS expected=hits=['native_decide'] def:Prop=[] got=hits=['native_decide'] def:Prop=[]
case=pos_ofReduceBool kind=PASS expected=hits=['Lean.ofReduceBool'] def:Prop=[] got=hits=['Lean.ofReduceBool'] def:Prop=[]
case=pos_implemented_by kind=PASS expected=hits=['implemented_by'] def:Prop=[] got=hits=['implemented_by'] def:Prop=[]
case=pos_private_theorem kind=PASS expected=hits=['private theorem'] def:Prop=[] got=hits=['private theorem'] def:Prop=[]
case=pos_private_lemma kind=PASS expected=hits=['private lemma', 'private theorem'] def:Prop=[] got=hits=['private lemma', 'private theorem'] def:Prop=[]
case=pos_string_literal_does_not_shield_real_sorry kind=PASS expected=hits=['sorry'] def:Prop=[] got=hits=['sorry'] def:Prop=[]
case=pos_char_literal_does_not_eat_line kind=PASS expected=hits=['sorry'] def:Prop=[] got=hits=['sorry'] def:Prop=[]
case=pos_defprop_parameterised_real kind=PASS expected=hits=[] def:Prop=['a298_MatchAtUniform'] got=hits=[] def:Prop=['a298_MatchAtUniform']
case=pos_defprop_bare_real kind=PASS expected=hits=[] def:Prop=['s106_open'] got=hits=[] def:Prop=['s106_open']
case=pos_defprop_multiline_params kind=PASS expected=hits=[] def:Prop=['two'] got=hits=[] def:Prop=['two']
case=pos_fake_obligation_split_from_bare kind=PASS expected=DEF_PROP all=1 bare=0 fake=1 got=DEF_PROP all=1 bare=0 fake=1
case=pos_fake_obligation_body_is_true kind=PASS expected=fake=True body=True got=fake=True body=True
case=pos_fake_and_real_and_param_counted_separately kind=PASS expected=DEF_PROP all=4 bare=1 fake=2 got=DEF_PROP all=4 bare=1 fake=2
case=pos_fake_param_does_not_inflate_real_param kind=PASS expected=param_real=1 fake_param=1 got=param_real=1 fake_param=1
case=pos_fake_regression_caseI97_two_placeholders kind=PASS expected=fake=['caseI97_family18_unproved', 'caseI97_pred95_band1_defect_unfixed'] bare=0 got=fake=['caseI97_family18_unproved', 'caseI97_pred95_band1_defect_unfixed'] bare=0
case=pos_fake_regression_caseI97_counts kind=PASS expected=DEF_PROP all=2 bare=0 fake=2 got=DEF_PROP all=2 bare=0 fake=2
case=pos_sorryAx_from_log_only kind=PASS expected=sorryAx=1 printed=2 source_hits=[] got=sorryAx=1 printed=2 source_hits=[]
case=pos_log_error_line_detected kind=PASS expected=errors=1 got=errors=1
case=pos_clean_record_passes_with_witness kind=PASS expected=verdict=PASS printed=2 targets=2 reasons=[] got=verdict=PASS printed=2 targets=2 reasons=[]
case=pos_a_missing_log_is_named_with_path kind=PASS expected=verdict=REJECTED names_module=True both_paths=True got=verdict=REJECTED names_module=True both_paths=True
case=pos_a_missing_log_is_not_reported_as_a_failure kind=PASS expected=verdict=REJECTED missing_log=True failure_reasons=0 got=verdict=REJECTED missing_log=True failure_reasons=0
case=neg_a_archive_check_complete_is_zero kind=PASS expected=missing=0 empty=0 complete=True got=missing=0 empty=0 complete=True
case=pos_a_archive_check_counts_missing_and_empty kind=PASS expected=missing=1 empty=1 states=['OK', 'MISSING_LOG', 'EMPTY_LOG'] got=missing=1 empty=1 states=['OK', 'MISSING_LOG', 'EMPTY_LOG']
case=pos_md5_drift_is_FAIL kind=PASS expected=verdict=FAIL md5_drift=True got=verdict=FAIL md5_drift=True
case=pos_no_declaration_is_REJECTED kind=PASS expected=verdict=REJECTED no_declaration=True got=verdict=REJECTED no_declaration=True
case=pos_summary_without_EXIT_line_is_REJECTED kind=PASS expected=verdict=REJECTED no_exit_declared=True got=verdict=REJECTED no_exit_declared=True
case=pos_EXIT_nonzero_is_FAIL kind=PASS expected=verdict=FAIL exit_reason=True got=verdict=FAIL exit_reason=True
case=pos_printed_below_targets_is_FAIL kind=PASS expected=verdict=FAIL printed=2 targets=3 unprinted=True got=verdict=FAIL printed=2 targets=3 unprinted=True
case=pos_zero_axiom_drift_is_REJECTED kind=PASS expected=verdict=REJECTED drift_reason=True got=verdict=REJECTED drift_reason=True
case=pos_parameterised_obligation_is_PARTIAL kind=PASS expected=verdict=PASS_PARTIAL obligation_reason=True got=verdict=PASS_PARTIAL obligation_reason=True
case=pos_fake_obligation_is_its_own_reason kind=PASS expected=verdict=PASS_PARTIAL fake_reason=True DEF_PROP all=1 bare=0 fake=1 got=verdict=PASS_PARTIAL fake_reason=True DEF_PROP all=1 bare=0 fake=1
case=pos_no_witness_row_is_PARTIAL kind=PASS expected=verdict=PASS_PARTIAL witnesses=0 got=verdict=PASS_PARTIAL witnesses=0
case=pos_ledger_measures_wc_lines_not_split kind=PASS expected=lines=3 bytes=6 got=lines=3 bytes=6
case=pos_ledger_no_trailing_newline_is_one_less kind=PASS expected=wc_lines=1 split_pieces=2 got=wc_lines=1 split_pieces=2
case=pos_ledger_exact_match kind=PASS expected=status=MATCH mismatch=0 rc=0 got=status=MATCH mismatch=0 rc=0
case=pos_ledger_mismatch_measured_vs_expected kind=PASS expected=statuses=['MATCH', 'MISMATCH', 'MISMATCH'] mismatch=2 rc=1 got=statuses=['MATCH', 'MISMATCH', 'MISMATCH'] mismatch=2 rc=1
case=neg_ledger_missing_file_is_never_a_match kind=PASS expected=status=MISMATCH why=FILE_MISSING got=status=MISMATCH why=FILE_MISSING
case=neg_ledger_no_expected_is_not_a_mismatch kind=PASS expected=status=NO_EXPECTED mismatch=0 rc=0 got=status=NO_EXPECTED mismatch=0 rc=0
case=pos_ledger_manifest_parses_both_forms kind=PASS expected=rows=[('ledger/one.lean', 287), ('ledger/two.lean', None)] got=rows=[('ledger/one.lean', 287), ('ledger/two.lean', None)]
case=pos_real_bp146_measured_line_count kind=PASS expected=lines=248 got=lines=248
case=neg_real_bp146_refutes_the_ledger_claim_of_287 kind=PASS expected=status=MISMATCH rc=1 delta=-39 got=status=MISMATCH rc=1 delta=-39
case=pos_real_bp146_matches_its_measured_248 kind=PASS expected=status=MATCH mismatch=0 got=status=MATCH mismatch=0
case=pos_d_fixmove_moves_once_then_zero kind=PASS expected=run1=2 run2=0 doc_kept=True manifest_kept=True got=run1=2 run2=0 doc_kept=True manifest_kept=True
case=neg_d_fixmove_second_run_leaves_digest_identical kind=PASS expected=run2_moved=0 digests_equal=True remaining=0 got=run2_moved=0 digests_equal=True remaining=0
case=pos_ast_finds_subprocess_in_compile_helper kind=PASS expected=findings=1 helper=compile_module outside=0 got=findings=1 helper=compile_module outside=0
case=pos_ast_flags_subprocess_outside_helper kind=PASS expected=outside=1 got=outside=1
case=pos_ast_finds_network_imports kind=PASS expected=network=['socket', 'urllib'] got=network=['socket', 'urllib']
case=neg_block_comment_sorry kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_nested_block_comment kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_line_comment kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_docstring_header_like_the_real_modules kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_string_literal_sorry kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_identifier_containing_sorry kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_def_nat_and_arrow_not_prop kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_defprop_inside_comment kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
case=neg_fake_detector_does_not_overreach kind=PASS expected=DEF_PROP all=4 bare=4 fake=0 got=DEF_PROP all=4 bare=4 fake=0
case=neg_fake_detector_ignores_comments_and_placeholder_prose kind=PASS expected=DEF_PROP all=1 bare=1 fake=0 got=DEF_PROP all=1 bare=1 fake=0
case=neg_fake_body_not_glued_onto_next_declaration kind=PASS expected=body=True got=body=True
case=neg_olean_present_is_not_evidence kind=PASS expected=verdict=REJECTED missing_log=True olean_mentions=0 got=verdict=REJECTED missing_log=True olean_mentions=0
case=neg_olean_and_log_are_different_records kind=PASS expected=state=MISSING_LOG got=state=MISSING_LOG
case=neg_lane_claim_is_not_observation kind=PASS expected=printed=2 verdict=REJECTED drift=True got=printed=2 verdict=REJECTED drift=True
case=neg_clean_log_no_sorryAx_no_error kind=PASS expected=sorryAx=0 printed=2 errors=0 got=sorryAx=0 printed=2 errors=0
case=neg_stripper_exact kind=PASS expected=code_clean=True kept_def=True kept_theorem=True block=1 line=2 string=1 char=1 got=code_clean=True kept_def=True kept_theorem=True block=1 line=2 string=1 char=1
case=neg_stripper_preserves_offsets kind=PASS expected=len_equal=True newlines_at_same_offsets=True got=len_equal=True newlines_at_same_offsets=True
case=neg_ast_no_subprocess_in_this_tool kind=PASS expected=parsed=True findings=0 subprocess_imported=False got=parsed=True findings=0 subprocess_imported=False
case=neg_ast_no_subprocess_outside_a_compile_helper kind=PASS expected=outside=0 got=outside=0
case=neg_ast_no_network_import_in_this_tool kind=PASS expected=network=[] got=network=[]
case=neg_md5_of_this_tool_stable_across_two_reads kind=PASS expected=md5=41d6c1c2a5bcdde42900c78baaaf621a got=md5=41d6c1c2a5bcdde42900c78baaaf621a
case=neg_reg_parameterised_a298_MatchAtUniform kind=PASS expected=line=66 type=Prop params=True fake=False got=line=66 type=Prop params=True fake=False
case=neg_reg_bare_s106_open kind=PASS expected=line=199 type=Prop params=False fake=False got=line=199 type=Prop params=False fake=False
case=neg_reg_bare_caseI97_family18_unproved kind=PASS expected=line=208 type=Prop params=False fake=True got=line=208 type=Prop params=False fake=True
case=neg_reg_bare_caseI97_pred95_band1_defect_unfixed kind=PASS expected=line=212 type=Prop params=False fake=True got=line=212 type=Prop params=False fake=True
case=neg_real_targets_match_declaration_A297CutFreeDensityThreePoints kind=PASS expected=recounted=11 declared=11 hits=[] got=recounted=11 declared=11 hits=[]
case=neg_real_targets_match_declaration_A298CutFreeMatchCriterion kind=PASS expected=recounted=15 declared=15 hits=[] got=recounted=15 declared=15 hits=[]
case=neg_real_targets_match_declaration_A299CutFreeThreeQuarterBound kind=PASS expected=recounted=18 declared=18 hits=[] got=recounted=18 declared=18 hits=[]
case=neg_real_targets_match_declaration_BP144TurnAnglePopcountIdentity kind=PASS expected=recounted=15 declared=15 hits=[] got=recounted=15 declared=15 hits=[]
case=neg_real_targets_match_declaration_BP145PortVoltageSlackBound kind=PASS expected=recounted=10 declared=10 hits=[] got=recounted=10 declared=10 hits=[]
case=neg_real_targets_match_declaration_Round140RankUsedFiniteWindowGate kind=PASS expected=recounted=12 declared=12 hits=[] got=recounted=12 declared=12 hits=[]
case=neg_real_targets_match_declaration_Round141RankUsedPerWordThreshold kind=PASS expected=recounted=10 declared=10 hits=[] got=recounted=10 declared=10 hits=[]
case=neg_real_targets_match_declaration_S103SurvivorPopcountParity kind=PASS expected=recounted=14 declared=14 hits=[] got=recounted=14 declared=14 hits=[]
case=neg_real_targets_match_declaration_S104TraceDriftConcatSplit kind=PASS expected=recounted=39 declared=39 hits=[] got=recounted=39 declared=39 hits=[]
case=neg_real_targets_match_declaration_S106CandidateGeomParityResidueTwo kind=PASS expected=recounted=12 declared=12 hits=[] got=recounted=12 declared=12 hits=[]
case=pos_artifact_mutation_detected kind=PASS expected=clean=True m1_detected=True m2_detected=True m3_detected=True m4_detected=True m5_detected=True got=clean=True m1_detected=True m2_detected=True m3_detected=True m4_detected=True m5_detected=True
SELFTEST_POS=52/52
SELFTEST_NEG=41/41
SELFTEST_PASS=93/93
SELFTEST_FORMAT=PASS=93/DENOM=93 (denominator is P+N=52+41=93, not the numerator)
SELFTEST_CASES=93 POSITIVE=52 NEGATIVE=41 DISTINCT_NAMES=93
SELFTEST_RECORDS_PER_CASE=1 (records=93 cases=93 distinct=93)
ARTIFACT_CHECK literal_expectation_cases_all_pass=True (92/93 expectations written as literals; exempt=['pos_artifact_mutation_detected'])
ARTIFACT_CHECK two_independent_counters_agree_on_archive=yes (18 files)
ARTIFACT_CHECK real_file_controls_use_declared_targets=10/10
ARTIFACT_PROBE clean_record=PASS{}
ARTIFACT_PROBE mutant_dropped_zero_axiom_row=FAIL{UNPRINTED_TARGETS printed=1 targets=2;UNPRINTED_BY_NAME ['witness_one'];PRINTED_DRIFT decl}
ARTIFACT_PROBE mutant_planted_sorry_in_code=FAIL{SOURCE_FORBIDDEN sorry at line 1}
ARTIFACT_PROBE mutant_declared_EXIT_1=FAIL{EXIT_DECLARED_NONZERO 1}
ARTIFACT_PROBE mutant_unshaped_row=FAIL{UNSHAPED_LOG_ROWS=1 (quoted-name lines matching neither row shape);UNPRINTED_TARGETS print}
ARTIFACT_PROBE mutant_planted_fake_obligation=PASS_PARTIAL{DEF_PROP all=1 bare=0 fake=1 FAKE_OBLIGATION n=1 names=['planted_fake'] (body is literally}
SELFTEST_ENCODES_ARTIFACT=0
AST_AUDIT tool=scripts/gate_round34.py md5=41d6c1c2a5bcdde42900c78baaaf621a lines=2866
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SELFTEST_SCOPE: did not compile anything; does not claim any theorem is true; no `.olean` was consulted as evidence.
SELFTEST=OK
```

Reading: 93 cases, **52 positive / 41 negative controls**, all passing;
`SELFTEST_PASS=93/93` with denominator `P+N=52+41=93`; one printed record per
case; artifact 0. The two controls the brief requires are
`neg_olean_present_is_not_evidence` (an `.olean` is not evidence) and
`neg_lane_claim_is_not_observation` (a lane's self-reported number is not an
observation).

---

## 4. A real audit — `--all --round 33` (full stdout)

Round 33's seven archived logs are the most recent complete archive, so they are
the real-file subject. Nothing was compiled to produce this.

```
==============================================================================
GATE_ROUND34 AUDIT -- round=33 (read-only, no Lean run)
REPO=/root/langtonsant
ARCHIVE=research/gate-logs-2026-12-10-round33 (exists=yes)
DECL_DIRS=research/gate-logs-2026-12-10-round33, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (declarations only; EXIT is never observed)
PRINTED_RULE: lines matching 'depends on axioms' OR 'does not depend on any axioms'
TARGETS_RULE: lines matching '^#print axioms' in the comment-stripped source
==============================================================================
ARCHIVE_FILES=7
ARCHIVE_BY_KIND {'LOG': 7}
ARCHIVE_SUBJECTS=7 ['A302CutFreeDoublingBreak', 'A303CutFreeAsymptoticRatio', 'BP147PortVoltageNoSublinear', 'CaseI97BandOneNoSelfLoop', 'Round143RankUsedBlankUnbounded', 'S110CandidateGeomDriveConjunct', 'S111LayerTableShiftOrbit']
ARCHIVE_LOG_SUBJECTS=7 ['A302CutFreeDoublingBreak', 'A303CutFreeAsymptoticRatio', 'BP147PortVoltageNoSublinear', 'CaseI97BandOneNoSelfLoop', 'Round143RankUsedBlankUnbounded', 'S110CandidateGeomDriveConjunct', 'S111LayerTableShiftOrbit']
------------------------------------------------------------------------------
MANIFEST (round 33, 7 modules)
------------------------------------------------------------------------------
MODULE A302CutFreeDoublingBreak
  source      scratch-codex/persist-a-width/A302CutFreeDoublingBreak.lean  md5=3aaeeba697da365e5d3b49e5d700a9ff  [manifest(scratch-codex/persist-a-width/A302CutFreeDoublingBreak.lean)]
  log         research/gate-logs-2026-12-10-round33/A302CutFreeDoublingBreak.lean.log  size=2814 md5=c614f9e9fca8eb8a8e3c906b9a169749
  printed     36  = 30 `depends on axioms` + 6 `does not depend on any axioms`
  zero_axiom  6 of 36 rows (rounded to `[]`)
  naive_count 30  <-- the round-30 defect; it cannot see zero-axiom rows (under by 6)
  sorryAx     0  (log bytes only)
  targets     36  (`^#print axioms` in de-commented source; theorems=36)
  declaration scratch-codex/persist-a-width/A302CutFreeDoublingBreak.summary  [decl-dir(scratch-codex/persist-a-width)]
  def:Prop    a302_MatchAtUniform(parameterised), a302_C_lt_2_not_licensed(bare)
  DEF_PROP all=2 bare=1 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=1 + bare_real=1 + fake=0 (fake_param=0)
  witnesses   a302_cutFree_witness_L6['propext', 'Quot.sound'], a302_cutFree_witness_L7['propext', 'Quot.sound'], a302_cutFree_witness_L8['propext', 'Quot.sound'], a302_k4_satisfied_L7_witness=[], a302_nonCutFree_witness_L6['propext', 'Quot.sound'], a302_nonCutFree_witness_L7['propext', 'Quot.sound'], a302_nonCutFree_witness_L8['propext', 'Quot.sound']
  BASIS (EXIT=0(declared), printed=36/36, inhabited_witness=7(axiom_free=1))
  ! DEF_PROP_OBLIGATION parameterised=['a302_MatchAtUniform'] bare=['a302_C_lt_2_not_licensed'] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)
  MODULE_VERDICT A302CutFreeDoublingBreak = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE A303CutFreeAsymptoticRatio
  source      scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean  md5=98a6f6692ff38ec6b49b65de643357f2  [manifest(scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean)]
  log         research/gate-logs-2026-12-10-round33/A303CutFreeAsymptoticRatio.lean.log  size=3279 md5=f709bc3fa2d77c59e92e69e3d046ce23
  printed     41  = 38 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 41 rows (rounded to `[]`)
  naive_count 38  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     41  (`^#print axioms` in de-commented source; theorems=41)
  declaration scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.summary  [decl-dir(scratch-codex/persist-a-width)]
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   a303_cutFree_witness_L12['propext', 'Quot.sound'], a303_cutFree_witness_L8['propext', 'Quot.sound'], a303_nonCutFree_witness_L12['propext', 'Quot.sound'], a303_nonCutFree_witness_L8['propext', 'Quot.sound']
  BASIS (EXIT=0(declared), printed=41/41, inhabited_witness=4(axiom_free=0))
  MODULE_VERDICT A303CutFreeAsymptoticRatio = PASS
------------------------------------------------------------------------------
MODULE BP147PortVoltageNoSublinear
  source      scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.lean  md5=51809aed43058298d97cbef45c1c2c36  [manifest(scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.lean)]
  log         research/gate-logs-2026-12-10-round33/BP147PortVoltageNoSublinear.lean.log  size=1858 md5=59ce64162b3679c9e7ea5a688c9d3ffb
  printed     23  = 20 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 23 rows (rounded to `[]`)
  naive_count 20  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     23  (`^#print axioms` in de-commented source; theorems=23)
  declaration scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.summary  [decl-dir(scratch-codex/persist-bprime)]
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   bp147_witness_Q_N=[], bp147_witness_Q_negN=[], bp147_witness_zero=[]
  BASIS (EXIT=0(declared), printed=23/23, inhabited_witness=3(axiom_free=3))
  MODULE_VERDICT BP147PortVoltageNoSublinear = PASS
------------------------------------------------------------------------------
MODULE CaseI97BandOneNoSelfLoop
  source      scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean  md5=fb24175f72a74becd2969de0eca61f06  [manifest(scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean)]
  log         research/gate-logs-2026-12-10-round33/CaseI97BandOneNoSelfLoop.lean.log  size=970 md5=5e4bc05f38c25808017476b2689f84c5
  printed     13  = 10 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 13 rows (rounded to `[]`)
  naive_count 10  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     13  (`^#print axioms` in de-commented source; theorems=13)
  declaration scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.summary  [decl-dir(scratch-codex/persist-d)]
  def:Prop    caseI97_family18_unproved(fake), caseI97_pred95_band1_defect_unfixed(fake)
  DEF_PROP all=2 bare=0 fake=2  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=0 + bare_real=0 + fake=2 (fake_param=0)
  witnesses   ci97_band1_inhabited=[]
  BASIS (EXIT=0(declared), printed=13/13, inhabited_witness=1(axiom_free=1))
  ! FAKE_OBLIGATION n=2 names=['caseI97_family18_unproved', 'caseI97_pred95_band1_defect_unfixed'] (body is literally `True`: a placeholder, NOT an open question; counted separately from real bare obligations; DEF_PROP all=2 bare=0 fake=2)
  MODULE_VERDICT CaseI97BandOneNoSelfLoop = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE Round143RankUsedBlankUnbounded
  source      scratch-codex/persist-c/Round143RankUsedBlankUnbounded.lean  md5=4b552b20d2f1a347b009ac637ce3b77e  [manifest(scratch-codex/persist-c/Round143RankUsedBlankUnbounded.lean)]
  log         research/gate-logs-2026-12-10-round33/Round143RankUsedBlankUnbounded.lean.log  size=1189 md5=bcf9bc4120b8885a3bef409d0405332e
  printed     15  = 5 `depends on axioms` + 10 `does not depend on any axioms`
  zero_axiom  10 of 15 rows (rounded to `[]`)
  naive_count 5  <-- the round-30 defect; it cannot see zero-axiom rows (under by 10)
  sorryAx     0  (log bytes only)
  targets     15  (`^#print axioms` in de-commented source; theorems=15)
  declaration scratch-codex/persist-c/Round143RankUsedBlankUnbounded.summary  [decl-dir(scratch-codex/persist-c)]
  def:Prop    r143_blank_linear_lower_open(bare), r143_asymptotic_open(bare)
  DEF_PROP all=2 bare=2 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=0 + bare_real=2 + fake=0 (fake_param=0)
  witnesses   r143_blank_witness_eight=[], r143_blank_witness_five=[], r143_blank_witness_four=[], r143_blank_witness_seven=[], r143_blank_witness_six=[], r143_step_by_one_witness=[], r143_step_zero_witness=[]
  BASIS (EXIT=0(declared), printed=15/15, inhabited_witness=7(axiom_free=7))
  ! DEF_PROP_OBLIGATION parameterised=[] bare=['r143_blank_linear_lower_open', 'r143_asymptotic_open'] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)
  MODULE_VERDICT Round143RankUsedBlankUnbounded = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE S110CandidateGeomDriveConjunct
  source      scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean  md5=b1d76523172a8d58c12157266a2d7b85  [manifest(scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean)]
  log         research/gate-logs-2026-12-10-round33/S110CandidateGeomDriveConjunct.lean.log  size=3356 md5=e77dec56c0676f072d9906147459862d
  printed     43  = 34 `depends on axioms` + 9 `does not depend on any axioms`
  zero_axiom  9 of 43 rows (rounded to `[]`)
  naive_count 34  <-- the round-30 defect; it cannot see zero-axiom rows (under by 9)
  sorryAx     0  (log bytes only)
  targets     43  (`^#print axioms` in de-commented source; theorems=43)
  declaration scratch-codex/persist-b/S110CandidateGeomDriveConjunct.summary  [decl-dir(scratch-codex/persist-b)]
  def:Prop    s110_driftPhase(parameterised)
  DEF_PROP all=1 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=1 = param_real=1 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   s110_witness_residue0['propext'], s110_witness_residue2['propext']
  BASIS (EXIT=0(declared), printed=43/43, inhabited_witness=2(axiom_free=0))
  ! DEF_PROP_OBLIGATION parameterised=['s110_driftPhase'] bare=[] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)
  ! DEF_PROP_CONVENTION declared=1 matched=ALL all=1 bare=0 fake=0 (declared counts parameterised predicate defs and/or fake `:= True` placeholders too; not a drift)
  MODULE_VERDICT S110CandidateGeomDriveConjunct = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE S111LayerTableShiftOrbit
  source      scratch-codex/persist-b/S111LayerTableShiftOrbit.lean  md5=acc15488685dd352a31f00e389453c60  [manifest(scratch-codex/persist-b/S111LayerTableShiftOrbit.lean)]
  log         research/gate-logs-2026-12-10-round33/S111LayerTableShiftOrbit.lean.log  size=1078 md5=e98142fc7c3bf7b69c19b7d22d9a5a1b
  printed     14  = 7 `depends on axioms` + 7 `does not depend on any axioms`
  zero_axiom  7 of 14 rows (rounded to `[]`)
  naive_count 7  <-- the round-30 defect; it cannot see zero-axiom rows (under by 7)
  sorryAx     0  (log bytes only)
  targets     14  (`^#print axioms` in de-commented source; theorems=14)
  declaration scratch-codex/persist-b/S111LayerTableShiftOrbit.summary  [decl-dir(scratch-codex/persist-b)]
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   s111_diagonal_witness=[]
  BASIS (EXIT=0(declared), printed=14/14, inhabited_witness=1(axiom_free=1))
  MODULE_VERDICT S111LayerTableShiftOrbit = PASS
------------------------------------------------------------------------------
TABLE (round 33)
  A302CutFreeDoublingBreak               PASS_PARTIAL  exit=0        printed=36        targets=36    zero_ax=6   naive=30  defProp=2(param=1 bare=1 fake=0) witness=7(afree=1) md5ok=yes
  A303CutFreeAsymptoticRatio             PASS          exit=0        printed=41        targets=41    zero_ax=3   naive=38  defProp=0(param=0 bare=0 fake=0) witness=4(afree=0) md5ok=yes
  BP147PortVoltageNoSublinear            PASS          exit=0        printed=23        targets=23    zero_ax=3   naive=20  defProp=0(param=0 bare=0 fake=0) witness=3(afree=3) md5ok=n/a
  CaseI97BandOneNoSelfLoop               PASS_PARTIAL  exit=0        printed=13        targets=13    zero_ax=3   naive=10  defProp=2(param=0 bare=0 fake=2) witness=1(afree=1) md5ok=n/a
  Round143RankUsedBlankUnbounded         PASS_PARTIAL  exit=0        printed=15        targets=15    zero_ax=10  naive=5   defProp=2(param=0 bare=2 fake=0) witness=7(afree=7) md5ok=n/a
  S110CandidateGeomDriveConjunct         PASS_PARTIAL  exit=0        printed=43        targets=43    zero_ax=9   naive=34  defProp=1(param=1 bare=0 fake=0) witness=2(afree=0) md5ok=yes
  S111LayerTableShiftOrbit               PASS          exit=0        printed=14        targets=14    zero_ax=7   naive=7   defProp=0(param=0 bare=0 fake=0) witness=1(afree=1) md5ok=yes
------------------------------------------------------------------------------
DEF_PROP (round-34 axis: fake obligations counted separately)
DEF_PROP_ITEM module=A302CutFreeDoublingBreak               DEF_PROP all=2 bare=1 fake=0
DEF_PROP_ITEM module=A303CutFreeAsymptoticRatio             DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=BP147PortVoltageNoSublinear            DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=CaseI97BandOneNoSelfLoop               DEF_PROP all=2 bare=0 fake=2
DEF_PROP_ITEM module=Round143RankUsedBlankUnbounded         DEF_PROP all=2 bare=2 fake=0
DEF_PROP_ITEM module=S110CandidateGeomDriveConjunct         DEF_PROP all=1 bare=0 fake=0
DEF_PROP_ITEM module=S111LayerTableShiftOrbit               DEF_PROP all=0 bare=0 fake=0
DEF_PROP all=7 bare=3 fake=2
DEF_PROP_MANIFEST_DETAIL all=7 = param_real=2 + bare_real=3 + fake=2 (fake_param=0); fake is a `:= True` placeholder, never an open question
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG=0
MISSING_LOG_MODULES=[]
RECORD_COMPLETE=yes
AGGREGATE_7: all_pass=3 partial=4 rejected=0 failed=0
GATE_VERDICT=PARTIAL_PRESENT
------------------------------------------------------------------------------
INPUT_SNAPSHOT (21 files consulted; re-verify with md5sum):
  c614f9e9fca8eb8a8e3c906b9a169749  research/gate-logs-2026-12-10-round33/A302CutFreeDoublingBreak.lean.log
  f709bc3fa2d77c59e92e69e3d046ce23  research/gate-logs-2026-12-10-round33/A303CutFreeAsymptoticRatio.lean.log
  59ce64162b3679c9e7ea5a688c9d3ffb  research/gate-logs-2026-12-10-round33/BP147PortVoltageNoSublinear.lean.log
  5e4bc05f38c25808017476b2689f84c5  research/gate-logs-2026-12-10-round33/CaseI97BandOneNoSelfLoop.lean.log
  bcf9bc4120b8885a3bef409d0405332e  research/gate-logs-2026-12-10-round33/Round143RankUsedBlankUnbounded.lean.log
  e77dec56c0676f072d9906147459862d  research/gate-logs-2026-12-10-round33/S110CandidateGeomDriveConjunct.lean.log
  e98142fc7c3bf7b69c19b7d22d9a5a1b  research/gate-logs-2026-12-10-round33/S111LayerTableShiftOrbit.lean.log
  3aaeeba697da365e5d3b49e5d700a9ff  scratch-codex/persist-a-width/A302CutFreeDoublingBreak.lean
  3bd8efea6d0c44833ddf2e98a716d010  scratch-codex/persist-a-width/A302CutFreeDoublingBreak.summary
  98a6f6692ff38ec6b49b65de643357f2  scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean
  3b60635a90c8dd83abedfaf9b5c2e216  scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.summary
  b1d76523172a8d58c12157266a2d7b85  scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean
  f279320ebcd553584f80e19817183f41  scratch-codex/persist-b/S110CandidateGeomDriveConjunct.summary
  acc15488685dd352a31f00e389453c60  scratch-codex/persist-b/S111LayerTableShiftOrbit.lean
  a49c775b97db0807f011729ad51aeb26  scratch-codex/persist-b/S111LayerTableShiftOrbit.summary
  51809aed43058298d97cbef45c1c2c36  scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.lean
  bc7d26c6c10936009487138d4e104183  scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.summary
  4b552b20d2f1a347b009ac637ce3b77e  scratch-codex/persist-c/Round143RankUsedBlankUnbounded.lean
  b813bb11e90bd3a43f082bab669b2b0d  scratch-codex/persist-c/Round143RankUsedBlankUnbounded.summary
  fb24175f72a74becd2969de0eca61f06  scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.lean
  ca9ad2f15ea2a6ad0130268d7c9d78d2  scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.summary
INPUT_SNAPSHOT_MD5=5c9ffdc0e6260643a4f7e6ece4be1eaa
------------------------------------------------------------------------------
AST_AUDIT tool=scripts/gate_round34.py md5=41d6c1c2a5bcdde42900c78baaaf621a lines=2866
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted; the Lead's transcribed numbers are never reused -- every count on this page was re-derived from bytes by this run.
LEDGER_NOTE: line counts a human copied are checkable only by `--ledger-remeasure`; this audit does not re-measure the source line counts of modules, it audits records.
```

Reading: 7 modules, `MISSING_LOG=0`, `GATE_VERDICT=PARTIAL_PRESENT` (3 `PASS`, 4
`PASS_PARTIAL`, 0 `REJECTED`, 0 `FAIL`), exit 1 because the aggregate is not
`ALL_PASS` — a result, not a tool error. `DEF_PROP all=7 bare=3 fake=2`:
the two fakes are exactly `CaseI97`'s `:= True` pair, and `CaseI97`'s block
carries the new `FAKE_OBLIGATION` reason while its verdict stays `PASS_PARTIAL`.

---

## 5. Round 34's own archive — `--archive-check` (full stdout, exit 1)

```
ROUND_RESOLVED=34 (source=flag)
ARCHIVE_CHECK archive=research/gate-logs-2026-12-10-round34 modules=7
ARCHIVE_EXISTS=yes
ARCHIVE_CHECK_RULE: a module's log is `<M>.log` or `<M>.lean.log` in the archive; bytes are never borrowed from another round
MISSING_LOG_ITEM module=A304CutFreeClosedFormEight expected=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.log alt=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log
MISSING_LOG_ITEM module=A304bCutFreeTransferMatrix expected=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.log alt=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.log
MISSING_LOG_ITEM module=A305CutFreeEqualityRegion expected=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.log alt=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.log
MISSING_LOG_ITEM module=S112CandidateGeomResidueZeroCriterion expected=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.log alt=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.log
MISSING_LOG_ITEM module=BP148PortVoltageFiberCardinality expected=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.log alt=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.log
MISSING_LOG_ITEM module=Round144RankUsedLadderSixSevenEight expected=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.log alt=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.log
MISSING_LOG_ITEM module=CaseI98Family19ClauseTable expected=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.log alt=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.lean.log
LOG_PRESENT=0
LOG_EMPTY=0
MISSING_LOG=7
MISSING_DECL=7 (informational; a missing `.summary` is NOT a missing log)
ARCHIVE_CHECK_VERDICT=INCOMPLETE
```

`MISSING_LOG=7`: the seven lane logs do not exist yet. This is the **correct**
answer for an archive that is currently a `README.md` and nothing else, and it
is exactly the number round 33 printed for round 32 after the fact. A missing
record is never back-filled, never inferred from a sibling round, and never
reported as a failure.

## 6. Round-34 `--all` (full stdout, exit 1)

```
==============================================================================
GATE_ROUND34 AUDIT -- round=34 (read-only, no Lean run)
REPO=/root/langtonsant
ARCHIVE=research/gate-logs-2026-12-10-round34 (exists=yes)
DECL_DIRS=research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (declarations only; EXIT is never observed)
PRINTED_RULE: lines matching 'depends on axioms' OR 'does not depend on any axioms'
TARGETS_RULE: lines matching '^#print axioms' in the comment-stripped source
==============================================================================
ARCHIVE_FILES=1
ARCHIVE_BY_KIND {'DOC': 1}
ARCHIVE_SUBJECTS=0 []
ARCHIVE_LOG_SUBJECTS=0 []
------------------------------------------------------------------------------
MANIFEST (round 34, 7 modules)
------------------------------------------------------------------------------
MODULE A304CutFreeClosedFormEight
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=A304CutFreeClosedFormEight expected=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.log alt=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT A304CutFreeClosedFormEight = REJECTED
------------------------------------------------------------------------------
MODULE A304bCutFreeTransferMatrix
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=A304bCutFreeTransferMatrix expected=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.log alt=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT A304bCutFreeTransferMatrix = REJECTED
------------------------------------------------------------------------------
MODULE A305CutFreeEqualityRegion
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=A305CutFreeEqualityRegion expected=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.log alt=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT A305CutFreeEqualityRegion = REJECTED
------------------------------------------------------------------------------
MODULE S112CandidateGeomResidueZeroCriterion
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=S112CandidateGeomResidueZeroCriterion expected=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.log alt=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT S112CandidateGeomResidueZeroCriterion = REJECTED
------------------------------------------------------------------------------
MODULE BP148PortVoltageFiberCardinality
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=BP148PortVoltageFiberCardinality expected=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.log alt=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT BP148PortVoltageFiberCardinality = REJECTED
------------------------------------------------------------------------------
MODULE Round144RankUsedLadderSixSevenEight
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=Round144RankUsedLadderSixSevenEight expected=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.log alt=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT Round144RankUsedLadderSixSevenEight = REJECTED
------------------------------------------------------------------------------
MODULE CaseI98Family19ClauseTable
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=CaseI98Family19ClauseTable expected=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.log alt=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` in research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d
  MODULE_VERDICT CaseI98Family19ClauseTable = REJECTED
------------------------------------------------------------------------------
TABLE (round 34)
  A304CutFreeClosedFormEight             REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  A304bCutFreeTransferMatrix             REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  A305CutFreeEqualityRegion              REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  S112CandidateGeomResidueZeroCriterion  REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  BP148PortVoltageFiberCardinality       REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  Round144RankUsedLadderSixSevenEight    REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  CaseI98Family19ClauseTable             REJECTED      exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
------------------------------------------------------------------------------
DEF_PROP (round-34 axis: fake obligations counted separately)
DEF_PROP_ITEM module=A304CutFreeClosedFormEight             DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=A304bCutFreeTransferMatrix             DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=A305CutFreeEqualityRegion              DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=S112CandidateGeomResidueZeroCriterion  DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=BP148PortVoltageFiberCardinality       DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=Round144RankUsedLadderSixSevenEight    DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=CaseI98Family19ClauseTable             DEF_PROP all=0 bare=0 fake=0
DEF_PROP all=0 bare=0 fake=0
DEF_PROP_MANIFEST_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0); fake is a `:= True` placeholder, never an open question
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG_ITEM module=A304CutFreeClosedFormEight expected=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.log alt=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log
MISSING_LOG_ITEM module=A304bCutFreeTransferMatrix expected=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.log alt=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.log
MISSING_LOG_ITEM module=A305CutFreeEqualityRegion expected=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.log alt=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.log
MISSING_LOG_ITEM module=S112CandidateGeomResidueZeroCriterion expected=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.log alt=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.log
MISSING_LOG_ITEM module=BP148PortVoltageFiberCardinality expected=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.log alt=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.log
MISSING_LOG_ITEM module=Round144RankUsedLadderSixSevenEight expected=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.log alt=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.log
MISSING_LOG_ITEM module=CaseI98Family19ClauseTable expected=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.log alt=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.lean.log
MISSING_LOG=7
MISSING_LOG_MODULES=['A304CutFreeClosedFormEight', 'A304bCutFreeTransferMatrix', 'A305CutFreeEqualityRegion', 'S112CandidateGeomResidueZeroCriterion', 'BP148PortVoltageFiberCardinality', 'Round144RankUsedLadderSixSevenEight', 'CaseI98Family19ClauseTable']
RECORD_COMPLETE=no
AGGREGATE_7: all_pass=0 partial=0 rejected=7 failed=0
GATE_VERDICT=REJECTED_PRESENT
------------------------------------------------------------------------------
INPUT_SNAPSHOT (0 files consulted; re-verify with md5sum):
INPUT_SNAPSHOT_MD5=d41d8cd98f00b204e9800998ecf8427e
------------------------------------------------------------------------------
AST_AUDIT tool=scripts/gate_round34.py md5=41d6c1c2a5bcdde42900c78baaaf621a lines=2866
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted; the Lead's transcribed numbers are never reused -- every count on this page was re-derived from bytes by this run.
LEDGER_NOTE: line counts a human copied are checkable only by `--ledger-remeasure`; this audit does not re-measure the source line counts of modules, it audits records.
```

Reading: `GATE_VERDICT=REJECTED_PRESENT`, `MISSING_LOG=7`, every module
`REJECTED` with three named reasons (`MISSING_LOG`, `SOURCE_UNRESOLVED`,
`NO_DECLARATION`) — i.e. *nothing has been claimed and nothing is assumed*.
`DEF_PROP all=0 bare=0 fake=0` because there is no source to scan yet; the axis
is present and zero, not silently omitted.

---

## 7. What this tool still does not do

* **It does not compile.** Therefore a `PASS` here never certifies a build; only
  the Lead's own `lean` run does that, and its log is the artifact this tool
  audits.
* **It does not judge axiom policy.** It counts rows and names; whether
  `[propext, Quot.sound]` is allowed is a repository decision recorded elsewhere.
* **It does not prove anything**, and no line of it should be quoted as a
  mathematical statement.
* **It does not re-measure a source's line count during `--all`.** That is
  `--ledger-remeasure`'s job, deliberately separate, so a ledger check can never
  be confused with a gate verdict.
* **`native_decide` leaves**: the tool flags *absence* of `native_decide` in the
  de-commented source; it cannot and does not certify that a proof avoided the
  compiler's trust base at runtime.

*Did not compile anything. Does not claim any theorem is true.*
