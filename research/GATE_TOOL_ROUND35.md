FILE=scripts/gate_round35.py LANE=F8 ROUND=35
md5=4a5348a662455fe9972ee3b43baa1a8d
lines=3261 (`wc -l`; the round-34 formula would print 3262)
bytes=150987

# GATE_TOOL_ROUND35

Round-35 lane F8. `scripts/gate_round35.py` is an **incremental evolution** of
`scripts/gate_round34.py` (which stays byte-unchanged, md5
`41d6c1c2a5bcdde42900c78baaaf621a`, 2865 lines): same architecture, same
interface. **One token is fixed and one rule is changed**; nothing round 34
already printed was renamed or removed.

| item | value |
| :--- | :--- |
| tool | `scripts/gate_round35.py` |
| tool md5 | `4a5348a662455fe9972ee3b43baa1a8d` |
| tool lines | 3261 `wc -l`, 150987 bytes |
| self-test | **`SELFTEST_PASS=108/108`** (`SELFTEST_POS=59/59`, `SELFTEST_NEG=49/49`), exit 0 |
| record integrity | `SELFTEST_RECORDS_PER_CASE=1` (records=108 cases=108 distinct=108) |
| artifact | `SELFTEST_ENCODES_ARTIFACT=0`, **six** mutation probes (m6 is new and probes the new rule in both directions) |
| AST audit | `AST_AUDIT_SUBPROCESS_CALLS=0`, `AST_AUDIT_OUTSIDE_COMPILE_HELPER=0`, `SUBPROCESS_IMPORTED=False`, `NETWORK_IMPORTS=none` |
| line rule | `AST_AUDIT ... lines=3261` = `wc -l` = newline BYTES (**fixed**; round 34 printed 3262 for the same file) |
| round-34 `--all` | `GATE_VERDICT=ALL_PASS` (7 PASS, 0 partial), exit **0** |
| round-33 `--all` | `GATE_VERDICT=PARTIAL_PRESENT` (6 PASS + 1 PASS_PARTIAL), exit **1** — the single partial is the module with the two `:= True` fakes |
| round-34 `--archive-check` | `MISSING_LOG=0`, `COMPLETE`, exit **0** |
| round-35 `--archive-check` | `MISSING_LOG=6`, `INCOMPLETE`, exit **1** — measured, never back-filled |
| `--ledger-remeasure` | 1 MATCH, 1 MISMATCH (`500` claimed vs **441** measured, `-59`), 1 NO_EXPECTED → exit **1** |
| `--fix-move` | dry by default: `MOVE_ELIGIBLE=1`, `DIR_UNCHANGED=yes`, exit 0; apply twice on a copy → run 2 moves 0, digest identical |

Full stdout of every run, with `cmd; echo $?` exit codes, is archived in
`research/gate-logs-2026-12-10-round35/gate_round35.selftest.log`
(md5 `63dc7348fa4f27424ae7ebc559e0f174`, 929 lines) and summarised in
`research/gate-logs-2026-12-10-round35/gate_round35.summary.md`.

---

## 0. SCOPE — read this before any number below

> **did not compile anything / does not claim any theorem is true**

* The tool **never starts a process**: it does not import `subprocess`, and does
  not call `lake`, `lean` or any `.olean` producer. Asserted on its own source
  by `AST_AUDIT_SUBPROCESS_CALLS=0`, `AST_AUDIT_OUTSIDE_COMPILE_HELPER=0`,
  `SUBPROCESS_IMPORTED=False`, plus the negative controls
  `neg_ast_no_subprocess_in_this_tool` and
  `neg_ast_no_subprocess_outside_a_compile_helper`.
* It **decides no mathematics**. `PASS` means *"the archived record is
  internally consistent and auditable"*. It never means *"the theorem is
  true"*. `#print axioms` rows are counted from log **bytes**; whether an axiom
  list is *acceptable* is the Lead's policy, not this tool's verdict.
* It **never treats an `.olean` as evidence**
  (`neg_olean_present_is_not_evidence`: a module with a compiled object and no
  log is still `MISSING_LOG`, and the reason strings contain no `.olean`
  mention).
* It **never reuses a transcribed number**: every count printed by `--all` is
  re-derived from bytes in the same run, and a lane's `.summary` claim that
  disagrees is reported as a `*_DRIFT` reason
  (`neg_lane_claim_is_not_observation`: a summary claiming `printed=99` over a
  two-row log still prints the measured 2 and the verdict `REJECTED`).
* It does **no network access**: `NETWORK_IMPORTS=none` and the control
  `neg_ast_no_network_import_in_this_tool`.
* A `FLAG` is **not** a pass of the flagged item and **not** a failure of the
  module: it is a fact about the record, printed with the names that produced
  it, that deliberately does not move the verdict (see §1.3).

Trust boundary, stated exactly: the audit trusts (1) the bytes of the archived
logs/summaries it is pointed at, (2) the bytes of the sources, (3) its own
recount. It does not trust the compiler, the Lead's table, the lane's
self-report, or the presence of build artifacts. A `PASS` from this tool is
**not** a proof that a module compiles.

---

## 1. The three round-35 items

### 1.1 Item (1) — the `AST_AUDIT lines=` off-by-one (one token)

Round 34 measured its own length with

```python
n_lines = len(own.split("\n"))          # round 34, self_audit()
```

`str.split("\n")` returns **one piece more** than the number of newlines for
any file ending in a newline, so a 2865-line tool printed `lines=2866`.
`wc -l` counts newline BYTES. The token is now

```python
blob = open(os.path.abspath(__file__), "rb").read()
...
n_lines = blob.count(b"\n")             # round 35 == wc -l
n_lines_split = len(own.split("\n"))    # the round-34 value, kept for scoring
```

and the block prints both, so the delta is visible instead of silent:

```
AST_AUDIT tool=scripts/gate_round35.py md5=4a5348a662455fe9972ee3b43baa1a8d lines=3261 bytes=150987
AST_AUDIT_LINES_RULE: lines = count of `\n` BYTES = `wc -l` (round 34 printed 3262 here, from `len(src.split(chr(10)))`)
```

Two self-test cases pin it in both directions, so the defect cannot come back
silently and the fix cannot be "achieved" by dropping the number:

| case | expectation | meaning |
| :--- | :--- | :--- |
| `pos_ast_lines_is_wc_l` | `lines=3261 bytes=150987` computed from `blob.count(b"\n")` inside the case | the printed number **is** `wc -l` |
| `neg_round34_lines_was_one_too_many` | `delta=1` | the round-34 formula is exactly one larger, always |

The same ruler is now used by `--scan` (which prints `lines=<wc -l> (wc -l;
split pieces=<split>)`) and was already used by `--ledger-remeasure`
(`LEDGER_RULE: lines = newline BYTES`). One convention, one place.

### 1.2 Item (2) — `SELFTEST_PASS=<P>/<P+N>` is kept

Unchanged from round 34 and asserted:

```
SELFTEST_POS=59/59
SELFTEST_NEG=49/49
SELFTEST_PASS=108/108
SELFTEST_FORMAT=PASS=108/DENOM=108 (denominator is P+N=59+49=108, not the numerator)
SELFTEST_CASES=108 POSITIVE=59 NEGATIVE=49 DISTINCT_NAMES=108
SELFTEST_RECORDS_PER_CASE=1 (records=108 cases=108 distinct=108)
```

`SELFTEST_PASS` numerator and denominator are built from **different
expressions** (`good` vs `len(cases)`), and `SELFTEST_RECORDS_PER_CASE=1`
asserts `len(records) == len(cases) == len(distinct names)`, so 108 case lines
can never be counted as 107 or 109.

### 1.3 Item (3) — THE RULE CHANGE: `FAKE_OBLIGATION` vs a real `def : Prop`

#### The defect round 34 shipped

Round 34 counted `def ... : Prop` bodies and split them into `fake` / `real`,
but **both still bumped `PASS_PARTIAL`**. The consequence, on the round-33
archive, is visible in the round-34 document itself: `A302`, `Round143` and
`S110` were `PASS_PARTIAL` *solely* because they declare, correctly and
explicitly, what they did **not** prove. The cheapest way for such a lane to
reach `PASS` is to delete the disclaimer. That is a gate that rewards
dishonesty, and it is wrong in the expensive direction.

#### The two inputs, separated

Round 35 computes two independent quantities inside `audit_module` and feeds
them through two different paths:

```
VERDICT_INPUT fake_obligation     -> verdict-affecting: PASS_PARTIAL
VERDICT_INPUT stated_obligation   -> FLAG only: verdict UNCHANGED
```

| input | what it counts | effect on the verdict | printed as |
| :--- | :--- | :--- | :--- |
| `fake_obligation` | `def … : Prop := True` (body collapses to exactly `True`) | **lowers to `PASS_PARTIAL`** | `! FAKE_OBLIGATION n=… names=[…]` (a *reason*) |
| `stated_obligation` | every other `def … : Prop` (real statement, unasserted) | **none** | `* FLAG DEF_PROP_STATED n=… parameterised=[…] bare=[…]` |

`bump(...)` appends a reason **and** can raise severity; `flags.append(...)`
does neither. The module block prints both inputs on their own lines, and
`--all` prints `DEF_PROP_VERDICT_SPLIT`:

```
DEF_PROP_VERDICT_SPLIT fake_verdict_input=2 stated_flag_input=5 (fake -> PASS_PARTIAL; stated -> FLAG, verdict unchanged)
```

#### The criterion, exactly

Let `D` be a declaration found by the structural scanner with keyword `def` or
`abbrev` whose **type text is exactly `Prop`** (the text after the *last*
depth-0 `:` of the head, so `(h : Prop)` binders cannot contaminate it — this is
the arity-aware part). Let `body(D)` be the text after the first depth-0 `:=`,
stopped at a blank line or at the next top-level declaration, with all
whitespace removed.

```
fake(D)  ⟺  body(D) == "True"          -- literally the constant True
real(D)  ⟺  not fake(D)                -- anything else
param(D) ⟺  a binder group (  {  [  between the name and the type colon
```

* `fake ∧ param` counts as `fake_param`: it does **not** inflate `param_real`
  (`neg_arity_and_fake_are_independent_axes`: `fake_param=1 fake_bare=0`).
* `all = param_real + bare_real + fake`, printed every time
  (`DEF_PROP_DETAIL`), so `all` can never silently disagree with its parts.

#### Counterexamples — the cases that decide whether the criterion is honest

These must stay **REAL** (flag-only), because a looser detector would swallow
them and a lane's real open question would silently become "no obligation":

| source | why it is real | expected |
| :--- | :--- | :--- |
| `def conj : Prop := True ∧ False` | a contradiction is a *statement* (a false one) | real |
| `def truish : Prop := True = True` | an equation, not the constant | real |
| `def decided : Prop := by trivial` | a proof, not a placeholder | real |
| `def not_literal : Prop := Truth` | different identifier | real |
| `def s_open : Prop := forall n : Nat, n = n` | genuine `∀`-statement | real (bare) |
| `def a298_MatchAtUniform (k : Nat) (p : Row) : Prop := …` | predicate definition | real (param) |
| `def x : Prop := (True)` | collapses to `(True)` ≠ `True` | real — **deliberately** |

That last row is a stated narrowness, not an accident: the detector is
*literal*, and anything it fails to recognise as fake is counted as **real**,
i.e. it is biased toward over-reporting obligations, never toward hiding one.
`(True)` therefore costs a flag, not a silence.

And these must be **FAKE** (verdict input):

| source | expected |
| :--- | :--- |
| `def unproved_thing : Prop := True` | `DEF_PROP all=1 bare=0 fake=1` |
| `def planted_fake (n : Nat) : Prop := True` | `fake_param=1`, `param_real` unchanged |
| `caseI97_family18_unproved` (real file, line 208) | `fake=True` |
| `caseI97_pred95_band1_defect_unfixed` (real file, line 212) | `fake=True` |

Real-file pins that must not be smeared by the same label: `s106_open`
(line 199, `fake=False`) and `a298_MatchAtUniform` (line 66, `params=True
fake=False`), cases `neg_reg_bare_s106_open` and
`neg_reg_parameterised_a298_MatchAtUniform`.

#### What the change does to the same bytes (round 33 and round 34)

| module | real `def : Prop` | fake | round-34 verdict | round-35 verdict |
| :--- | :-: | :-: | :--- | :--- |
| `A302CutFreeDoublingBreak` | 2 (1 param, 1 bare) | 0 | `PASS_PARTIAL` | **`PASS`** + flag |
| `Round143RankUsedBlankUnbounded` | 2 (2 bare) | 0 | `PASS_PARTIAL` | **`PASS`** + flag |
| `S110CandidateGeomDriveConjunct` | 1 (param) | 0 | `PASS_PARTIAL` | **`PASS`** + flag |
| `CaseI97BandOneNoSelfLoop` | 0 | **2** | `PASS_PARTIAL` | **`PASS_PARTIAL`** (unchanged: the fake *is* the input) |
| round-33 aggregate | 5 | 2 | `PARTIAL_PRESENT` 3/4 | `PARTIAL_PRESENT` **6/1** |
| round-34 aggregate | 7 | 0 | not auditable then | **`ALL_PASS` 7/7** |

The point is not that more modules pass. The point is *which* ones stopped
mattering: the three that only ever said "here is what we did not prove" now
pass with the statement still on the record and visible in `FLAG_ITEM`, whereas
`CaseI97` — the module that advertises two open questions and holds `True` —
is still `PASS_PARTIAL`.

**`PASS` + flag ≠ discharged.** No obligation is closed by this change; the
flag names it, `DEF_PROP_VERDICT_SPLIT` counts it, and the Lead's policy — not
this tool — decides whether an open `def : Prop` blocks a lane's closeout.

#### The bookkeeping line moved to the flag side too

`DEF_PROP_CONVENTION` (a lane's `def:Prop=N` matching the ALL convention rather
than the BARE one) is about **real** declarations, so it is now a flag: if it
stayed a downgrade, a real obligation would sneak back into the verdict through
the declaration's counting convention. `DEF_PROP_DRIFT` (**neither** convention
matches) stays `REJECTED`, because that is a genuine inconsistency between two
records, not a convention.

#### The mutation probe that proves the split is not fitted

The self-test's artifact probe is a *mutation* probe: it does not compare a
mutated audit against a hardcoded verdict, it compares it against the
unmutated audit of the same record. Two probes now bite in opposite directions:

```
ARTIFACT_PROBE mutant_planted_fake_obligation=PASS_PARTIAL{DEF_PROP all=1 bare=0 fake=1 FAKE_OBLIGATION n=1 names=['planted_fake'] (body is literally
ARTIFACT_PROBE mutant_planted_real_obligation=PASS{DEF_PROP all=1 bare=1 fake=0 DEF_PROP_STATED n=1 parameterised=[] bare=['planted_real'] (r
```

* plant `def planted_fake : Prop := True` → fake count **0 → 1**, verdict
  `PASS → PASS_PARTIAL`;
* plant `def planted_real : Prop := forall n, n = n` → fake count **stays 0**,
  verdict **stays PASS**, and a `DEF_PROP_STATED` flag appears.

A tool "fixed" by hardcoding *`def : Prop` ⇒ `PASS`* passes m6 and fails m5; a
tool left as round 34 passes m5 and fails m6. Only two genuinely separate axes
pass both, which is why `SELFTEST_ENCODES_ARTIFACT=0` is not self-congratulation
here.

---

## 2. Smaller round-35 changes (all additive)

| change | why | pinned by |
| :--- | :--- | :--- |
| `trustCompiler` joins the de-commented forbidden scan (`\btrustCompiler\b`) | it is the same species of escape hatch as `Lean.ofReduceBool`: it moves the trusted base onto the compiler. It occurs in the **header prose** of 60-odd modules here (`no Lean.trustCompiler`), which is why the scan runs on de-commented code | `pos_trustCompiler_in_code`, `neg_trustCompiler_in_header_prose_is_not_a_hit` |
| a module with no log gets the verdict **`MISSING_LOG`** instead of being folded into `REJECTED` | the four required verdict names are `PASS`, `PASS_PARTIAL`, `REJECTED`, `MISSING_LOG`; severity is unchanged (`SEV[MISSING_LOG]=2`, still counted in `rejected=`) but the NAME now says what happened | `pos_a_missing_log_is_named_with_path`, `pos_a_missing_log_is_not_reported_as_a_failure` (also asserts `severity=2`), `neg_olean_present_is_not_evidence` |
| a declaration may be `<M>.summary` **or** `<M>.lean.summary` | round 34's own archive shipped six of seven declarations under the second spelling; a tool that only looks for the first printed six phantom `NO_DECLARATION`s and invented six `EXTRA_SUBJECTS` named `<M>.lean` | `pos_decl_found_under_lean_summary_spelling`, `neg_lean_summary_is_one_subject_not_two` |
| a declaration may write `EXIT = 0` **or** `EXIT: 0`, and the spelling is reported (`exit_spelling=`) | round 34's `A305` and round 35's `S113` both wrote `EXIT: 0`; rejecting a record over a colon is the "looks like a failure inside a gate log" hazard, not an audit | `pos_exit_spelling_equals_is_declared`, `pos_exit_spelling_colon_is_declared`; a summary with neither is still `NO_EXIT_DECLARED` (`pos_summary_without_EXIT_line_is_REJECTED`) |
| `--fix-move` is **dry by default**, `--apply` opts in, and a dry run exits 0 but must print `DIR_UNCHANGED=yes` | a mode that relocates records must be asked twice | `pos_fixmove_dry_run_reports_work_but_moves_nothing`, `neg_fixmove_dry_run_is_the_default_in_main` (drives `main()` itself and compares directory digests) |
| `MISFILED_REMAINING` during a dry run now says it equals `MOVE_ELIGIBLE` | round 34 printed `MISFILED_REMAINING=2` in the same block as "nothing was moved", which reads like a contradiction | `print_fix_move` |

Retained from round 33/34 unchanged: the `MISSING_LOG` section and
`MISSING_LOG_ITEM module=… expected=… alt=…` lines, the `ARCHIVE_BY_KIND` /
`ARCHIVE_SUBJECTS` / `EXTRA_SUBJECTS_PRESENT_NOT_IN_MANIFEST` blocks, the
`TABLE`, the `INPUT_SNAPSHOT` (md5 of every file consulted), the zero-axiom
double row rule with its `naive_count` counter-example, the `sorryAx` from log
bytes only, and `AST_AUDIT`.

---

## 3. Interface (superset of round 34 — nothing removed)

| flag | meaning |
| :--- | :--- |
| `--all` | audit every module of the selected manifest; per-module blocks, table, `DEF_PROP` block with `DEF_PROP_VERDICT_SPLIT` and `FLAG_ITEM` lines, completeness block, aggregate, input snapshot, `AST_AUDIT` |
| `--selftest`, `--self-test` | run the 108-case self-test (optionally followed by `--all`) |
| `--selftest-only` | run only the self-test |
| `--archive-check` | print `MISSING_LOG=<n>` plus one `MISSING_LOG_ITEM module=… expected=… alt=…` per missing log; exit 1 if any log is missing or empty; **never back-fills** |
| `--modules M1,M2,…` | override the manifest |
| `--module M` | audit exactly one module |
| `--round {31,32,33,34,35}` | select a manifest; default is inferred from the `--archive` basename (`…-round35` → 35), else **35** (`ROUND_RESOLVED=<k> (source=flag\|archive-name\|default)`) |
| `--archive DIR`, `--decl-dir D[,D2,…]` | archive and declaration search paths |
| `--ledger-remeasure [FILE …]` | re-measure `wc -l` (newline bytes), bytes, md5; print `MATCH`/`MISMATCH`/`NO_EXPECTED` per file and `LEDGER_MISMATCH=<n>`; exit 1 when `n > 0` |
| `--ledger-manifest FILE` | the same manifest via a named flag (`--manifest FILE` is the alias **in ledger mode**) |
| `--fix-move [--apply] [--dry-run] [--min-age S]` | relocate non-manifest records; **dry by default**; `--manifest a,b,c` here is the comma list of subjects |
| `--scan FILE`, `--strip FILE`, `--table`, `--json` | unchanged in meaning; `--scan` prints `lines=<wc -l> (wc -l; split pieces=<split>)` and `DEF_PROP all=… bare=… fake=…` |

Exit codes: `--selftest` 0 iff `SELFTEST=OK`; `--all` 0 iff the aggregate is
`ALL_PASS` (any other aggregate is a *result*, not a tool error, and exits 1);
`--archive-check` 1 iff `MISSING_LOG > 0` or a log is empty;
`--ledger-remeasure` 1 iff `LEDGER_MISMATCH > 0`; `--fix-move` 0 unless a dry
run changed the directory (it never does).

Per-module verdict names: `PASS`, `PASS_PARTIAL`, `MISSING_LOG`, `REJECTED`,
`FAIL` (`FAIL` is retained from rounds 33/34 for a real record failure —
forbidden token, `EXIT` declared nonzero, `sorryAx` in the log, md5 drift,
printed ≠ targets — and is the only name that raises the aggregate to `FAIL`).
Aggregates: `ALL_PASS`, `PARTIAL_PRESENT`, `REJECTED_PRESENT`, `FAIL`.

Round-35 manifest (`ROUND35_MODULES`) is transcribed from
`research/gate-logs-2026-12-10-round35/README.md` (A306, A307, S113, Round145,
CaseI99, BP149, CaseI100) — the archive the Lead created *before* dispatch. A
cited source path is a **claim**: the tool re-verifies existence and prints
`SOURCE_UNRESOLVED` when the lane has not written it yet.

---

## 4. Self-test — full stdout

`python3 scripts/gate_round35.py --selftest` (exit **0**):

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
case=pos_trustCompiler_in_code kind=PASS expected=hits=['Lean.trustCompiler'] def:Prop=[] got=hits=['Lean.trustCompiler'] def:Prop=[]
case=neg_trustCompiler_in_header_prose_is_not_a_hit kind=PASS expected=hits=[] def:Prop=[] got=hits=[] def:Prop=[]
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
case=pos_a_missing_log_is_named_with_path kind=PASS expected=verdict=MISSING_LOG names_module=True both_paths=True got=verdict=MISSING_LOG names_module=True both_paths=True
case=pos_a_missing_log_is_not_reported_as_a_failure kind=PASS expected=verdict=MISSING_LOG missing_log=True failure_reasons=0 severity=2 got=verdict=MISSING_LOG missing_log=True failure_reasons=0 severity=2
case=neg_a_archive_check_complete_is_zero kind=PASS expected=missing=0 empty=0 complete=True got=missing=0 empty=0 complete=True
case=pos_a_archive_check_counts_missing_and_empty kind=PASS expected=missing=1 empty=1 states=['OK', 'MISSING_LOG', 'EMPTY_LOG'] got=missing=1 empty=1 states=['OK', 'MISSING_LOG', 'EMPTY_LOG']
case=pos_md5_drift_is_FAIL kind=PASS expected=verdict=FAIL md5_drift=True got=verdict=FAIL md5_drift=True
case=pos_no_declaration_is_REJECTED kind=PASS expected=verdict=REJECTED no_declaration=True got=verdict=REJECTED no_declaration=True
case=pos_summary_without_EXIT_line_is_REJECTED kind=PASS expected=verdict=REJECTED no_exit_declared=True got=verdict=REJECTED no_exit_declared=True
case=pos_EXIT_nonzero_is_FAIL kind=PASS expected=verdict=FAIL exit_reason=True got=verdict=FAIL exit_reason=True
case=pos_exit_spelling_equals_is_declared kind=PASS expected=exit=0 no_exit_reason=False got=exit=0 no_exit_reason=False
case=pos_exit_spelling_colon_is_declared kind=PASS expected=exit=0 no_exit_reason=False got=exit=0 no_exit_reason=False
case=pos_printed_below_targets_is_FAIL kind=PASS expected=verdict=FAIL printed=2 targets=3 unprinted=True got=verdict=FAIL printed=2 targets=3 unprinted=True
case=pos_zero_axiom_drift_is_REJECTED kind=PASS expected=verdict=REJECTED drift_reason=True got=verdict=REJECTED drift_reason=True
case=pos_parameterised_obligation_is_FLAG_ONLY kind=PASS expected=verdict=PASS stated_flag=True verdict_inputs=0/1 got=verdict=PASS stated_flag=True verdict_inputs=0/1
case=neg_real_obligation_never_downgrades_the_verdict kind=PASS expected=verdict_in_verdict_enum=True is_partial=False got=verdict_in_verdict_enum=True is_partial=False
case=neg_real_bare_obligation_is_flag_not_partial kind=PASS expected=verdict=PASS flags=1 fake=0 got=verdict=PASS flags=1 fake=0
case=pos_fake_obligation_is_its_own_reason kind=PASS expected=verdict=PASS_PARTIAL fake_reason=True DEF_PROP all=1 bare=0 fake=1 verdict_input=1/0 got=verdict=PASS_PARTIAL fake_reason=True DEF_PROP all=1 bare=0 fake=1 verdict_input=1/0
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
case=neg_olean_present_is_not_evidence kind=PASS expected=verdict=MISSING_LOG missing_log=True olean_mentions=0 got=verdict=MISSING_LOG missing_log=True olean_mentions=0
case=neg_olean_and_log_are_different_records kind=PASS expected=state=MISSING_LOG got=state=MISSING_LOG
case=neg_missing_log_is_never_borrowed_from_a_sibling_round kind=PASS expected=missing=1 state=MISSING_LOG got=missing=1 state=MISSING_LOG
case=neg_lane_claim_is_not_observation kind=PASS expected=printed=2 verdict=REJECTED drift=True got=printed=2 verdict=REJECTED drift=True
case=neg_clean_log_no_sorryAx_no_error kind=PASS expected=sorryAx=0 printed=2 errors=0 got=sorryAx=0 printed=2 errors=0
case=neg_stripper_exact kind=PASS expected=code_clean=True kept_def=True kept_theorem=True block=1 line=2 string=1 char=1 got=code_clean=True kept_def=True kept_theorem=True block=1 line=2 string=1 char=1
case=neg_stripper_preserves_offsets kind=PASS expected=len_equal=True newlines_at_same_offsets=True got=len_equal=True newlines_at_same_offsets=True
case=neg_ast_no_subprocess_in_this_tool kind=PASS expected=parsed=True findings=0 subprocess_imported=False got=parsed=True findings=0 subprocess_imported=False
case=neg_ast_no_subprocess_outside_a_compile_helper kind=PASS expected=outside=0 got=outside=0
case=neg_ast_no_network_import_in_this_tool kind=PASS expected=network=[] got=network=[]
case=neg_md5_of_this_tool_stable_across_two_reads kind=PASS expected=md5=4a5348a662455fe9972ee3b43baa1a8d got=md5=4a5348a662455fe9972ee3b43baa1a8d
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
case=pos_ast_lines_is_wc_l kind=PASS expected=lines=3261 bytes=150987 got=lines=3261 bytes=150987
case=neg_round34_lines_was_one_too_many kind=PASS expected=delta=1 got=delta=1
case=pos_defprop_arity_aware_counts kind=PASS expected=all=5 param_real=3 bare_real=1 fake=1 got=all=5 param_real=3 bare_real=1 fake=1
case=neg_arity_and_fake_are_independent_axes kind=PASS expected=fake_param=1 fake_bare=0 got=fake_param=1 fake_bare=0
case=pos_decl_found_under_lean_summary_spelling kind=PASS expected=verdict=PASS decl=LeanSum.lean.summary no_decl_reason=False got=verdict=PASS decl=LeanSum.lean.summary no_decl_reason=False
case=neg_lean_summary_is_one_subject_not_two kind=PASS expected=kinds=['DOC', 'LOG', 'SUMMARY'] subjects=1 got=kinds=['DOC', 'LOG', 'SUMMARY'] subjects=1
case=pos_fixmove_dry_run_reports_work_but_moves_nothing kind=PASS expected=eligible=1 dir_unchanged=True stray_present=True got=eligible=1 dir_unchanged=True stray_present=True
case=neg_fixmove_dry_run_is_the_default_in_main kind=PASS expected=rc=0 dir_unchanged=True stray_present=True got=rc=0 dir_unchanged=True stray_present=True
case=pos_artifact_mutation_detected kind=PASS expected=clean=True m1_detected=True m2_detected=True m3_detected=True m4_detected=True m5_detected=True m6_detected=True got=clean=True m1_detected=True m2_detected=True m3_detected=True m4_detected=True m5_detected=True m6_detected=True
SELFTEST_POS=59/59
SELFTEST_NEG=49/49
SELFTEST_PASS=108/108
SELFTEST_FORMAT=PASS=108/DENOM=108 (denominator is P+N=59+49=108, not the numerator)
SELFTEST_CASES=108 POSITIVE=59 NEGATIVE=49 DISTINCT_NAMES=108
SELFTEST_RECORDS_PER_CASE=1 (records=108 cases=108 distinct=108)
ARTIFACT_CHECK literal_expectation_cases_all_pass=True (107/108 expectations written as literals; exempt=['pos_artifact_mutation_detected'])
ARTIFACT_CHECK two_independent_counters_agree_on_archive=yes (18 files)
ARTIFACT_CHECK real_file_controls_use_declared_targets=10/10
ARTIFACT_PROBE clean_record=PASS{}
ARTIFACT_PROBE mutant_dropped_zero_axiom_row=FAIL{UNPRINTED_TARGETS printed=1 targets=2;UNPRINTED_BY_NAME ['witness_one'];PRINTED_DRIFT decl}
ARTIFACT_PROBE mutant_planted_sorry_in_code=FAIL{SOURCE_FORBIDDEN sorry at line 1}
ARTIFACT_PROBE mutant_declared_EXIT_1=FAIL{EXIT_DECLARED_NONZERO 1}
ARTIFACT_PROBE mutant_unshaped_row=FAIL{UNSHAPED_LOG_ROWS=1 (quoted-name lines matching neither row shape);UNPRINTED_TARGETS print}
ARTIFACT_PROBE mutant_planted_fake_obligation=PASS_PARTIAL{DEF_PROP all=1 bare=0 fake=1 FAKE_OBLIGATION n=1 names=['planted_fake'] (body is literally}
ARTIFACT_PROBE mutant_planted_real_obligation=PASS{DEF_PROP all=1 bare=1 fake=0 DEF_PROP_STATED n=1 parameterised=[] bare=['planted_real'] (r}
SELFTEST_ENCODES_ARTIFACT=0
AST_AUDIT tool=scripts/gate_round35.py md5=4a5348a662455fe9972ee3b43baa1a8d lines=3261 bytes=150987
AST_AUDIT_LINES_RULE: lines = count of `\n` BYTES = `wc -l` (round 34 printed 3262 here, from `len(src.split(chr(10)))`)
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SELFTEST_SCOPE: did not compile anything; does not claim any theorem is true; no `.olean` was consulted as evidence.
SELFTEST=OK
```

108 cases, **59 positive / 49 negative**, `SELFTEST_PASS=108/108`,
`SELFTEST_ENCODES_ARTIFACT=0`. The six new cases that pin round 35 are
`pos_ast_lines_is_wc_l`, `neg_round34_lines_was_one_too_many`,
`pos_parameterised_obligation_is_FLAG_ONLY`,
`neg_real_obligation_never_downgrades_the_verdict`,
`neg_real_bare_obligation_is_flag_not_partial`, and the opposite-direction
mutation probe `mutant_planted_real_obligation` inside
`pos_artifact_mutation_detected`.

---

## 5. A real audit — `--all --round 34` (exit 0)

The round-34 archive is the most recent **complete** archive (7 logs, 7
declarations, all six `.lean.summary` spellings), so it is the real-file
subject. Nothing was compiled to produce this; every number is re-derived from
the archived bytes.

```
==============================================================================
GATE_ROUND35 AUDIT -- round=34 (read-only, no Lean run)
REPO=/root/langtonsant
ARCHIVE=research/gate-logs-2026-12-10-round34 (exists=yes)
DECL_DIRS=research/gate-logs-2026-12-10-round34, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (declarations only; EXIT is never observed)
PRINTED_RULE: lines matching 'depends on axioms' OR 'does not depend on any axioms'
TARGETS_RULE: lines matching '^#print axioms' in the comment-stripped source
==============================================================================
ARCHIVE_FILES=15
ARCHIVE_BY_KIND {'DOC': 1, 'LOG': 7, 'SUMMARY': 7}
ARCHIVE_SUBJECTS=7 ['A304CutFreeClosedFormEight', 'A304bCutFreeTransferMatrix', 'A305CutFreeEqualityRegion', 'BP148PortVoltageFiberCardinality', 'CaseI98Family19ClauseTable', 'Round144RankUsedLadderSixSevenEight', 'S112CandidateGeomResidueZeroCriterion']
ARCHIVE_LOG_SUBJECTS=7 ['A304CutFreeClosedFormEight', 'A304bCutFreeTransferMatrix', 'A305CutFreeEqualityRegion', 'BP148PortVoltageFiberCardinality', 'CaseI98Family19ClauseTable', 'Round144RankUsedLadderSixSevenEight', 'S112CandidateGeomResidueZeroCriterion']
------------------------------------------------------------------------------
MANIFEST (round 34, 7 modules)
------------------------------------------------------------------------------
MODULE A304CutFreeClosedFormEight
  source      scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean  md5=a3c91201954d524d31eb50b8bbd9eb1b  [manifest(scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean)]
  log         research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log  size=1944 md5=4bb241ef33ec4db92faa31ba76ca70e6
  printed     25  = 23 `depends on axioms` + 2 `does not depend on any axioms`
  zero_axiom  2 of 25 rows (rounded to `[]`)
  naive_count 23  <-- the round-30 defect; it cannot see zero-axiom rows (under by 2)
  sorryAx     0  (log bytes only)
  targets     25  (`^#print axioms` in de-commented source; theorems=25)
  declaration research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   a304_cutFree_witness_L12['propext', 'Quot.sound'], a304_cutFree_witness_L8['propext', 'Quot.sound'], a304_nonCutFree_witness_L8['propext', 'Quot.sound']
  BASIS (EXIT=0(declared), printed=25/25, inhabited_witness=3(axiom_free=0))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT A304CutFreeClosedFormEight = PASS
------------------------------------------------------------------------------
MODULE A304bCutFreeTransferMatrix
  source      scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean  md5=a76ac017ae8d960e39bada7e095768aa  [manifest(scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean)]
  log         research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.log  size=5027 md5=2e2e7ab29995474614ffb0b909f87589
  printed     63  = 58 `depends on axioms` + 5 `does not depend on any axioms`
  zero_axiom  5 of 63 rows (rounded to `[]`)
  naive_count 58  <-- the round-30 defect; it cannot see zero-axiom rows (under by 5)
  sorryAx     0  (log bytes only)
  targets     63  (`^#print axioms` in de-commented source; theorems=63)
  declaration research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT=
  def:Prop    a304b_MatchAtUniform(parameterised), a304b_C_lt_2_not_licensed(bare)
  DEF_PROP all=2 bare=1 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=1 + bare_real=1 + fake=0 (fake_param=0)
  witnesses   a304b_cutFree_witness_L8['propext', 'Quot.sound'], a304b_run_inhabited=[]
  BASIS (EXIT=0(declared), printed=63/63, inhabited_witness=2(axiom_free=1))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=2 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=2 parameterised=['a304b_MatchAtUniform'] bare=['a304b_C_lt_2_not_licensed'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=1 fake=0)
  MODULE_VERDICT A304bCutFreeTransferMatrix = PASS
------------------------------------------------------------------------------
MODULE A305CutFreeEqualityRegion
  source      scratch-codex/persist-a-width/A305CutFreeEqualityRegion.lean  md5=f95bfbb4179971fd35f984aaded41b60  [manifest(scratch-codex/persist-a-width/A305CutFreeEqualityRegion.lean)]
  log         research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.log  size=3902 md5=965049a1544e603165d86271888d3b1e
  printed     47  = 44 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 47 rows (rounded to `[]`)
  naive_count 44  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     47  (`^#print axioms` in de-commented source; theorems=47)
  declaration research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT:
  def:Prop    a305_MatchAtUniform(parameterised), a305_C_lt_2_not_licensed(bare), a305_all_L_equality_not_licensed(bare)
  DEF_PROP all=3 bare=2 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=3 = param_real=1 + bare_real=2 + fake=0 (fake_param=0)
  witnesses   a305_cutFree_witness_L7['propext', 'Quot.sound'], a305_nonCutFree_witness_L7['propext', 'Quot.sound']
  BASIS (EXIT=0(declared), printed=47/47, inhabited_witness=2(axiom_free=0))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=3 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=3 parameterised=['a305_MatchAtUniform'] bare=['a305_C_lt_2_not_licensed', 'a305_all_L_equality_not_licensed'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=3 bare=2 fake=0)
  MODULE_VERDICT A305CutFreeEqualityRegion = PASS
------------------------------------------------------------------------------
MODULE S112CandidateGeomResidueZeroCriterion
  source      scratch-codex/persist-b/S112CandidateGeomResidueZeroCriterion.lean  md5=ba1bd81e9a99ddbebafae0c911888f00  [manifest(scratch-codex/persist-b/S112CandidateGeomResidueZeroCriterion.lean)]
  log         research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.log  size=1101 md5=edc37eed5d87f5eb84b69402ab4181a1
  printed     14  = 8 `depends on axioms` + 6 `does not depend on any axioms`
  zero_axiom  6 of 14 rows (rounded to `[]`)
  naive_count 8  <-- the round-30 defect; it cannot see zero-axiom rows (under by 6)
  sorryAx     0  (log bytes only)
  targets     14  (`^#print axioms` in de-commented source; theorems=14)
  declaration research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   s112_even_candidateGeom_witness['propext'], s112_even_not_candidateGeom_witness=[]
  BASIS (EXIT=0(declared), printed=14/14, inhabited_witness=2(axiom_free=1))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT S112CandidateGeomResidueZeroCriterion = PASS
------------------------------------------------------------------------------
MODULE BP148PortVoltageFiberCardinality
  source      scratch-codex/persist-bprime/BP148PortVoltageFiberCardinality.lean  md5=0d23e8967383cfc90903120af54f4f17  [manifest(scratch-codex/persist-bprime/BP148PortVoltageFiberCardinality.lean)]
  log         research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.log  size=2144 md5=aefcf12ce9c7a5f7b3f08b500644a514
  printed     27  = 21 `depends on axioms` + 6 `does not depend on any axioms`
  zero_axiom  6 of 27 rows (rounded to `[]`)
  naive_count 21  <-- the round-30 defect; it cannot see zero-axiom rows (under by 6)
  sorryAx     0  (log bytes only)
  targets     27  (`^#print axioms` in de-commented source; theorems=27)
  declaration research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   bp148_witness_Q_extremes=[], bp148_witness_binomial_4_2=[], bp148_witness_fiber_2_1=[], bp148_witness_fiber_4_2=[], bp148_witness_voltage_2_0['propext']
  BASIS (EXIT=0(declared), printed=27/27, inhabited_witness=5(axiom_free=4))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT BP148PortVoltageFiberCardinality = PASS
------------------------------------------------------------------------------
MODULE Round144RankUsedLadderSixSevenEight
  source      scratch-codex/persist-c/Round144RankUsedLadderSixSevenEight.lean  md5=48f32e6019fcdfa0baae9f73dcebfc66  [manifest(scratch-codex/persist-c/Round144RankUsedLadderSixSevenEight.lean)]
  log         research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.log  size=2428 md5=4d134f344781ae8938a03338b7f3a4a9
  printed     31  = 5 `depends on axioms` + 26 `does not depend on any axioms`
  zero_axiom  26 of 31 rows (rounded to `[]`)
  naive_count 5  <-- the round-30 defect; it cannot see zero-axiom rows (under by 26)
  sorryAx     0  (log bytes only)
  targets     31  (`^#print axioms` in de-commented source; theorems=31)
  declaration research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT=
  def:Prop    r144_blank_asymptotic_open(bare), r144_blank_linear_lower_open(bare)
  DEF_PROP all=2 bare=2 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=0 + bare_real=2 + fake=0 (fake_param=0)
  witnesses   r144_ladder_inhabited=[], r144_step_by_one_witness=[]
  BASIS (EXIT=0(declared), printed=31/31, inhabited_witness=2(axiom_free=2))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=2 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=2 parameterised=[] bare=['r144_blank_asymptotic_open', 'r144_blank_linear_lower_open'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=2 fake=0)
  MODULE_VERDICT Round144RankUsedLadderSixSevenEight = PASS
------------------------------------------------------------------------------
MODULE CaseI98Family19ClauseTable
  source      scratch-codex/persist-d/CaseI98Family19ClauseTable.lean  md5=4b604cbc940c4e4423895c7d718eba2b  [manifest(scratch-codex/persist-d/CaseI98Family19ClauseTable.lean)]
  log         research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.lean.log  size=1821 md5=37795501dd46c50cca38add78a508e43
  printed     26  = 8 `depends on axioms` + 18 `does not depend on any axioms`
  zero_axiom  18 of 26 rows (rounded to `[]`)
  naive_count 8  <-- the round-30 defect; it cannot see zero-axiom rows (under by 18)
  sorryAx     0  (log bytes only)
  targets     26  (`^#print axioms` in de-commented source; theorems=26)
  declaration research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.summary  [decl-dir(research/gate-logs-2026-12-10-round34)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   ci98_band1_inhabited=[]
  BASIS (EXIT=0(declared), printed=26/26, inhabited_witness=1(axiom_free=1))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT CaseI98Family19ClauseTable = PASS
------------------------------------------------------------------------------
TABLE (round 34)
  A304CutFreeClosedFormEight             PASS          exit=0        printed=25        targets=25    zero_ax=2   naive=23  defProp=0(param=0 bare=0 fake=0) witness=3(afree=0) md5ok=yes
  A304bCutFreeTransferMatrix             PASS          exit=0        printed=63        targets=63    zero_ax=5   naive=58  defProp=2(param=1 bare=1 fake=0) witness=2(afree=1) md5ok=n/a
  A305CutFreeEqualityRegion              PASS          exit=0        printed=47        targets=47    zero_ax=3   naive=44  defProp=3(param=1 bare=2 fake=0) witness=2(afree=0) md5ok=yes
  S112CandidateGeomResidueZeroCriterion  PASS          exit=0        printed=14        targets=14    zero_ax=6   naive=8   defProp=0(param=0 bare=0 fake=0) witness=2(afree=1) md5ok=n/a
  BP148PortVoltageFiberCardinality       PASS          exit=0        printed=27        targets=27    zero_ax=6   naive=21  defProp=0(param=0 bare=0 fake=0) witness=5(afree=4) md5ok=yes
  Round144RankUsedLadderSixSevenEight    PASS          exit=0        printed=31        targets=31    zero_ax=26  naive=5   defProp=2(param=0 bare=2 fake=0) witness=2(afree=2) md5ok=n/a
  CaseI98Family19ClauseTable             PASS          exit=0        printed=26        targets=26    zero_ax=18  naive=8   defProp=0(param=0 bare=0 fake=0) witness=1(afree=1) md5ok=yes
------------------------------------------------------------------------------
DEF_PROP (round-35 axis: fake is a VERDICT INPUT, stated is a FLAG)
DEF_PROP_ITEM module=A304CutFreeClosedFormEight             DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=A304bCutFreeTransferMatrix             DEF_PROP all=2 bare=1 fake=0
DEF_PROP_ITEM module=A305CutFreeEqualityRegion              DEF_PROP all=3 bare=2 fake=0
DEF_PROP_ITEM module=S112CandidateGeomResidueZeroCriterion  DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=BP148PortVoltageFiberCardinality       DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=Round144RankUsedLadderSixSevenEight    DEF_PROP all=2 bare=2 fake=0
DEF_PROP_ITEM module=CaseI98Family19ClauseTable             DEF_PROP all=0 bare=0 fake=0
DEF_PROP all=7 bare=5 fake=0
DEF_PROP_MANIFEST_DETAIL all=7 = param_real=2 + bare_real=5 + fake=0 (fake_param=0); fake is a `:= True` placeholder, never an open question
DEF_PROP_VERDICT_SPLIT fake_verdict_input=0 stated_flag_input=7 (fake -> PASS_PARTIAL; stated -> FLAG, verdict unchanged)
FLAG_ITEM module=A304bCutFreeTransferMatrix DEF_PROP_STATED n=2 parameterised=['a304b_MatchAtUniform'] bare=['a304b_C_lt_2_not_licensed'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=1 fake=0)
FLAG_ITEM module=A305CutFreeEqualityRegion DEF_PROP_STATED n=3 parameterised=['a305_MatchAtUniform'] bare=['a305_C_lt_2_not_licensed', 'a305_all_L_equality_not_licensed'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=3 bare=2 fake=0)
FLAG_ITEM module=Round144RankUsedLadderSixSevenEight DEF_PROP_STATED n=2 parameterised=[] bare=['r144_blank_asymptotic_open', 'r144_blank_linear_lower_open'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=2 fake=0)
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG=0
MISSING_LOG_MODULES=[]
RECORD_COMPLETE=yes
AGGREGATE_7: all_pass=7 partial=0 rejected=0 failed=0
GATE_VERDICT=ALL_PASS
------------------------------------------------------------------------------
INPUT_SNAPSHOT (21 files consulted; re-verify with md5sum):
  4bb241ef33ec4db92faa31ba76ca70e6  research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log
  ddbcc394800a4d1099c963ddf84ea18d  research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.summary
  2e2e7ab29995474614ffb0b909f87589  research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.log
  e808f8929cf69a2264144c243e8ce154  research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.summary
  965049a1544e603165d86271888d3b1e  research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.log
  9b49c6fe3706217b15da9425c55848f7  research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.summary
  aefcf12ce9c7a5f7b3f08b500644a514  research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.log
  535deab08b5208662cc5456965747c38  research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.summary
  37795501dd46c50cca38add78a508e43  research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.lean.log
  e4f41d3c5a65b3cd09943d57bc00e210  research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.summary
  4d134f344781ae8938a03338b7f3a4a9  research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.log
  c1f786b3cf3a5fbb4758a2e8d4bc54c7  research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.summary
  edc37eed5d87f5eb84b69402ab4181a1  research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.log
  dbaed05bcd3289bf4dd9ec8bbf9b6c63  research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.summary
  a3c91201954d524d31eb50b8bbd9eb1b  scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean
  a76ac017ae8d960e39bada7e095768aa  scratch-codex/persist-a-width/A304bCutFreeTransferMatrix.lean
  f95bfbb4179971fd35f984aaded41b60  scratch-codex/persist-a-width/A305CutFreeEqualityRegion.lean
  ba1bd81e9a99ddbebafae0c911888f00  scratch-codex/persist-b/S112CandidateGeomResidueZeroCriterion.lean
  0d23e8967383cfc90903120af54f4f17  scratch-codex/persist-bprime/BP148PortVoltageFiberCardinality.lean
  48f32e6019fcdfa0baae9f73dcebfc66  scratch-codex/persist-c/Round144RankUsedLadderSixSevenEight.lean
  4b604cbc940c4e4423895c7d718eba2b  scratch-codex/persist-d/CaseI98Family19ClauseTable.lean
INPUT_SNAPSHOT_MD5=6a8c484602a69f4aac184a281cb0e578
------------------------------------------------------------------------------
AST_AUDIT tool=scripts/gate_round35.py md5=4a5348a662455fe9972ee3b43baa1a8d lines=3261 bytes=150987
AST_AUDIT_LINES_RULE: lines = count of `\n` BYTES = `wc -l` (round 34 printed 3262 here, from `len(src.split(chr(10)))`)
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted; the Lead's transcribed numbers are never reused -- every count on this page was re-derived from bytes by this run.
LEDGER_NOTE: line counts a human copied are checkable only by `--ledger-remeasure`; this audit does not re-measure the source line counts of modules, it audits records.
```

Reading: 7 modules, `MISSING_LOG=0`, `GATE_VERDICT=ALL_PASS`, exit **0**.
`DEF_PROP all=7 bare=5 fake=0` and
`DEF_PROP_VERDICT_SPLIT fake_verdict_input=0 stated_flag_input=7`: the seven
real `def : Prop` statements (3 modules) are flags, and no verdict moved. Note
`A305CutFreeEqualityRegion` is `PASS` with `exit_spelling=EXIT:` — the round-34
tool called it `REJECTED` purely because its declaration spelled the exit
status with a colon; that is a parsing gap, now reported rather than papered
over.

---

## 6. The same tool on the archive that DOES carry a fake — `--all --round 33` (exit 1)

```
==============================================================================
GATE_ROUND35 AUDIT -- round=33 (read-only, no Lean run)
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
  declaration scratch-codex/persist-a-width/A302CutFreeDoublingBreak.summary  [decl-dir(scratch-codex/persist-a-width)] exit_spelling=EXIT=
  def:Prop    a302_MatchAtUniform(parameterised), a302_C_lt_2_not_licensed(bare)
  DEF_PROP all=2 bare=1 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=1 + bare_real=1 + fake=0 (fake_param=0)
  witnesses   a302_cutFree_witness_L6['propext', 'Quot.sound'], a302_cutFree_witness_L7['propext', 'Quot.sound'], a302_cutFree_witness_L8['propext', 'Quot.sound'], a302_k4_satisfied_L7_witness=[], a302_nonCutFree_witness_L6['propext', 'Quot.sound'], a302_nonCutFree_witness_L7['propext', 'Quot.sound'], a302_nonCutFree_witness_L8['propext', 'Quot.sound']
  BASIS (EXIT=0(declared), printed=36/36, inhabited_witness=7(axiom_free=1))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=2 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=2 parameterised=['a302_MatchAtUniform'] bare=['a302_C_lt_2_not_licensed'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=1 fake=0)
  MODULE_VERDICT A302CutFreeDoublingBreak = PASS
------------------------------------------------------------------------------
MODULE A303CutFreeAsymptoticRatio
  source      scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean  md5=98a6f6692ff38ec6b49b65de643357f2  [manifest(scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.lean)]
  log         research/gate-logs-2026-12-10-round33/A303CutFreeAsymptoticRatio.lean.log  size=3279 md5=f709bc3fa2d77c59e92e69e3d046ce23
  printed     41  = 38 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 41 rows (rounded to `[]`)
  naive_count 38  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     41  (`^#print axioms` in de-commented source; theorems=41)
  declaration scratch-codex/persist-a-width/A303CutFreeAsymptoticRatio.summary  [decl-dir(scratch-codex/persist-a-width)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   a303_cutFree_witness_L12['propext', 'Quot.sound'], a303_cutFree_witness_L8['propext', 'Quot.sound'], a303_nonCutFree_witness_L12['propext', 'Quot.sound'], a303_nonCutFree_witness_L8['propext', 'Quot.sound']
  BASIS (EXIT=0(declared), printed=41/41, inhabited_witness=4(axiom_free=0))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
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
  declaration scratch-codex/persist-bprime/BP147PortVoltageNoSublinear.summary  [decl-dir(scratch-codex/persist-bprime)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   bp147_witness_Q_N=[], bp147_witness_Q_negN=[], bp147_witness_zero=[]
  BASIS (EXIT=0(declared), printed=23/23, inhabited_witness=3(axiom_free=3))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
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
  declaration scratch-codex/persist-d/CaseI97BandOneNoSelfLoop.summary  [decl-dir(scratch-codex/persist-d)] exit_spelling=EXIT=
  def:Prop    caseI97_family18_unproved(fake), caseI97_pred95_band1_defect_unfixed(fake)
  DEF_PROP all=2 bare=0 fake=2  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=0 + bare_real=0 + fake=2 (fake_param=0)
  witnesses   ci97_band1_inhabited=[]
  BASIS (EXIT=0(declared), printed=13/13, inhabited_witness=1(axiom_free=1))
  ! FAKE_OBLIGATION n=2 names=['caseI97_family18_unproved', 'caseI97_pred95_band1_defect_unfixed'] (body is literally `True`: a placeholder, NOT an open question; this IS a verdict input; DEF_PROP all=2 bare=0 fake=2)
  VERDICT_INPUT fake_obligation=2 -> PASS_PARTIAL (verdict-affecting)
  VERDICT_INPUT stated_obligation=0 -> none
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
  declaration scratch-codex/persist-c/Round143RankUsedBlankUnbounded.summary  [decl-dir(scratch-codex/persist-c)] exit_spelling=EXIT=
  def:Prop    r143_blank_linear_lower_open(bare), r143_asymptotic_open(bare)
  DEF_PROP all=2 bare=2 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=2 = param_real=0 + bare_real=2 + fake=0 (fake_param=0)
  witnesses   r143_blank_witness_eight=[], r143_blank_witness_five=[], r143_blank_witness_four=[], r143_blank_witness_seven=[], r143_blank_witness_six=[], r143_step_by_one_witness=[], r143_step_zero_witness=[]
  BASIS (EXIT=0(declared), printed=15/15, inhabited_witness=7(axiom_free=7))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=2 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=2 parameterised=[] bare=['r143_blank_linear_lower_open', 'r143_asymptotic_open'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=2 fake=0)
  MODULE_VERDICT Round143RankUsedBlankUnbounded = PASS
------------------------------------------------------------------------------
MODULE S110CandidateGeomDriveConjunct
  source      scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean  md5=b1d76523172a8d58c12157266a2d7b85  [manifest(scratch-codex/persist-b/S110CandidateGeomDriveConjunct.lean)]
  log         research/gate-logs-2026-12-10-round33/S110CandidateGeomDriveConjunct.lean.log  size=3356 md5=e77dec56c0676f072d9906147459862d
  printed     43  = 34 `depends on axioms` + 9 `does not depend on any axioms`
  zero_axiom  9 of 43 rows (rounded to `[]`)
  naive_count 34  <-- the round-30 defect; it cannot see zero-axiom rows (under by 9)
  sorryAx     0  (log bytes only)
  targets     43  (`^#print axioms` in de-commented source; theorems=43)
  declaration scratch-codex/persist-b/S110CandidateGeomDriveConjunct.summary  [decl-dir(scratch-codex/persist-b)] exit_spelling=EXIT=
  def:Prop    s110_driftPhase(parameterised)
  DEF_PROP all=1 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=1 = param_real=1 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   s110_witness_residue0['propext'], s110_witness_residue2['propext']
  BASIS (EXIT=0(declared), printed=43/43, inhabited_witness=2(axiom_free=0))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=1 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=1 parameterised=['s110_driftPhase'] bare=[] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=1 bare=0 fake=0)
  * FLAG DEF_PROP_CONVENTION declared=1 matched=ALL all=1 bare=0 fake=0 (the lane counted parameterised predicate defs too; FLAG only, verdict unchanged; not a drift)
  MODULE_VERDICT S110CandidateGeomDriveConjunct = PASS
------------------------------------------------------------------------------
MODULE S111LayerTableShiftOrbit
  source      scratch-codex/persist-b/S111LayerTableShiftOrbit.lean  md5=acc15488685dd352a31f00e389453c60  [manifest(scratch-codex/persist-b/S111LayerTableShiftOrbit.lean)]
  log         research/gate-logs-2026-12-10-round33/S111LayerTableShiftOrbit.lean.log  size=1078 md5=e98142fc7c3bf7b69c19b7d22d9a5a1b
  printed     14  = 7 `depends on axioms` + 7 `does not depend on any axioms`
  zero_axiom  7 of 14 rows (rounded to `[]`)
  naive_count 7  <-- the round-30 defect; it cannot see zero-axiom rows (under by 7)
  sorryAx     0  (log bytes only)
  targets     14  (`^#print axioms` in de-commented source; theorems=14)
  declaration scratch-codex/persist-b/S111LayerTableShiftOrbit.summary  [decl-dir(scratch-codex/persist-b)] exit_spelling=EXIT=
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   s111_diagonal_witness=[]
  BASIS (EXIT=0(declared), printed=14/14, inhabited_witness=1(axiom_free=1))
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT S111LayerTableShiftOrbit = PASS
------------------------------------------------------------------------------
TABLE (round 33)
  A302CutFreeDoublingBreak               PASS          exit=0        printed=36        targets=36    zero_ax=6   naive=30  defProp=2(param=1 bare=1 fake=0) witness=7(afree=1) md5ok=yes
  A303CutFreeAsymptoticRatio             PASS          exit=0        printed=41        targets=41    zero_ax=3   naive=38  defProp=0(param=0 bare=0 fake=0) witness=4(afree=0) md5ok=yes
  BP147PortVoltageNoSublinear            PASS          exit=0        printed=23        targets=23    zero_ax=3   naive=20  defProp=0(param=0 bare=0 fake=0) witness=3(afree=3) md5ok=n/a
  CaseI97BandOneNoSelfLoop               PASS_PARTIAL  exit=0        printed=13        targets=13    zero_ax=3   naive=10  defProp=2(param=0 bare=0 fake=2) witness=1(afree=1) md5ok=n/a
  Round143RankUsedBlankUnbounded         PASS          exit=0        printed=15        targets=15    zero_ax=10  naive=5   defProp=2(param=0 bare=2 fake=0) witness=7(afree=7) md5ok=n/a
  S110CandidateGeomDriveConjunct         PASS          exit=0        printed=43        targets=43    zero_ax=9   naive=34  defProp=1(param=1 bare=0 fake=0) witness=2(afree=0) md5ok=yes
  S111LayerTableShiftOrbit               PASS          exit=0        printed=14        targets=14    zero_ax=7   naive=7   defProp=0(param=0 bare=0 fake=0) witness=1(afree=1) md5ok=yes
------------------------------------------------------------------------------
DEF_PROP (round-35 axis: fake is a VERDICT INPUT, stated is a FLAG)
DEF_PROP_ITEM module=A302CutFreeDoublingBreak               DEF_PROP all=2 bare=1 fake=0
DEF_PROP_ITEM module=A303CutFreeAsymptoticRatio             DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=BP147PortVoltageNoSublinear            DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=CaseI97BandOneNoSelfLoop               DEF_PROP all=2 bare=0 fake=2
DEF_PROP_ITEM module=Round143RankUsedBlankUnbounded         DEF_PROP all=2 bare=2 fake=0
DEF_PROP_ITEM module=S110CandidateGeomDriveConjunct         DEF_PROP all=1 bare=0 fake=0
DEF_PROP_ITEM module=S111LayerTableShiftOrbit               DEF_PROP all=0 bare=0 fake=0
DEF_PROP all=7 bare=3 fake=2
DEF_PROP_MANIFEST_DETAIL all=7 = param_real=2 + bare_real=3 + fake=2 (fake_param=0); fake is a `:= True` placeholder, never an open question
DEF_PROP_VERDICT_SPLIT fake_verdict_input=2 stated_flag_input=5 (fake -> PASS_PARTIAL; stated -> FLAG, verdict unchanged)
FLAG_ITEM module=A302CutFreeDoublingBreak DEF_PROP_STATED n=2 parameterised=['a302_MatchAtUniform'] bare=['a302_C_lt_2_not_licensed'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=1 fake=0)
FLAG_ITEM module=Round143RankUsedBlankUnbounded DEF_PROP_STATED n=2 parameterised=[] bare=['r143_blank_linear_lower_open', 'r143_asymptotic_open'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=2 bare=2 fake=0)
FLAG_ITEM module=S110CandidateGeomDriveConjunct DEF_PROP_STATED n=1 parameterised=['s110_driftPhase'] bare=[] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=1 bare=0 fake=0)
FLAG_ITEM module=S110CandidateGeomDriveConjunct DEF_PROP_CONVENTION declared=1 matched=ALL all=1 bare=0 fake=0 (the lane counted parameterised predicate defs too; FLAG only, verdict unchanged; not a drift)
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG=0
MISSING_LOG_MODULES=[]
RECORD_COMPLETE=yes
AGGREGATE_7: all_pass=6 partial=1 rejected=0 failed=0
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
AST_AUDIT tool=scripts/gate_round35.py md5=4a5348a662455fe9972ee3b43baa1a8d lines=3261 bytes=150987
AST_AUDIT_LINES_RULE: lines = count of `\n` BYTES = `wc -l` (round 34 printed 3262 here, from `len(src.split(chr(10)))`)
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted; the Lead's transcribed numbers are never reused -- every count on this page was re-derived from bytes by this run.
LEDGER_NOTE: line counts a human copied are checkable only by `--ledger-remeasure`; this audit does not re-measure the source line counts of modules, it audits records.
```

Reading: `GATE_VERDICT=PARTIAL_PRESENT`, `AGGREGATE_7: all_pass=6 partial=1`,
exit **1**. The only partial is `CaseI97BandOneNoSelfLoop` — the two
`:= True` placeholders — while the five real obligations in `A302`, `Round143`
and `S110` appear as `FLAG_ITEM` lines and do **not** touch a verdict. This pair
of runs (§5 and §6) is the rule change, measured on real records instead of
argued for in prose.

---

## 7. `--archive-check` on both live archives

### 7.1 `--round 34` — complete (exit 0)

```
ROUND_RESOLVED=34 (source=flag)
ARCHIVE_CHECK archive=research/gate-logs-2026-12-10-round34 modules=7
ARCHIVE_EXISTS=yes
ARCHIVE_CHECK_RULE: a module's log is `<M>.log` or `<M>.lean.log` in the archive; bytes are never borrowed from another round, and a missing record is NEVER back-filled
LOG_OK module=A304CutFreeClosedFormEight path=research/gate-logs-2026-12-10-round34/A304CutFreeClosedFormEight.lean.log size=1944
LOG_OK module=A304bCutFreeTransferMatrix path=research/gate-logs-2026-12-10-round34/A304bCutFreeTransferMatrix.lean.log size=5027
LOG_OK module=A305CutFreeEqualityRegion path=research/gate-logs-2026-12-10-round34/A305CutFreeEqualityRegion.lean.log size=3902
LOG_OK module=S112CandidateGeomResidueZeroCriterion path=research/gate-logs-2026-12-10-round34/S112CandidateGeomResidueZeroCriterion.lean.log size=1101
LOG_OK module=BP148PortVoltageFiberCardinality path=research/gate-logs-2026-12-10-round34/BP148PortVoltageFiberCardinality.lean.log size=2144
LOG_OK module=Round144RankUsedLadderSixSevenEight path=research/gate-logs-2026-12-10-round34/Round144RankUsedLadderSixSevenEight.lean.log size=2428
LOG_OK module=CaseI98Family19ClauseTable path=research/gate-logs-2026-12-10-round34/CaseI98Family19ClauseTable.lean.log size=1821
LOG_PRESENT=7
LOG_EMPTY=0
MISSING_LOG=0
MISSING_DECL=0 (informational; a missing `<M>.summary` or `<M>.lean.summary` is NOT a missing log)
ARCHIVE_CHECK_VERDICT=COMPLETE
```

### 7.2 `--round 35` — partial, measured at 13:59 (exit 1)

The round-35 archive was created by the Lead at 13:50 with `README.md` only.
By the time this audit ran, one lane had already landed its record (`S113`,
13:54) and the Lead had added a recompile trace, so the measured answer is
`MISSING_LOG=6`, not 7 and not 0:

```
ROUND_RESOLVED=35 (source=flag)
ARCHIVE_CHECK archive=research/gate-logs-2026-12-10-round35 modules=7
ARCHIVE_EXISTS=yes
ARCHIVE_CHECK_RULE: a module's log is `<M>.log` or `<M>.lean.log` in the archive; bytes are never borrowed from another round, and a missing record is NEVER back-filled
MISSING_LOG_ITEM module=A306RefuteCutFreeCountingObligation expected=research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.log alt=research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.lean.log
MISSING_LOG_ITEM module=A307CutFreeWindowWidthSharp expected=research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.log alt=research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.lean.log
LOG_OK module=S113LayerTableMinimalPeriodSelfContained path=research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.lean.log size=1036
MISSING_LOG_ITEM module=Round145RankUsedStrictIncrease expected=research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.log alt=research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.lean.log
MISSING_LOG_ITEM module=CaseI99Family19Q9ClauseTable expected=research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.log alt=research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.lean.log
MISSING_LOG_ITEM module=BP149VoltageBinomialTotal expected=research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.log alt=research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.lean.log
MISSING_LOG_ITEM module=CaseI100Family20Prefix expected=research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.log alt=research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.lean.log
LOG_PRESENT=1
LOG_EMPTY=0
MISSING_LOG=6
MISSING_DECL=6 (informational; a missing `<M>.summary` or `<M>.lean.summary` is NOT a missing log)
ARCHIVE_CHECK_VERDICT=INCOMPLETE
```

This is the whole point of the mode: the number is **measured**, it moves as
lanes land records, a missing record is never back-filled and never inferred
from round 34, and `S113LayerTableMinimalPeriodSelfContained` is `LOG_OK` while
its six siblings are `MISSING_LOG_ITEM`. `MISSING_DECL=6` is reported
separately and deliberately does not inflate `MISSING_LOG`.

### 7.3 `--all --round 35` — one live module, six missing (exit 1)

```
==============================================================================
GATE_ROUND35 AUDIT -- round=35 (read-only, no Lean run)
REPO=/root/langtonsant
ARCHIVE=research/gate-logs-2026-12-10-round35 (exists=yes)
DECL_DIRS=research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (declarations only; EXIT is never observed)
PRINTED_RULE: lines matching 'depends on axioms' OR 'does not depend on any axioms'
TARGETS_RULE: lines matching '^#print axioms' in the comment-stripped source
==============================================================================
ARCHIVE_FILES=6
ARCHIVE_BY_KIND {'DOC': 3, 'LOG': 2, 'SUMMARY': 1}
ARCHIVE_SUBJECTS=2 ['S113LayerTableMinimalPeriodSelfContained', 'S113LayerTableMinimalPeriodSelfContained.lead-recompile']
ARCHIVE_LOG_SUBJECTS=2 ['S113LayerTableMinimalPeriodSelfContained', 'S113LayerTableMinimalPeriodSelfContained.lead-recompile']
------------------------------------------------------------------------------
MANIFEST (round 35, 7 modules)
------------------------------------------------------------------------------
MODULE A306RefuteCutFreeCountingObligation
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=A306RefuteCutFreeCountingObligation expected=research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.log alt=research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis; a missing record is never back-filled)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (both spellings are tried, as for the log)
  MODULE_VERDICT A306RefuteCutFreeCountingObligation = MISSING_LOG
------------------------------------------------------------------------------
MODULE A307CutFreeWindowWidthSharp
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=A307CutFreeWindowWidthSharp expected=research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.log alt=research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis; a missing record is never back-filled)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (both spellings are tried, as for the log)
  MODULE_VERDICT A307CutFreeWindowWidthSharp = MISSING_LOG
------------------------------------------------------------------------------
MODULE S113LayerTableMinimalPeriodSelfContained
  source      scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean  md5=25adef0a1839b1ddda944f88861c56f9  [manifest(scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean)]
  log         research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.lean.log  size=1036 md5=228423dac51cb5b24c947feebdb99268
  printed     7  = 4 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 7 rows (rounded to `[]`)
  naive_count 4  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     7  (`^#print axioms` in de-commented source; theorems=7)
  declaration research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.summary  [decl-dir(research/gate-logs-2026-12-10-round35)] exit_spelling=EXIT:
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   none
  BASIS (EXIT=0(declared), printed=7/7, inhabited_witness=0(axiom_free=0))
  ! WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT S113LayerTableMinimalPeriodSelfContained = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE Round145RankUsedStrictIncrease
  source      scratch-codex/persist-c/Round145RankUsedStrictIncrease.lean  md5=5b4235c8e203e5e7466a7b0dc3fe6709  [manifest(scratch-codex/persist-c/Round145RankUsedStrictIncrease.lean)]
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.log
  targets     19  (`^#print axioms` in de-commented source; theorems=19)
  declaration ABSENT
  def:Prop    r145_blank_unbounded_open(bare)
  DEF_PROP all=1 bare=1 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=1 = param_real=0 + bare_real=1 + fake=0 (fake_param=0)
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/19, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=Round145RankUsedStrictIncrease expected=research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.log alt=research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis; a missing record is never back-filled)
  ! NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (both spellings are tried, as for the log)
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=1 -> FLAG only, verdict unchanged
  * FLAG DEF_PROP_STATED n=1 parameterised=[] bare=['r145_blank_unbounded_open'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=1 bare=1 fake=0)
  MODULE_VERDICT Round145RankUsedStrictIncrease = MISSING_LOG
------------------------------------------------------------------------------
MODULE CaseI99Family19Q9ClauseTable
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=CaseI99Family19Q9ClauseTable expected=research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.log alt=research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis; a missing record is never back-filled)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (both spellings are tried, as for the log)
  MODULE_VERDICT CaseI99Family19Q9ClauseTable = MISSING_LOG
------------------------------------------------------------------------------
MODULE BP149VoltageBinomialTotal
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=BP149VoltageBinomialTotal expected=research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.log alt=research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis; a missing record is never back-filled)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (both spellings are tried, as for the log)
  MODULE_VERDICT BP149VoltageBinomialTotal = MISSING_LOG
------------------------------------------------------------------------------
MODULE CaseI100Family20Prefix
  source      UNRESOLVED
  log         MISSING_LOG  expected=/root/langtonsant/research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.log
  declaration ABSENT
  def:Prop    none
  witnesses   none
  BASIS (EXIT=absent(declared), printed=MISSING/None, inhabited_witness=0(axiom_free=0))
  ! MISSING_LOG module=CaseI100Family20Prefix expected=research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.log alt=research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.lean.log (no log bytes in this archive; nothing was audited on the printed/targets axis; a missing record is never back-filled)
  ! SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)
  ! NO_DECLARATION no `<M>.summary` and no `<M>.lean.summary` in research/gate-logs-2026-12-10-round35, scratch-codex/persist-a-width, scratch-codex/persist-b, scratch-codex/persist-bprime, scratch-codex/persist-c, scratch-codex/persist-d (both spellings are tried, as for the log)
  MODULE_VERDICT CaseI100Family20Prefix = MISSING_LOG
------------------------------------------------------------------------------
TABLE (round 35)
  A306RefuteCutFreeCountingObligation    MISSING_LOG   exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  A307CutFreeWindowWidthSharp            MISSING_LOG   exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  S113LayerTableMinimalPeriodSelfContained PASS_PARTIAL  exit=0        printed=7         targets=7     zero_ax=3   naive=4   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=yes
  Round145RankUsedStrictIncrease         MISSING_LOG   exit=-        printed=MISSING   targets=19    zero_ax=0   naive=0   defProp=1(param=0 bare=1 fake=0) witness=0(afree=0) md5ok=n/a
  CaseI99Family19Q9ClauseTable           MISSING_LOG   exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  BP149VoltageBinomialTotal              MISSING_LOG   exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
  CaseI100Family20Prefix                 MISSING_LOG   exit=-        printed=MISSING   targets=-     zero_ax=0   naive=0   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
------------------------------------------------------------------------------
DEF_PROP (round-35 axis: fake is a VERDICT INPUT, stated is a FLAG)
DEF_PROP_ITEM module=A306RefuteCutFreeCountingObligation    DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=A307CutFreeWindowWidthSharp            DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=S113LayerTableMinimalPeriodSelfContained DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=Round145RankUsedStrictIncrease         DEF_PROP all=1 bare=1 fake=0
DEF_PROP_ITEM module=CaseI99Family19Q9ClauseTable           DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=BP149VoltageBinomialTotal              DEF_PROP all=0 bare=0 fake=0
DEF_PROP_ITEM module=CaseI100Family20Prefix                 DEF_PROP all=0 bare=0 fake=0
DEF_PROP all=1 bare=1 fake=0
DEF_PROP_MANIFEST_DETAIL all=1 = param_real=0 + bare_real=1 + fake=0 (fake_param=0); fake is a `:= True` placeholder, never an open question
DEF_PROP_VERDICT_SPLIT fake_verdict_input=0 stated_flag_input=1 (fake -> PASS_PARTIAL; stated -> FLAG, verdict unchanged)
FLAG_ITEM module=Round145RankUsedStrictIncrease DEF_PROP_STATED n=1 parameterised=[] bare=['r145_blank_unbounded_open'] (real `def ... : Prop` statements: a FLAG only, verdict UNCHANGED -- an unasserted obligation is the record being honest about what it did not prove, not a fitness defect; DEF_PROP all=1 bare=1 fake=0)
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG_ITEM module=A306RefuteCutFreeCountingObligation expected=research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.log alt=research/gate-logs-2026-12-10-round35/A306RefuteCutFreeCountingObligation.lean.log
MISSING_LOG_ITEM module=A307CutFreeWindowWidthSharp expected=research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.log alt=research/gate-logs-2026-12-10-round35/A307CutFreeWindowWidthSharp.lean.log
MISSING_LOG_ITEM module=Round145RankUsedStrictIncrease expected=research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.log alt=research/gate-logs-2026-12-10-round35/Round145RankUsedStrictIncrease.lean.log
MISSING_LOG_ITEM module=CaseI99Family19Q9ClauseTable expected=research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.log alt=research/gate-logs-2026-12-10-round35/CaseI99Family19Q9ClauseTable.lean.log
MISSING_LOG_ITEM module=BP149VoltageBinomialTotal expected=research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.log alt=research/gate-logs-2026-12-10-round35/BP149VoltageBinomialTotal.lean.log
MISSING_LOG_ITEM module=CaseI100Family20Prefix expected=research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.log alt=research/gate-logs-2026-12-10-round35/CaseI100Family20Prefix.lean.log
MISSING_LOG=6
MISSING_LOG_MODULES=['A306RefuteCutFreeCountingObligation', 'A307CutFreeWindowWidthSharp', 'Round145RankUsedStrictIncrease', 'CaseI99Family19Q9ClauseTable', 'BP149VoltageBinomialTotal', 'CaseI100Family20Prefix']
RECORD_COMPLETE=no
AGGREGATE_7: all_pass=0 partial=1 rejected=6 failed=0
GATE_VERDICT=REJECTED_PRESENT
------------------------------------------------------------------------------
EXTRA_SUBJECTS_PRESENT_NOT_IN_MANIFEST=1 ['S113LayerTableMinimalPeriodSelfContained.lead-recompile']
  S113LayerTableMinimalPeriodSelfContained.lead-recompile REJECTED      exit=-        printed=7         targets=-     zero_ax=3   naive=4   defProp=0(param=0 bare=0 fake=0) witness=0(afree=0) md5ok=n/a
------------------------------------------------------------------------------
INPUT_SNAPSHOT (5 files consulted; re-verify with md5sum):
  9f73a1c17b3164caf303d679c4d04c91  research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.lead-recompile.log
  228423dac51cb5b24c947feebdb99268  research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.lean.log
  67aa554ddcc1fa0f3be960948f65866f  research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.summary
  25adef0a1839b1ddda944f88861c56f9  scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean
  5b4235c8e203e5e7466a7b0dc3fe6709  scratch-codex/persist-c/Round145RankUsedStrictIncrease.lean
INPUT_SNAPSHOT_MD5=7ed9bc8fb941eb13fcc66f3dcd05eb37
------------------------------------------------------------------------------
AST_AUDIT tool=scripts/gate_round35.py md5=4a5348a662455fe9972ee3b43baa1a8d lines=3261 bytes=150987
AST_AUDIT_LINES_RULE: lines = count of `\n` BYTES = `wc -l` (round 34 printed 3262 here, from `len(src.split(chr(10)))`)
AST_AUDIT_PARSED=True SUBPROCESS_IMPORTED=False NETWORK_IMPORTS=none
AST_AUDIT_SUBPROCESS_CALLS=0 AST_AUDIT_OUTSIDE_COMPILE_HELPER=0 (0/0 is the only acceptable answer)
AST_AUDIT_CONTROLLED_EXCEPTION=none (there is no exception: this tool never imports `subprocess` at all, so it cannot start a compiler even by accident)
AST_AUDIT_NETWORK=none (no socket/urllib/http/requests/ssl import; every input is a local file)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted; the Lead's transcribed numbers are never reused -- every count on this page was re-derived from bytes by this run.
LEDGER_NOTE: line counts a human copied are checkable only by `--ledger-remeasure`; this audit does not re-measure the source line counts of modules, it audits records.
```

`GATE_VERDICT=REJECTED_PRESENT` with `AGGREGATE_7: all_pass=0 partial=1
rejected=6 failed=0`: the six `MISSING_LOG` modules are counted as `rejected=`
(severity 2, which is what a missing record is) and the one present module is
`PASS_PARTIAL` on `WITNESS_ABSENT` (its log carries no inhabited-witness row).
`Round145RankUsedStrictIncrease` already has a source (19 `#print axioms`
targets, one real bare `def : Prop`) but no log, so it is `MISSING_LOG` with a
`DEF_PROP_STATED` flag — exactly the distinction the mode exists for.

### 7.4 One module, in full

```
------------------------------------------------------------------------------
MODULE S113LayerTableMinimalPeriodSelfContained
  source      scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean  md5=25adef0a1839b1ddda944f88861c56f9  [search(scratch-codex)]
  log         research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.lean.log  size=1036 md5=228423dac51cb5b24c947feebdb99268
  printed     7  = 4 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 7 rows (rounded to `[]`)
  naive_count 4  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     7  (`^#print axioms` in de-commented source; theorems=7)
  declaration research/gate-logs-2026-12-10-round35/S113LayerTableMinimalPeriodSelfContained.summary  [decl-dir(research/gate-logs-2026-12-10-round35)] exit_spelling=EXIT:
  def:Prop    none
  DEF_PROP all=0 bare=0 fake=0  <- recounted, never declared
  DEF_PROP_DETAIL all=0 = param_real=0 + bare_real=0 + fake=0 (fake_param=0)
  witnesses   none
  BASIS (EXIT=0(declared), printed=7/7, inhabited_witness=0(axiom_free=0))
  ! WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)
  VERDICT_INPUT fake_obligation=0 -> none
  VERDICT_INPUT stated_obligation=0 -> none
  MODULE_VERDICT S113LayerTableMinimalPeriodSelfContained = PASS_PARTIAL
```

---

## 8. `--ledger-remeasure` (exit 1)

A hand-copied line count is refuted only by a ruler. The manifest used states
the tool's own true line count (MATCH), a wrong count for a real module
(`500` claimed for `A304CutFreeClosedFormEight`, which is `441`), and one entry
with no expectation:

```
LEDGER_MANIFEST path=../../tmp/ledger35.txt entries=3
ROUND_RESOLVED=35 (source=default)
LEDGER_REMEASURE files=3
LEDGER_RULE: lines = newline BYTES (`wc -l`); `expected` comes from the ledger, never from the file; expected=- means the ledger did not state a count
LEDGER_SCOPE: --ledger-remeasure reads BYTES ONLY: newline count (`wc -l` semantics), byte size and md5.  It is a transcription check, never a mathematical one: no file measured here is evidence for any theorem.
scripts/gate_round35.py lines=3261 expected=3261 md5=4a5348a662455fe9972ee3b43baa1a8d MATCH
  ledger_bytes=150987 delta=+0
scratch-codex/persist-a-width/A304CutFreeClosedFormEight.lean lines=441 expected=500 md5=a3c91201954d524d31eb50b8bbd9eb1b MISMATCH
  ledger_bytes=20438 delta=-59
scratch-codex/persist-b/S113LayerTableMinimalPeriodSelfContained.lean lines=195 expected=- md5=25adef0a1839b1ddda944f88861c56f9 NO_EXPECTED
  ledger_bytes=9570 delta=n/a
LEDGER_MATCH=1
LEDGER_NO_EXPECTED=1 (informational; not a mismatch)
LEDGER_MISMATCH=1
LEDGER_VERDICT=MISMATCH
```

`LEDGER_MISMATCH=1` → exit **1**; `NO_EXPECTED` does **not** count as a
mismatch (an unchecked row is not a failed row) and a missing file is always a
`MISMATCH`, never a silent match.

---

## 9. `--fix-move`: dry by default, idempotent when applied

### 9.1 On the live round-35 archive — dry run, nothing moved

```
FIX_MOVE_MODE=DRY_RUN (default; pass --apply to move)
FIX_MOVE archive=research/gate-logs-2026-12-10-round35 dry_run=True subjects=7
ARCHIVE_ENTRIES=6
MOVE_ELIGIBLE=1
  WOULD_MOVE S113LayerTableMinimalPeriodSelfContained.lead-recompile.log -> research/gate-logs-2026-12-10-round35/_misfiled/S113LayerTableMinimalPeriodSelfContained.lead-recompile.log md5=9f73a1c17b3164caf303d679c4d04c91 BYTES_PRESERVED=yes
MISFILED_REMAINING=1 (dry run: nothing was moved, so this is the same as MOVE_ELIGIBLE)
DIR_DIGEST_BEFORE=79303fa2d430f6f1d16576d291bfcf74
DIR_DIGEST_AFTER =79303fa2d430f6f1d16576d291bfcf74
DIR_UNCHANGED=yes
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER; a DRY_RUN must print DIR_UNCHANGED=yes as well
```

`MOVE_ELIGIBLE=1` (the Lead's `.lead-recompile.log` trace is not a manifest
subject), `WOULD_MOVE`, `DIR_UNCHANGED=yes`, exit 0, and the directory listing
immediately afterwards still contains the file (see the archive log's final
section).

### 9.2 On a disposable copy — dry, then apply, then apply again

```
$ python3 scripts/gate_round35.py --fix-move --archive /tmp/fix35 --manifest <7 modules> --min-age 0
FIX_MOVE_MODE=DRY_RUN (default; pass --apply to move)
FIX_MOVE archive=../../tmp/fix35 dry_run=True subjects=7
ARCHIVE_ENTRIES=6
MOVE_ELIGIBLE=1
  WOULD_MOVE S113LayerTableMinimalPeriodSelfContained.lead-recompile.log -> ../../tmp/fix35/_misfiled/S113LayerTableMinimalPeriodSelfContained.lead-recompile.log md5=9f73a1c17b3164caf303d679c4d04c91 BYTES_PRESERVED=yes
MISFILED_REMAINING=1 (dry run: nothing was moved, so this is the same as MOVE_ELIGIBLE)
DIR_DIGEST_BEFORE=79303fa2d430f6f1d16576d291bfcf74
DIR_DIGEST_AFTER =79303fa2d430f6f1d16576d291bfcf74
DIR_UNCHANGED=yes
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER; a DRY_RUN must print DIR_UNCHANGED=yes as well
EXIT=0
```

```
$ python3 scripts/gate_round35.py --fix-move --archive /tmp/fix35 --apply --manifest <7 modules> --min-age 0
FIX_MOVE_MODE=APPLY
FIX_MOVE archive=../../tmp/fix35 dry_run=False subjects=7
ARCHIVE_ENTRIES=6
MOVE_ELIGIBLE=1
  MOVED S113LayerTableMinimalPeriodSelfContained.lead-recompile.log -> ../../tmp/fix35/_misfiled/S113LayerTableMinimalPeriodSelfContained.lead-recompile.log md5=9f73a1c17b3164caf303d679c4d04c91 BYTES_PRESERVED=yes
MISFILED_REMAINING=0
DIR_DIGEST_BEFORE=79303fa2d430f6f1d16576d291bfcf74
DIR_DIGEST_AFTER =1e45c7235b77dbc5f2188f36c46af7ad
DIR_UNCHANGED=NO
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER; a DRY_RUN must print DIR_UNCHANGED=yes as well
EXIT=0
```

```
$ python3 scripts/gate_round35.py --fix-move --archive /tmp/fix35 --apply --manifest <7 modules> --min-age 0
FIX_MOVE_MODE=APPLY
FIX_MOVE archive=../../tmp/fix35 dry_run=False subjects=7
ARCHIVE_ENTRIES=6
MOVE_ELIGIBLE=0
MISFILED_REMAINING=0
DIR_DIGEST_BEFORE=1e45c7235b77dbc5f2188f36c46af7ad
DIR_DIGEST_AFTER =1e45c7235b77dbc5f2188f36c46af7ad
DIR_UNCHANGED=yes
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER; a DRY_RUN must print DIR_UNCHANGED=yes as well
EXIT=0
```

Run 1 (dry): `MOVE_ELIGIBLE=1`, digest unchanged. Run 2 (`--apply`): one file
moved, digest changes, `BYTES_PRESERVED=yes`. Run 3 (`--apply` again):
`MOVE_ELIGIBLE=0` and the **same** `DIR_DIGEST_AFTER` as run 2 — the idempotence
required since round 33, now also guarded on the default path.

---

## 10. What this document does NOT establish

* No Lean module was compiled, and no `#print axioms` row was produced by this
  tool. `PASS` is a statement about a **record**, never about a theorem.
* `--ledger-remeasure` reads bytes only: a `MATCH` says a line count was copied
  correctly, not that the file means anything.
* `PASS` with a `DEF_PROP_STATED` flag does **not** mean the obligation was
  discharged. It means the record says so, honestly, and the Lead — not this
  tool — decides what an open obligation does to a lane.
* The three verdict names `PASS`, `PASS_PARTIAL`, `REJECTED`/`MISSING_LOG`
  describe audibility of the *archive*; whether the underlying mathematics is
  right is out of scope here and stays with the deep-math review lane.
