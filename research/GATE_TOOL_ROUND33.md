FILE=scripts/gate_round33.py LANE=F8 ROUND=33
md5=358a335f98ff7d444a2e5c376d72537b  (Lead post-gate note; lane delivered eb3e03aa…)
lines=2188 (`wc -l`; 2189 `len(src.split("\n"))`)

# GATE_TOOL_ROUND33

Round-33 lane F8. An audit tool for a gate **archive**, plus a standalone
completeness checker. Supersedes `scripts/gate_round32.py` (which stays
byte-unchanged) and fixes the four defects round 32 exposed.

| item | value |
| :--- | :--- |
| tool | `scripts/gate_round33.py` |
| tool md5 | `358a335f98ff7d444a2e5c376d72537b` (`md5sum` reproduces; **Lead post-gate fix**, lane shipped `eb3e03aa…`) |
| tool lines | 2188 `wc -l` (2165 as delivered + 23-line Lead fix) |
| self-test | `SELFTEST_PASS=67/67` (`SELFTEST_POS=37/37`, `SELFTEST_NEG=30/30`) |
| format fix | `SELFTEST_FORMAT=PASS=67/DENOM=67` |
| artifact | `SELFTEST_ENCODES_ARTIFACT=0` |
| AST audit | `AST_SUBPROCESS_CALLS=0 AST_OUTSIDE_COMPILE_HELPER=0`, `SUBPROCESS_IMPORTED=False` |
| round-31 `--all` | `GATE_VERDICT=PARTIAL_PRESENT` (6 PASS + 4 PASS_PARTIAL), `MISSING_LOG=0` |
| round-32 `--archive-check` | `MISSING_LOG=7`, exit 1 — **the correct answer** |

Any hardcoded number in this document is either my own md5/line count or a
`SELFTEST_*` tally. Every audit number below was recounted from bytes by the
tool in the runs pasted in §4.

---

## 0. Answers in one screen

| question | answer |
| :--- | :--- |
| Does `--selftest` pass? | **yes**, `67/67` (37 positive + 30 negative), `SELFTEST=OK` |
| Is the self-test fitted to its own answers? | **no**, `SELFTEST_ENCODES_ARTIFACT=0`, proven by four mutated inputs |
| What does round-31's archive audit to? | `PARTIAL_PRESENT`: 6 `PASS` + 4 `PASS_PARTIAL`, 0 FAIL, 0 REJECTED, `MISSING_LOG=0` |
| What does round-32's archive audit to? | `REJECTED_PRESENT`: 7 of 7 `MISSING_LOG`, `MISSING_LOG=7`, exit 1 |
| How many rows differ from the Lead's hand gate? | **11 of 17** (round 31: 4; round 32: 7) — every difference is explained in §6 |
| Does `--fix-move` move twice? | **no**, run 1 moves 18, run 2 moves 0, digest identical |
| Was anything compiled? | **no**. No `subprocess` import, no `lake`, no `lean`, no `.olean` consulted |

---

## 1. Interface

Command line is a superset of `scripts/gate_round32.py`. Everything round 32
accepted still works, unchanged in meaning.

### 1.1 Flags

| flag | meaning |
| :--- | :--- |
| `--all` | audit every module of the selected manifest; print per-module blocks, the table, the completeness block, the aggregate, the input snapshot and the self AST audit |
| `--selftest`, `--self-test` | run the 67-assertion self-test (optionally followed by `--all`) |
| `--selftest-only` | run **only** the self-test and exit (never touches an archive for the aggregate) |
| `--archive-check` | **new.** check archive completeness only: print `MISSING_LOG=<n>` plus one `MISSING_LOG_ITEM module=… expected=… alt=…` line per missing log. Exit 1 if any log is missing or empty |
| `--modules M1,M2,…` | override the manifest with an explicit module list |
| `--module M` | audit exactly one module and print its block |
| `--round {31,32}` | select a manifest; **default is inferred from the `--archive` basename** (`…-round32` → round 32), else `31`. The resolved value is printed as `ROUND_RESOLVED=<k> (source=flag|archive-name|default)` |
| `--archive DIR` | the archive directory to audit (default: the round's own) |
| `--decl-dir D[,D2,…]` | declaration (`.summary`) search path; one path or a comma list |
| `--fix-move` | relocate records whose subject is not in the manifest to `_misfiled/`, preserving bytes |
| `--dry-run` | with `--fix-move`: report, move nothing |
| `--manifest a,b,c` | with `--fix-move`: the subjects that must stay put (default: every subject present, i.e. a no-op) |
| `--min-age S` | with `--fix-move`: never touch a file younger than `S` seconds (default 120; `0` disables) |
| `--scan FILE` | print targets, forbidden hits, and every `def … : Prop` with `parameterised=` |
| `--strip FILE` | print the de-commented source plus the length/newline invariants |
| `--json` | emit the whole audit as one JSON object (machine-readable; nothing else on stdout) |
| `--table` | emit only the compact per-module table |

### 1.2 Exit codes

| situation | exit |
| :--- | :--- |
| `--selftest` / `--selftest-only`, `SELFTEST=OK` | 0 |
| `--selftest`, any assertion fails | 1 |
| `--all`, aggregate `ALL_PASS` | 0 |
| `--all`, any other aggregate | 1 (a non-`ALL_PASS` result is a **result**, not a tool error) |
| `--archive-check`, `MISSING_LOG == 0` and no empty log | 0 |
| `--archive-check`, any missing or empty log | 1 |
| `--fix-move` | 0 |
| `--module M`, verdict `FAIL` | 1 |

---

## 2. What each mode measures (口径)

### 2.1 `printed` — the row rule (defect (b))

`#print axioms` emits **two** row shapes:

```
'LangtonsAnt.S106.s106_dirOf_mod4' depends on axioms: [propext, Quot.sound]
'LangtonsAnt.S106.s106_right4_eq_id' does not depend on any axioms
```

The rule, in force for every number this tool prints, is the **union**:

```
printed = #{ lines matching "depends on axioms"
             OR          "does not depend on any axioms" }
```

A counter written as `line.count("depends on axioms")` cannot see the second
shape and **under-counts by exactly the number of zero-axiom rows**. That
defective counter is kept alive on purpose as `naive_count()` so the gap can be
scored rather than hidden, and every module block prints all three numbers:

```
printed     18  = 17 `depends on axioms` + 1 `does not depend on any axioms`
zero_axiom  1 of 18 rows (rounded to `[]`)
naive_count 17  <-- the round-30 defect; it cannot see zero-axiom rows (under by 1)
```

A third, differently-written implementation (`count_printed_chars`, a character
scan with no line splitting and no `strip()`) must agree on every real archive
log; if it did not, the run would report
`ARTIFACT_CHECK two_independent_counters_agree_on_archive=NO`.

Lines that begin with a quoted name but match neither shape are counted as
`unshaped` and are a `FAIL` — never silently dropped.

### 2.2 `targets` — the source rule

`targets` = number of lines matching `^#print axioms` in the **comment-stripped**
source, column 0 only. Indented occurrences are counted separately and reported
as `INDENTED_TARGETS=<n>` (a `REJECTED`), because the `^` rule does not see them
and a silent inclusion would inflate `targets`.

Comment stripping is a real Lean stripper: nested `/- … -/`, `--` to end of
line, string literals with escapes, character literals, identifier ticks.
Removed bytes become spaces, so byte offsets and newlines are preserved
(asserted by `neg_stripper_preserves_offsets`).

### 2.3 `MISSING_LOG` — defect (a)

Round 32 reported a missing log as `RECORD_ABSENT` folded into a
`REJECTED_PRESENT` aggregate: a reader could not distinguish *"the log was never
archived"* from *"the log was audited and rejected"*. Now:

* every audit reason for a missing log begins
  `MISSING_LOG module=<M> expected=<path1> alt=<path2>` and names **both**
  candidate filenames (`.log`, `.lean.log`);
* `--all` always prints a dedicated `ARCHIVE_COMPLETENESS` block with
  `MISSING_LOG=<n>` and `RECORD_COMPLETE=yes|no`;
* `--archive-check` is a standalone mode that prints only that block and exits 1;
* `MISSING_DECL` (no `.summary`) is reported **separately** and does *not*
  inflate `MISSING_LOG` — logs and declarations are different records, and
  conflating them is the confusion this fixes;
* the audit never borrows another round's bytes: the expected path is built from
  `--archive` only.

### 2.4 The four verdict names (computed, never asserted)

| verdict | meaning |
| :--- | :--- |
| `PASS` | every axis agrees: log present and non-empty, no `sorryAx`, no `error:`, no unshaped row, `printed == targets`, one row per target name, no forbidden token, `EXIT=0` declared, every declared count recomputes, at least one inhabited-witness row |
| `PASS_PARTIAL` | auditable and internally consistent, but a `def … : Prop` exists **or** the log carries no inhabited-witness row |
| `REJECTED` | not auditable: `MISSING_LOG`, no `EXIT=` declared, a declared count disagrees with the recount, indented targets, or a `private theorem`/`private lemma` |
| `FAIL` | a real failure in the record: empty log, `sorryAx` in the log, an `error:` line, unshaped row, `EXIT` declared nonzero, md5 drift, `printed != targets`, `printed == 0`, or a forbidden token in de-commented code |

Aggregates are the **worst** verdict, named `ALL_PASS` / `PARTIAL_PRESENT` /
`REJECTED_PRESENT` / `FAIL`.

### 2.5 `EXIT` is a declaration, never an observation

Every printout says `EXIT=<n>(declared)` and names the `.summary` it came from.
This tool has no way to observe an exit status and never says it did.

### 2.6 `def … : Prop` versus a theorem

`def <name> : Prop` is a **bare stated conjecture**; `def <name> <params> : Prop`
is a **parameterised predicate definition**. Neither is a theorem and neither
can own a `#print axioms` row, so a module that has one is `PASS_PARTIAL`, never
`PASS`. The `parameterised=` flag is printed so the two can be told apart —
which matters, because **only the bare form is an open obligation** (§7).

### 2.7 The witness axis

`inhabited_witness` = log rows whose declaration basename matches
`^(witness|inhabited|nonvacuous)` after a `.` or `_`, plus the sub-count whose
axiom list is empty. If the log has printed rows and none matches, the module is
`PASS_PARTIAL` with `WITNESS_ABSENT`. See §7.2 for what that does **not** mean.

---

## 3. The four defects, and the evidence they are fixed

### (a) archive missing logs

Round 32 folded `RECORD_ABSENT` into `REJECTED_PRESENT`. Round 33 prints the
number and the paths (§2.3). Live evidence — the exact required command:

```
$ python3 scripts/gate_round33.py --archive-check --archive research/gate-logs-2026-12-10-round32
```

```
ROUND_RESOLVED=32 (source=archive-name)
ARCHIVE_CHECK archive=research/gate-logs-2026-12-10-round32 modules=7
ARCHIVE_EXISTS=NO
ARCHIVE_CHECK_RULE: a module's log is `<M>.log` or `<M>.lean.log` in the archive; bytes are never borrowed from another round
MISSING_LOG_ITEM module=S108CandidateGeomAllResidues expected=research/gate-logs-2026-12-10-round32/S108CandidateGeomAllResidues.log alt=research/gate-logs-2026-12-10-round32/S108CandidateGeomAllResidues.lean.log
MISSING_LOG_ITEM module=S109LayerTablePeriodicityUnderShift expected=research/gate-logs-2026-12-10-round32/S109LayerTablePeriodicityUnderShift.log alt=research/gate-logs-2026-12-10-round32/S109LayerTablePeriodicityUnderShift.lean.log
MISSING_LOG_ITEM module=A300CutFreeEightTenCriterion expected=research/gate-logs-2026-12-10-round32/A300CutFreeEightTenCriterion.log alt=research/gate-logs-2026-12-10-round32/A300CutFreeEightTenCriterion.lean.log
MISSING_LOG_ITEM module=A301CutFreeLowerBoundSharp expected=research/gate-logs-2026-12-10-round32/A301CutFreeLowerBoundSharp.log alt=research/gate-logs-2026-12-10-round32/A301CutFreeLowerBoundSharp.lean.log
MISSING_LOG_ITEM module=BP146PortVoltageExtremalStructure expected=research/gate-logs-2026-12-10-round32/BP146PortVoltageExtremalStructure.log alt=research/gate-logs-2026-12-10-round32/BP146PortVoltageExtremalStructure.lean.log
MISSING_LOG_ITEM module=Round142RankUsedUnboundedProof expected=research/gate-logs-2026-12-10-round32/Round142RankUsedUnboundedProof.log alt=research/gate-logs-2026-12-10-round32/Round142RankUsedUnboundedProof.lean.log
MISSING_LOG_ITEM module=CaseI96Family18Assembly expected=research/gate-logs-2026-12-10-round32/CaseI96Family18Assembly.log alt=research/gate-logs-2026-12-10-round32/CaseI96Family18Assembly.lean.log
LOG_PRESENT=0
LOG_EMPTY=0
MISSING_LOG=7
MISSING_DECL=0 (informational; a missing `.summary` is NOT a missing log)
ARCHIVE_CHECK_VERDICT=INCOMPLETE
```

`MISSING_LOG=7`, exit 1. **Nothing was fabricated to make this pass:** the
directory `research/gate-logs-2026-12-10-round32/` was not created, no log was
copied in, and no `--archive` fallback to round 31 is attempted.

The positive and negative controls are `pos_a_missing_log_is_named_with_path`,
`pos_a_missing_log_is_not_reported_as_a_failure`,
`pos_a_archive_check_counts_missing_and_empty` (1 missing + 1 empty detected on
a synthetic archive) and `neg_a_archive_check_complete_is_zero` (a complete
synthetic archive reports `missing=0`).

### (b) zero-axiom counting in both forms

Scored twice, from both directions:

| case | assertion | why it cannot be faked |
| :--- | :--- | :--- |
| `pos_b_zero_axiom_rows_are_counted` | 2 shaped + 3 zero-axiom rows ⇒ `printed == 5`, `n_ax == 2`, `n_noax == 3` | the 5 is literal arithmetic written in the case |
| `pos_b_naive_counter_would_undercount` | `naive == 2` and `printed − naive == 3` | it asserts the *defect* as a number |
| `pos_b_zero_axiom_only_log_counts_three` | a log of **only** `does not depend on any axioms` rows ⇒ `printed == 3`, `n_ax == 0` | the naive counter gives 0/3 here |
| `pos_b_zero_axiom_only_log_defeats_naive_zero` | same log ⇒ `naive == 0` while `printed == 3` | proves the union is doing the work |
| `neg_b_union_is_not_the_naive_counter` | `naive == 0`, union `== 3`, char-scan `== 3` | negative direction: the union, not the naive counter, is under test |
| `pos_b_second_counter_agrees_with_first` | independent character scan also gives 5 | two implementations of one rule |

Every real module block prints all three numbers side by side, and the archive
total is visible in §4 (e.g. `S104` `printed=39` vs `naive=19`).

### (c) `SELFTEST_PASS=<passed>/<P+N>`

```
SELFTEST_POS=37/37
SELFTEST_NEG=30/30
SELFTEST_PASS=67/67
SELFTEST_FORMAT=PASS=67/DENOM=67 (denominator is P+N=37+30=67, not the numerator)
```

The numerator and the denominator are printed from **different expressions**
(`good` and `len(cases)`), and the next line spells out `P+N` from the two
counts. Round 30 shipped `SELFTEST_PASS=50/44`; round 32's F9 lane shipped
`SELFTEST_PASS=20/30`. Neither is possible here: `good` is a count of passing
cases and `total` is `len(cases)`, and the self-test asserts
`len(pos) >= 15 and len(neg) >= 15` before it will print `SELFTEST=OK`.

### (d) `--fix-move` idempotence

Two consecutive runs on a `/tmp` copy of the round-31 archive, moving the eight
records whose subject is **not** in the two-subject manifest:

```
$ run 1
FIX_MOVE archive=../../tmp/r33_fixarch dry_run=False subjects=2
ARCHIVE_ENTRIES=21
MOVE_ELIGIBLE=18
  MOVED A299CutFreeThreeQuarterBound.log -> ../../tmp/r33_fixarch/_misfiled/A299CutFreeThreeQuarterBound.log md5=441f42fdf3f1133416e7f4f7c4b58c7b BYTES_PRESERVED=yes
  MOVED BP144TurnAnglePopcountIdentity.attempts.log -> ../../tmp/r33_fixarch/_misfiled/BP144TurnAnglePopcountIdentity.attempts.log md5=6b1fac85689d123513c14327b96b2180 BYTES_PRESERVED=yes
  MOVED BP144TurnAnglePopcountIdentity.lean.log -> ../../tmp/r33_fixarch/_misfiled/BP144TurnAnglePopcountIdentity.lean.log md5=f00a041592948552ca554091e0e69fbf BYTES_PRESERVED=yes
  MOVED BP145PortVoltageSlackBound.log -> ../../tmp/r33_fixarch/_misfiled/BP145PortVoltageSlackBound.log md5=b83291028b72253c620d8c4c73959ce0 BYTES_PRESERVED=yes
  MOVED CaseI95EighteenthFamilyPrefix.lean.log -> ../../tmp/r33_fixarch/_misfiled/CaseI95EighteenthFamilyPrefix.lean.log md5=0c3f042bf8bc2c32bf2382f93fb762dc BYTES_PRESERVED=yes
  MOVED CaseI95EighteenthFamilyPrefix.summary -> ../../tmp/r33_fixarch/_misfiled/CaseI95EighteenthFamilyPrefix.summary md5=ef3cfbdfce6682091d1111592fae7c41 BYTES_PRESERVED=yes
  MOVED Round139RankOneRungNine.lean.log -> ../../tmp/r33_fixarch/_misfiled/Round139RankOneRungNine.lean.log md5=61262ee8b85aabd3b4a2900667ab1ae5 BYTES_PRESERVED=yes
  MOVED Round139RankOneRungNine.summary -> ../../tmp/r33_fixarch/_misfiled/Round139RankOneRungNine.summary md5=4b9733aebfa3942a28ce4f149e51d26a BYTES_PRESERVED=yes
  MOVED Round140RankUsedFiniteWindowGate.attempts.log -> ../../tmp/r33_fixarch/_misfiled/Round140RankUsedFiniteWindowGate.attempts.log md5=746462393cd78d81c2fd51a68ba6b3af BYTES_PRESERVED=yes
  MOVED Round140RankUsedFiniteWindowGate.lean.log -> ../../tmp/r33_fixarch/_misfiled/Round140RankUsedFiniteWindowGate.lean.log md5=1c3d34f9481d3f13145efeac94485e63 BYTES_PRESERVED=yes
  MOVED Round141RankUsedPerWordThreshold.log -> ../../tmp/r33_fixarch/_misfiled/Round141RankUsedPerWordThreshold.log md5=3b5e95a27b5229f5cb888dbc6a986777 BYTES_PRESERVED=yes
  MOVED S103SurvivorPopcountParity.attempts.log -> ../../tmp/r33_fixarch/_misfiled/S103SurvivorPopcountParity.attempts.log md5=94a3f72dae6d03afe648644d2d12b4b0 BYTES_PRESERVED=yes
  MOVED S103SurvivorPopcountParity.lean.log -> ../../tmp/r33_fixarch/_misfiled/S103SurvivorPopcountParity.lean.log md5=64dc439e595d542d6e2986863ddd51bc BYTES_PRESERVED=yes
  MOVED S104TraceDriftConcatSplit.attempts.log -> ../../tmp/r33_fixarch/_misfiled/S104TraceDriftConcatSplit.attempts.log md5=cc51e599fe6e14f9a87b40d6595f1b74 BYTES_PRESERVED=yes
  MOVED S104TraceDriftConcatSplit.lean.log -> ../../tmp/r33_fixarch/_misfiled/S104TraceDriftConcatSplit.lean.log md5=3701bfbb602a74e5639fcfcabc117a0a BYTES_PRESERVED=yes
  MOVED S106CandidateGeomParityResidueTwo.log -> ../../tmp/r33_fixarch/_misfiled/S106CandidateGeomParityResidueTwo.log md5=6ca1bbe66493942abd257261ca809e5b BYTES_PRESERVED=yes
  MOVED S107LayerTablePeriodMinimal.lean.log -> ../../tmp/r33_fixarch/_misfiled/S107LayerTablePeriodMinimal.lean.log md5=b1f317db0eb9f55bda1967a06675fa78 BYTES_PRESERVED=yes
  MOVED S107LayerTablePeriodMinimal.summary -> ../../tmp/r33_fixarch/_misfiled/S107LayerTablePeriodMinimal.summary md5=cbc688d0cd280c1ad4f2e0639c921832 BYTES_PRESERVED=yes
MISFILED_REMAINING=0
DIR_DIGEST_BEFORE=fa47aa25eefabb74f401cc0894900f6c
DIR_DIGEST_AFTER =6373220c00d0c4e4bda1e4527389781a
DIR_UNCHANGED=NO
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER

$ run 2
FIX_MOVE archive=../../tmp/r33_fixarch dry_run=False subjects=2
ARCHIVE_ENTRIES=4
MOVE_ELIGIBLE=0
MISFILED_REMAINING=0
DIR_DIGEST_BEFORE=6373220c00d0c4e4bda1e4527389781a
DIR_DIGEST_AFTER =6373220c00d0c4e4bda1e4527389781a
DIR_UNCHANGED=yes
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER
```

Run 1: `MOVE_ELIGIBLE=18`, digest `fa47aa25…` → `6373220c…`.
Run 2: `MOVE_ELIGIBLE=0`, digest `6373220c…` → `6373220c…`, `DIR_UNCHANGED=yes`.
`MISFILED_REMAINING=0` after run 1 and after run 2.

The obvious objection — that the second run is a no-op because the first run
succeeded for a trivial reason — is answered by the assertion
`neg_d_fixmove_second_run_leaves_digest_identical`, which requires
`run2_moved == 0` **and** `dg1 == dg2` **and** `remaining == 0`, plus
`pos_d_fixmove_moves_once_then_zero`, which requires run 1 to move exactly 2
files with `BYTES_PRESERVED=yes` and to leave `NOTES.md` and the in-manifest
`.summary` untouched.

On the real archive the command is a documented no-op, and running it twice
changes nothing:

```
$ run 1
FIX_MOVE archive=research/gate-logs-2026-12-10-round31 dry_run=False subjects=13
ARCHIVE_ENTRIES=21
MOVE_ELIGIBLE=0
MISFILED_REMAINING=0
DIR_DIGEST_BEFORE=fa47aa25eefabb74f401cc0894900f6c
DIR_DIGEST_AFTER =fa47aa25eefabb74f401cc0894900f6c
DIR_UNCHANGED=yes
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER

$ run 2
FIX_MOVE archive=research/gate-logs-2026-12-10-round31 dry_run=False subjects=13
ARCHIVE_ENTRIES=21
MOVE_ELIGIBLE=0
MISFILED_REMAINING=0
DIR_DIGEST_BEFORE=fa47aa25eefabb74f401cc0894900f6c
DIR_DIGEST_AFTER =fa47aa25eefabb74f401cc0894900f6c
DIR_UNCHANGED=yes
FIX_MOVE_RULE: run this command twice; the second run must print MOVE_ELIGIBLE=0 and the same DIR_DIGEST_AFTER
```

---

## 4. Real runs (verbatim)

### 4.1 `--selftest`

```
$ python3 scripts/gate_round33.py --selftest          # exit 0
```

```
SELFTEST_CASE pos  pos_b_zero_axiom_rows_are_counted                    PASS  printed=5 (want 5 = 2+3) n_ax=2 n_noax=3
SELFTEST_CASE pos  pos_b_naive_counter_would_undercount                 PASS  naive=2 (want 2) shortfall=3 (want 3)
SELFTEST_CASE pos  pos_b_second_counter_agrees_with_first               PASS  char-scan=5 (want 5)
SELFTEST_CASE pos  pos_b_zero_axiom_only_log_counts_three               PASS  printed=3 (want 3) n_ax=0 (want 0) n_noax=3 (want 3)
SELFTEST_CASE pos  pos_b_zero_axiom_only_log_defeats_naive_zero         PASS  naive=0 (want 0) printed=3 (want 3) -- naive would print 0/3
SELFTEST_CASE neg  neg_b_union_is_not_the_naive_counter                 PASS  naive=0 union=3 char=3 (the union, not the naive counter, is the rule under test)
SELFTEST_CASE pos  pos_sorry_plain                                      PASS  hits=['sorry'] want=['sorry']
SELFTEST_CASE pos  pos_sorry_after_line_comment                         PASS  hits=['sorry'] want=['sorry']
SELFTEST_CASE pos  pos_admit                                            PASS  hits=['admit'] want=['admit']
SELFTEST_CASE pos  pos_custom_axiom_decl                                PASS  hits=['custom axiom decl'] want=['custom axiom decl']
SELFTEST_CASE pos  pos_native_decide                                    PASS  hits=['native_decide'] want=['native_decide']
SELFTEST_CASE pos  pos_ofReduceBool                                     PASS  hits=['Lean.ofReduceBool'] want=['Lean.ofReduceBool']
SELFTEST_CASE pos  pos_implemented_by                                   PASS  hits=['implemented_by'] want=['implemented_by']
SELFTEST_CASE pos  pos_private_theorem                                  PASS  hits=['private theorem'] want=['private theorem']
SELFTEST_CASE pos  pos_private_lemma                                    PASS  hits=['private lemma', 'private theorem'] want=['private lemma', 'private theorem']
SELFTEST_CASE pos  pos_string_literal_does_not_shield_real_sorry        PASS  hits=['sorry'] want=['sorry']
SELFTEST_CASE pos  pos_char_literal_does_not_eat_line                   PASS  hits=['sorry'] want=['sorry']
SELFTEST_CASE pos  pos_defprop_parameterised                            PASS  hits=[] want=[] def:Prop=['a298_MatchAtUniform'] want=['a298_MatchAtUniform']
SELFTEST_CASE pos  pos_defprop_bare                                     PASS  hits=[] want=[] def:Prop=['s106_open'] want=['s106_open']
SELFTEST_CASE pos  pos_defprop_multiline_params                         PASS  hits=[] want=[] def:Prop=['two'] want=['two']
SELFTEST_CASE pos  pos_sorryAx_from_log_only                            PASS  sorryAx=1 (want >=1) printed=2 source_hits=[]
SELFTEST_CASE pos  pos_log_error_line_detected                          PASS  errors=[(1, 'x.lean:3:0: error: boom')]
SELFTEST_CASE pos  pos_clean_record_passes_with_witness                 PASS  verdict=PASS printed=2/2 reasons=[]
SELFTEST_CASE pos  pos_a_missing_log_is_named_with_path                 PASS  verdict=REJECTED names_module_and_both_expected_paths=True
SELFTEST_CASE pos  pos_a_missing_log_is_not_reported_as_a_failure       PASS  verdict=REJECTED missing_log=True (a missing record is REJECTED, never FAIL)
SELFTEST_CASE neg  neg_a_archive_check_complete_is_zero                 PASS  missing=0 empty=0 complete=True
SELFTEST_CASE pos  pos_a_archive_check_counts_missing_and_empty         PASS  missing=1 (want 1) empty=1 (want 1) states=['OK', 'MISSING_LOG', 'EMPTY_LOG']
SELFTEST_CASE pos  pos_md5_drift_is_FAIL                                PASS  verdict=FAIL reasons=['MD5_DRIFT declared=00000000000000000000000000000000 source=95712963c13c0805d49cbc7c4f3bae48']
SELFTEST_CASE pos  pos_no_declaration_is_REJECTED                       PASS  verdict=REJECTED reasons=['SOURCE_UNRESOLVED (no manifest path, no declaration path, no search hit)', 'NO_DECLARATION no `<M>.summary` in ../../tmp/gate33-selftest-khixl402/rec_NoDecl']
SELFTEST_CASE pos  pos_summary_without_EXIT_line_is_REJECTED            PASS  verdict=REJECTED reasons=['NO_EXIT_DECLARED (no `EXIT=` in ../../tmp/gate33-selftest-khixl402/rec_NoExitLine/NoExitLine.summary)']
SELFTEST_CASE pos  pos_EXIT_nonzero_is_FAIL                             PASS  verdict=FAIL reasons=['EXIT_DECLARED_NONZERO 1']
SELFTEST_CASE pos  pos_printed_below_targets_is_FAIL                    PASS  verdict=FAIL printed=2 targets=3 reasons=['UNPRINTED_TARGETS printed=2 targets=3', "UNPRINTED_BY_NAME ['two', 'three']"]
SELFTEST_CASE pos  pos_zero_axiom_drift_is_REJECTED                     PASS  verdict=REJECTED reasons=['ZERO_AXIOM_DRIFT declared=0 recounted=1']
SELFTEST_CASE pos  pos_parameterised_obligation_is_PARTIAL              PASS  verdict=PASS_PARTIAL def:Prop=[('open_goal', True)] reasons=["DEF_PROP_OBLIGATION parameterised=['open_goal'] bare=[] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)"]
SELFTEST_CASE pos  pos_no_witness_row_is_PARTIAL                        PASS  verdict=PASS_PARTIAL witnesses=0 reasons=['WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)']
SELFTEST_CASE pos  pos_d_fixmove_moves_once_then_zero                   PASS  run1=2 (want 2) run2=0 (want 0) doc_kept=True
SELFTEST_CASE neg  neg_d_fixmove_second_run_leaves_digest_identical     PASS  run2_moved=0 digests_equal=True remaining=0
SELFTEST_CASE pos  pos_ast_finds_subprocess_in_compile_helper           PASS  findings=[{'line': 3, 'call': 'subprocess.run', 'helper': 'compile_module'}] outside=0
SELFTEST_CASE pos  pos_ast_flags_subprocess_outside_helper              PASS  outside=[{'line': 3, 'call': 'subprocess.run', 'helper': 'audit'}]
SELFTEST_CASE neg  neg_block_comment_sorry                              PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_nested_block_comment                             PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_line_comment                                     PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_docstring_header_like_the_real_modules           PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_string_literal_sorry                             PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_identifier_containing_sorry                      PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_def_nat_and_arrow_not_prop                       PASS  hits=[] want=[] def:Prop=[] want=[]
SELFTEST_CASE neg  neg_defprop_inside_comment                           PASS  hits=[] want=[] def:Prop=[] want=[]
SELFTEST_CASE neg  neg_theorem_with_prop_typed_binder                   PASS  hits=[] want=[] def:Prop=[] want=[]
SELFTEST_CASE neg  neg_custom_axiom_as_argument_name                    PASS  hits=[] want=[]
SELFTEST_CASE neg  neg_clean_log_no_sorryAx_no_error                    PASS  sorryAx=0 printed=2 errors=[]
SELFTEST_CASE neg  neg_stripper_exact                                   PASS  stats={'block': 1, 'line': 2, 'string': 1, 'char': 1}
SELFTEST_CASE neg  neg_stripper_preserves_offsets                       PASS  len_in=43 len_out=43
SELFTEST_CASE neg  neg_ast_no_subprocess_in_this_tool                   PASS  findings=[] subprocess_imported=False
SELFTEST_CASE neg  neg_md5_of_this_tool_stable_across_two_reads         PASS  md5=eb3e03aaae427054b0fe48c54346462e
SELFTEST_CASE neg  neg_reg_parameterised_a298_MatchAtUniform            PASS  found=[('a298_MatchAtUniform', 66, 'Prop', True)] want=(a298_MatchAtUniform,line 66,Prop,params=True) all=['a298_MatchAtUniform']
SELFTEST_CASE neg  neg_reg_bare_s106_open                               PASS  found=[('s106_open', 199, 'Prop', False)] want=(s106_open,line 199,Prop,params=False) all=['s106_open']
SELFTEST_CASE neg  neg_real_targets_match_declaration_A297CutFreeDensityThreePoints PASS  recounted targets=11 declared=11 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_A298CutFreeMatchCriterion PASS  recounted targets=15 declared=15 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_A299CutFreeThreeQuarterBound PASS  recounted targets=18 declared=18 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_BP144TurnAnglePopcountIdentity PASS  recounted targets=15 declared=15 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_BP145PortVoltageSlackBound PASS  recounted targets=10 declared=10 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_Round140RankUsedFiniteWindowGate PASS  recounted targets=12 declared=12 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_Round141RankUsedPerWordThreshold PASS  recounted targets=10 declared=10 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_S103SurvivorPopcountParity PASS  recounted targets=14 declared=14 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_S104TraceDriftConcatSplit PASS  recounted targets=39 declared=39 hits=[]
SELFTEST_CASE neg  neg_real_targets_match_declaration_S106CandidateGeomParityResidueTwo PASS  recounted targets=12 declared=12 hits=[]
SELFTEST_CASE pos  pos_artifact_mutation_detected                       PASS  clean=PASS{} m1=FAIL{UNPRINTED_TARGETS printed=1 targets=2;UNPRINTED_BY_NAME ['witness_one'];PRINTED_DRIFT decl} m2=FAIL{SOURCE_FORBIDDEN sorry at line 1} m3=FAIL{EXIT_DECLARED_NONZERO 1} m4=FAIL{UNSHAPED_LOG_ROWS=1 (quoted-name lines matching neither row shape);UNPRINTED_TARGETS print}
SELFTEST_POS=37/37
SELFTEST_NEG=30/30
SELFTEST_PASS=67/67
SELFTEST_FORMAT=PASS=67/DENOM=67 (denominator is P+N=37+30=67, not the numerator)
ARTIFACT_CHECK expectations_are_literal_constants=True (66/67 literal; probe_cases_exempt_from_literal_rule=['pos_artifact_mutation_detected'])
ARTIFACT_CHECK two_independent_counters_agree_on_archive=yes (18 files)
ARTIFACT_CHECK real_file_controls_use_declared_targets=10/10
ARTIFACT_PROBE clean_record=PASS{}
ARTIFACT_PROBE mutant_dropped_zero_axiom_row=FAIL{UNPRINTED_TARGETS printed=1 targets=2;UNPRINTED_BY_NAME ['witness_one'];PRINTED_DRIFT decl}
ARTIFACT_PROBE mutant_planted_sorry_in_code=FAIL{SOURCE_FORBIDDEN sorry at line 1}
ARTIFACT_PROBE mutant_declared_EXIT_1=FAIL{EXIT_DECLARED_NONZERO 1}
ARTIFACT_PROBE mutant_unshaped_row=FAIL{UNSHAPED_LOG_ROWS=1 (quoted-name lines matching neither row shape);UNPRINTED_TARGETS print}
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST=OK
```

### 4.2 `--all --archive research/gate-logs-2026-12-10-round31`

```
$ python3 scripts/gate_round33.py --all --archive research/gate-logs-2026-12-10-round31   # exit 1
```

```
==============================================================================
GATE_ROUND33 AUDIT -- round=31 (read-only, no Lean run)
REPO=/root/langtonsant
ARCHIVE=research/gate-logs-2026-12-10-round31 (exists=yes)
DECL_DIRS=research/gate-logs-2026-12-10-round30, research/gate-logs-2026-12-10-round31 (declarations only; EXIT is never observed)
PRINTED_RULE: lines matching 'depends on axioms' OR 'does not depend on any axioms'
TARGETS_RULE: lines matching '^#print axioms' in the comment-stripped source
==============================================================================
ARCHIVE_FILES=21
ARCHIVE_BY_KIND {'ATTEMPTS': 5, 'LOG': 13, 'SUMMARY': 3}
ARCHIVE_SUBJECTS=13 ['A297CutFreeDensityThreePoints', 'A298CutFreeMatchCriterion', 'A299CutFreeThreeQuarterBound', 'BP144TurnAnglePopcountIdentity', 'BP145PortVoltageSlackBound', 'CaseI95EighteenthFamilyPrefix', 'Round139RankOneRungNine', 'Round140RankUsedFiniteWindowGate', 'Round141RankUsedPerWordThreshold', 'S103SurvivorPopcountParity', 'S104TraceDriftConcatSplit', 'S106CandidateGeomParityResidueTwo', 'S107LayerTablePeriodMinimal']
ARCHIVE_LOG_SUBJECTS=13 ['A297CutFreeDensityThreePoints', 'A298CutFreeMatchCriterion', 'A299CutFreeThreeQuarterBound', 'BP144TurnAnglePopcountIdentity', 'BP145PortVoltageSlackBound', 'CaseI95EighteenthFamilyPrefix', 'Round139RankOneRungNine', 'Round140RankUsedFiniteWindowGate', 'Round141RankUsedPerWordThreshold', 'S103SurvivorPopcountParity', 'S104TraceDriftConcatSplit', 'S106CandidateGeomParityResidueTwo', 'S107LayerTablePeriodMinimal']
------------------------------------------------------------------------------
MANIFEST (round 31, 10 modules)
------------------------------------------------------------------------------
MODULE A297CutFreeDensityThreePoints
  source      scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean  md5=36008f94bb33fa2f463b72dd4c586057  [manifest(scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean)]
  log         research/gate-logs-2026-12-10-round31/A297CutFreeDensityThreePoints.lean.log  size=842 md5=1cee0e8346db8bc75e49c592b2836a24
  printed     11  = 9 `depends on axioms` + 2 `does not depend on any axioms`
  zero_axiom  2 of 11 rows (rounded to `[]`)
  naive_count 9  <-- the round-30 defect; it cannot see zero-axiom rows (under by 2)
  sorryAx     0  (log bytes only)
  targets     11  (`^#print axioms` in de-commented source; theorems=11)
  declaration research/gate-logs-2026-12-10-round30/A297CutFreeDensityThreePoints.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   a297_cutFree_witness_L6['propext', 'Quot.sound']
  attempts    ATTEMPTS_AGREES rows=11
  BASIS (EXIT=0(declared), printed=11/11, inhabited_witness=1(axiom_free=0))
  MODULE_VERDICT A297CutFreeDensityThreePoints = PASS
------------------------------------------------------------------------------
MODULE A298CutFreeMatchCriterion
  source      scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean  md5=eb7b078561080372fae8ae7b02aa8613  [manifest(scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean)]
  log         research/gate-logs-2026-12-10-round31/A298CutFreeMatchCriterion.log  size=1243 md5=d28b2b1636faa9005d488dc09787c248
  printed     15  = 12 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 15 rows (rounded to `[]`)
  naive_count 12  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     15  (`^#print axioms` in de-commented source; theorems=15)
  declaration research/gate-logs-2026-12-10-round30/A298CutFreeMatchCriterion.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    a298_MatchAtUniform(parameterised)
  witnesses   none
  BASIS (EXIT=0(declared), printed=15/15, inhabited_witness=0(axiom_free=0))
  ! DEF_PROP_OBLIGATION parameterised=['a298_MatchAtUniform'] bare=[] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)
  ! WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)
  MODULE_VERDICT A298CutFreeMatchCriterion = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE A299CutFreeThreeQuarterBound
  source      scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean  md5=e091e4fcf22695cf2d094fa4f2e5ac2a  [manifest(scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean)]
  log         research/gate-logs-2026-12-10-round31/A299CutFreeThreeQuarterBound.log  size=1456 md5=441f42fdf3f1133416e7f4f7c4b58c7b
  printed     18  = 17 `depends on axioms` + 1 `does not depend on any axioms`
  zero_axiom  1 of 18 rows (rounded to `[]`)
  naive_count 17  <-- the round-30 defect; it cannot see zero-axiom rows (under by 1)
  sorryAx     0  (log bytes only)
  targets     18  (`^#print axioms` in de-commented source; theorems=18)
  declaration research/gate-logs-2026-12-10-round30/A299CutFreeThreeQuarterBound.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   none
  BASIS (EXIT=0(declared), printed=18/18, inhabited_witness=0(axiom_free=0))
  ! WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)
  MODULE_VERDICT A299CutFreeThreeQuarterBound = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE BP144TurnAnglePopcountIdentity
  source      scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean  md5=8869aef73303c306bbcbf9022b6649ec  [manifest(scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean)]
  log         research/gate-logs-2026-12-10-round31/BP144TurnAnglePopcountIdentity.lean.log  size=1207 md5=f00a041592948552ca554091e0e69fbf
  printed     15  = 12 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 15 rows (rounded to `[]`)
  naive_count 12  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     15  (`^#print axioms` in de-commented source; theorems=15)
  declaration research/gate-logs-2026-12-10-round30/BP144TurnAnglePopcountIdentity.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   bp144_witness_black=[], bp144_witness_mixed=[], bp144_witness_white=[]
  attempts    ATTEMPTS_AGREES rows=15
  BASIS (EXIT=0(declared), printed=15/15, inhabited_witness=3(axiom_free=3))
  MODULE_VERDICT BP144TurnAnglePopcountIdentity = PASS
------------------------------------------------------------------------------
MODULE BP145PortVoltageSlackBound
  source      scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean  md5=11eebb38a0b119d2660ed49c192f2ddc  [manifest(scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean)]
  log         research/gate-logs-2026-12-10-round31/BP145PortVoltageSlackBound.log  size=780 md5=b83291028b72253c620d8c4c73959ce0
  printed     10  = 7 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 10 rows (rounded to `[]`)
  naive_count 7  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     10  (`^#print axioms` in de-commented source; theorems=10)
  declaration research/gate-logs-2026-12-10-round30/BP145PortVoltageSlackBound.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   bp145_witness_black=[], bp145_witness_mixed=[], bp145_witness_white=[]
  BASIS (EXIT=0(declared), printed=10/10, inhabited_witness=3(axiom_free=3))
  MODULE_VERDICT BP145PortVoltageSlackBound = PASS
------------------------------------------------------------------------------
MODULE Round140RankUsedFiniteWindowGate
  source      scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean  md5=746740c5a4a2e546ad26976b15916b83  [manifest(scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean)]
  log         research/gate-logs-2026-12-10-round31/Round140RankUsedFiniteWindowGate.lean.log  size=918 md5=1c3d34f9481d3f13145efeac94485e63
  printed     12  = 5 `depends on axioms` + 7 `does not depend on any axioms`
  zero_axiom  7 of 12 rows (rounded to `[]`)
  naive_count 5  <-- the round-30 defect; it cannot see zero-axiom rows (under by 7)
  sorryAx     0  (log bytes only)
  targets     12  (`^#print axioms` in de-commented source; theorems=12)
  declaration research/gate-logs-2026-12-10-round30/Round140RankUsedFiniteWindowGate.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   r140_window_nonvacuous=[], r140_window_nonvacuous_exists['propext']
  attempts    ATTEMPTS_AGREES rows=12
  BASIS (EXIT=0(declared), printed=12/12, inhabited_witness=2(axiom_free=1))
  MODULE_VERDICT Round140RankUsedFiniteWindowGate = PASS
------------------------------------------------------------------------------
MODULE Round141RankUsedPerWordThreshold
  source      scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean  md5=81d05e32c43b13de78a2e53eb518757b  [manifest(scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean)]
  log         research/gate-logs-2026-12-10-round31/Round141RankUsedPerWordThreshold.log  size=783 md5=3b5e95a27b5229f5cb888dbc6a986777
  printed     10  = 5 `depends on axioms` + 5 `does not depend on any axioms`
  zero_axiom  5 of 10 rows (rounded to `[]`)
  naive_count 5  <-- the round-30 defect; it cannot see zero-axiom rows (under by 5)
  sorryAx     0  (log bytes only)
  targets     10  (`^#print axioms` in de-commented source; theorems=10)
  declaration research/gate-logs-2026-12-10-round30/Round141RankUsedPerWordThreshold.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    r141_all_states_open(bare)
  witnesses   none
  BASIS (EXIT=0(declared), printed=10/10, inhabited_witness=0(axiom_free=0))
  ! DEF_PROP_OBLIGATION parameterised=[] bare=['r141_all_states_open'] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)
  ! WITNESS_ABSENT no inhabited-witness row in the log (non-vacuity not shown by this record)
  MODULE_VERDICT Round141RankUsedPerWordThreshold = PASS_PARTIAL
------------------------------------------------------------------------------
MODULE S103SurvivorPopcountParity
  source      scratch-codex/persist-b/S103SurvivorPopcountParity.lean  md5=a066a87d5887b4ff65a872339f8cfa79  [manifest(scratch-codex/persist-b/S103SurvivorPopcountParity.lean)]
  log         research/gate-logs-2026-12-10-round31/S103SurvivorPopcountParity.lean.log  size=1112 md5=64dc439e595d542d6e2986863ddd51bc
  printed     14  = 8 `depends on axioms` + 6 `does not depend on any axioms`
  zero_axiom  6 of 14 rows (rounded to `[]`)
  naive_count 8  <-- the round-30 defect; it cannot see zero-axiom rows (under by 6)
  sorryAx     0  (log bytes only)
  targets     14  (`^#print axioms` in de-commented source; theorems=14)
  declaration research/gate-logs-2026-12-10-round30/S103SurvivorPopcountParity.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   s103_even_weight_candidateGeom_witness['propext'], s103_even_weight_not_candidateGeom_witness=[]
  attempts    ATTEMPTS_AGREES rows=14
  BASIS (EXIT=0(declared), printed=14/14, inhabited_witness=2(axiom_free=1))
  MODULE_VERDICT S103SurvivorPopcountParity = PASS
------------------------------------------------------------------------------
MODULE S104TraceDriftConcatSplit
  source      scratch-codex/persist-b/S104TraceDriftConcatSplit.lean  md5=2831c47e8aefbb990028f88e9f826a7c  [manifest(scratch-codex/persist-b/S104TraceDriftConcatSplit.lean)]
  log         research/gate-logs-2026-12-10-round31/S104TraceDriftConcatSplit.lean.log  size=2572 md5=3701bfbb602a74e5639fcfcabc117a0a
  printed     39  = 19 `depends on axioms` + 20 `does not depend on any axioms`
  zero_axiom  20 of 39 rows (rounded to `[]`)
  naive_count 19  <-- the round-30 defect; it cannot see zero-axiom rows (under by 20)
  sorryAx     0  (log bytes only)
  targets     39  (`^#print axioms` in de-commented source; theorems=39)
  declaration research/gate-logs-2026-12-10-round30/S104TraceDriftConcatSplit.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    none
  witnesses   s104_witness_mn_13['propext'], s104_witness_mn_22['propext'], s104_witness_nonempty['propext']
  attempts    ATTEMPTS_AGREES rows=39
  BASIS (EXIT=0(declared), printed=39/39, inhabited_witness=3(axiom_free=0))
  MODULE_VERDICT S104TraceDriftConcatSplit = PASS
------------------------------------------------------------------------------
MODULE S106CandidateGeomParityResidueTwo
  source      scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean  md5=47f2709c7e2a452483d779d78d63476c  [manifest(scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean)]
  log         research/gate-logs-2026-12-10-round31/S106CandidateGeomParityResidueTwo.log  size=938 md5=6ca1bbe66493942abd257261ca809e5b
  printed     12  = 9 `depends on axioms` + 3 `does not depend on any axioms`
  zero_axiom  3 of 12 rows (rounded to `[]`)
  naive_count 9  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
  sorryAx     0  (log bytes only)
  targets     12  (`^#print axioms` in de-commented source; theorems=12)
  declaration research/gate-logs-2026-12-10-round30/S106CandidateGeomParityResidueTwo.summary  [decl-dir(research/gate-logs-2026-12-10-round30)]
  def:Prop    s106_open(bare)
  witnesses   s106_residue_two_witness['propext']
  BASIS (EXIT=0(declared), printed=12/12, inhabited_witness=1(axiom_free=0))
  ! DEF_PROP_OBLIGATION parameterised=[] bare=['s106_open'] (a `def ... : Prop` is an OBLIGATION, not a theorem; it owns no `#print axioms` row)
  MODULE_VERDICT S106CandidateGeomParityResidueTwo = PASS_PARTIAL
------------------------------------------------------------------------------
TABLE (round 31)
  A297CutFreeDensityThreePoints          PASS          exit=0        printed=11        targets=11    zero_ax=2   naive=9   defProp=0(param=0) witness=1(afree=0) md5ok=yes
  A298CutFreeMatchCriterion              PASS_PARTIAL  exit=0        printed=15        targets=15    zero_ax=3   naive=12  defProp=1(param=1) witness=0(afree=0) md5ok=yes
  A299CutFreeThreeQuarterBound           PASS_PARTIAL  exit=0        printed=18        targets=18    zero_ax=1   naive=17  defProp=0(param=0) witness=0(afree=0) md5ok=yes
  BP144TurnAnglePopcountIdentity         PASS          exit=0        printed=15        targets=15    zero_ax=3   naive=12  defProp=0(param=0) witness=3(afree=3) md5ok=yes
  BP145PortVoltageSlackBound             PASS          exit=0        printed=10        targets=10    zero_ax=3   naive=7   defProp=0(param=0) witness=3(afree=3) md5ok=yes
  Round140RankUsedFiniteWindowGate       PASS          exit=0        printed=12        targets=12    zero_ax=7   naive=5   defProp=0(param=0) witness=2(afree=1) md5ok=yes
  Round141RankUsedPerWordThreshold       PASS_PARTIAL  exit=0        printed=10        targets=10    zero_ax=5   naive=5   defProp=1(param=0) witness=0(afree=0) md5ok=yes
  S103SurvivorPopcountParity             PASS          exit=0        printed=14        targets=14    zero_ax=6   naive=8   defProp=0(param=0) witness=2(afree=1) md5ok=yes
  S104TraceDriftConcatSplit              PASS          exit=0        printed=39        targets=39    zero_ax=20  naive=19  defProp=0(param=0) witness=3(afree=0) md5ok=yes
  S106CandidateGeomParityResidueTwo      PASS_PARTIAL  exit=0        printed=12        targets=12    zero_ax=3   naive=9   defProp=1(param=0) witness=1(afree=0) md5ok=yes
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG=0
MISSING_LOG_MODULES=[]
RECORD_COMPLETE=yes
AGGREGATE_10: all_pass=6 partial=4 rejected=0 failed=0
GATE_VERDICT=PARTIAL_PRESENT
------------------------------------------------------------------------------
EXTRA_SUBJECTS_PRESENT_NOT_IN_MANIFEST=3 ['CaseI95EighteenthFamilyPrefix', 'Round139RankOneRungNine', 'S107LayerTablePeriodMinimal']
  CaseI95EighteenthFamilyPrefix          PASS_PARTIAL  exit=0        printed=35        targets=35    zero_ax=3   naive=32  defProp=3(param=0) witness=0(afree=0) md5ok=yes
  Round139RankOneRungNine                PASS_PARTIAL  exit=0        printed=63        targets=63    zero_ax=1   naive=62  defProp=1(param=0) witness=1(afree=1) md5ok=yes
  S107LayerTablePeriodMinimal            PASS_PARTIAL  exit=0        printed=8         targets=8     zero_ax=4   naive=4   defProp=0(param=0) witness=0(afree=0) md5ok=yes
------------------------------------------------------------------------------
INPUT_SNAPSHOT (39 files consulted; re-verify with md5sum):
  bbaafbc5bf10a064007aedb7d10ff00c  research/gate-logs-2026-12-10-round30/A297CutFreeDensityThreePoints.summary
  e27e1eac998593e8eb2add2f5387ee35  research/gate-logs-2026-12-10-round30/A298CutFreeMatchCriterion.summary
  5834c2e0f3e4f669e020d41cbe445984  research/gate-logs-2026-12-10-round30/A299CutFreeThreeQuarterBound.summary
  275a5715eaec16dbdb2bf4acf2bcdab3  research/gate-logs-2026-12-10-round30/BP144TurnAnglePopcountIdentity.summary
  e46cf17b33a8081aef6c51b7d1ab3298  research/gate-logs-2026-12-10-round30/BP145PortVoltageSlackBound.summary
  ef3cfbdfce6682091d1111592fae7c41  research/gate-logs-2026-12-10-round30/CaseI95EighteenthFamilyPrefix.summary
  4b9733aebfa3942a28ce4f149e51d26a  research/gate-logs-2026-12-10-round30/Round139RankOneRungNine.summary
  fe83fd9a3fff26a6bd1ca39b150f0df0  research/gate-logs-2026-12-10-round30/Round140RankUsedFiniteWindowGate.summary
  76c752a8db40b4e479a6091a5016112c  research/gate-logs-2026-12-10-round30/Round141RankUsedPerWordThreshold.summary
  ef14184e51730003fb73a4a75fb2cfdc  research/gate-logs-2026-12-10-round30/S103SurvivorPopcountParity.summary
  e181d6a93e59aa5f3fd718e1faa5d5d9  research/gate-logs-2026-12-10-round30/S104TraceDriftConcatSplit.summary
  ef66ad4b894008f13be80ce52a28e582  research/gate-logs-2026-12-10-round30/S106CandidateGeomParityResidueTwo.summary
  cbc688d0cd280c1ad4f2e0639c921832  research/gate-logs-2026-12-10-round30/S107LayerTablePeriodMinimal.summary
  1cee0e8346db8bc75e49c592b2836a24  research/gate-logs-2026-12-10-round31/A297CutFreeDensityThreePoints.lean.log
  d28b2b1636faa9005d488dc09787c248  research/gate-logs-2026-12-10-round31/A298CutFreeMatchCriterion.log
  441f42fdf3f1133416e7f4f7c4b58c7b  research/gate-logs-2026-12-10-round31/A299CutFreeThreeQuarterBound.log
  f00a041592948552ca554091e0e69fbf  research/gate-logs-2026-12-10-round31/BP144TurnAnglePopcountIdentity.lean.log
  b83291028b72253c620d8c4c73959ce0  research/gate-logs-2026-12-10-round31/BP145PortVoltageSlackBound.log
  0c3f042bf8bc2c32bf2382f93fb762dc  research/gate-logs-2026-12-10-round31/CaseI95EighteenthFamilyPrefix.lean.log
  61262ee8b85aabd3b4a2900667ab1ae5  research/gate-logs-2026-12-10-round31/Round139RankOneRungNine.lean.log
  1c3d34f9481d3f13145efeac94485e63  research/gate-logs-2026-12-10-round31/Round140RankUsedFiniteWindowGate.lean.log
  3b5e95a27b5229f5cb888dbc6a986777  research/gate-logs-2026-12-10-round31/Round141RankUsedPerWordThreshold.log
  64dc439e595d542d6e2986863ddd51bc  research/gate-logs-2026-12-10-round31/S103SurvivorPopcountParity.lean.log
  3701bfbb602a74e5639fcfcabc117a0a  research/gate-logs-2026-12-10-round31/S104TraceDriftConcatSplit.lean.log
  6ca1bbe66493942abd257261ca809e5b  research/gate-logs-2026-12-10-round31/S106CandidateGeomParityResidueTwo.log
  b1f317db0eb9f55bda1967a06675fa78  research/gate-logs-2026-12-10-round31/S107LayerTablePeriodMinimal.lean.log
  36008f94bb33fa2f463b72dd4c586057  scratch-codex/persist-a-width/A297CutFreeDensityThreePoints.lean
  eb7b078561080372fae8ae7b02aa8613  scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean
  e091e4fcf22695cf2d094fa4f2e5ac2a  scratch-codex/persist-a-width/A299CutFreeThreeQuarterBound.lean
  a066a87d5887b4ff65a872339f8cfa79  scratch-codex/persist-b/S103SurvivorPopcountParity.lean
  2831c47e8aefbb990028f88e9f826a7c  scratch-codex/persist-b/S104TraceDriftConcatSplit.lean
  47f2709c7e2a452483d779d78d63476c  scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean
  75d2afc34b548d3e71e954bf481fe9eb  scratch-codex/persist-b/S107LayerTablePeriodMinimal.lean
  8869aef73303c306bbcbf9022b6649ec  scratch-codex/persist-bprime/BP144TurnAnglePopcountIdentity.lean
  11eebb38a0b119d2660ed49c192f2ddc  scratch-codex/persist-bprime/BP145PortVoltageSlackBound.lean
  dee5191586e754c99291ec61ca2ba5de  scratch-codex/persist-c/Round139RankOneRungNine.lean
  746740c5a4a2e546ad26976b15916b83  scratch-codex/persist-c/Round140RankUsedFiniteWindowGate.lean
  81d05e32c43b13de78a2e53eb518757b  scratch-codex/persist-c/Round141RankUsedPerWordThreshold.lean
  9534d5dbcbf5d8a26d687ef4660c702b  scratch-codex/persist-d/CaseI95EighteenthFamilyPrefix.lean
INPUT_SNAPSHOT_MD5=781dd549c66701a861a803ab31e85bde
------------------------------------------------------------------------------
TOOL_AST_AUDIT  md5=eb3e03aaae427054b0fe48c54346462e lines=2166
  AST_PARSED=True SUBPROCESS_IMPORTED=False
  AST_SUBPROCESS_CALLS=0 AST_OUTSIDE_COMPILE_HELPER=0 (this tool must not compile: 0/0 is the only acceptable answer)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted.
```

### 4.3 `--archive-check --archive research/gate-logs-2026-12-10-round32`

```
$ python3 scripts/gate_round33.py --archive-check --archive research/gate-logs-2026-12-10-round32   # exit 1
```

```
ROUND_RESOLVED=32 (source=archive-name)
ARCHIVE_CHECK archive=research/gate-logs-2026-12-10-round32 modules=7
ARCHIVE_EXISTS=NO
ARCHIVE_CHECK_RULE: a module's log is `<M>.log` or `<M>.lean.log` in the archive; bytes are never borrowed from another round
MISSING_LOG_ITEM module=S108CandidateGeomAllResidues expected=research/gate-logs-2026-12-10-round32/S108CandidateGeomAllResidues.log alt=research/gate-logs-2026-12-10-round32/S108CandidateGeomAllResidues.lean.log
MISSING_LOG_ITEM module=S109LayerTablePeriodicityUnderShift expected=research/gate-logs-2026-12-10-round32/S109LayerTablePeriodicityUnderShift.log alt=research/gate-logs-2026-12-10-round32/S109LayerTablePeriodicityUnderShift.lean.log
MISSING_LOG_ITEM module=A300CutFreeEightTenCriterion expected=research/gate-logs-2026-12-10-round32/A300CutFreeEightTenCriterion.log alt=research/gate-logs-2026-12-10-round32/A300CutFreeEightTenCriterion.lean.log
MISSING_LOG_ITEM module=A301CutFreeLowerBoundSharp expected=research/gate-logs-2026-12-10-round32/A301CutFreeLowerBoundSharp.log alt=research/gate-logs-2026-12-10-round32/A301CutFreeLowerBoundSharp.lean.log
MISSING_LOG_ITEM module=BP146PortVoltageExtremalStructure expected=research/gate-logs-2026-12-10-round32/BP146PortVoltageExtremalStructure.log alt=research/gate-logs-2026-12-10-round32/BP146PortVoltageExtremalStructure.lean.log
MISSING_LOG_ITEM module=Round142RankUsedUnboundedProof expected=research/gate-logs-2026-12-10-round32/Round142RankUsedUnboundedProof.log alt=research/gate-logs-2026-12-10-round32/Round142RankUsedUnboundedProof.lean.log
MISSING_LOG_ITEM module=CaseI96Family18Assembly expected=research/gate-logs-2026-12-10-round32/CaseI96Family18Assembly.log alt=research/gate-logs-2026-12-10-round32/CaseI96Family18Assembly.lean.log
LOG_PRESENT=0
LOG_EMPTY=0
MISSING_LOG=7
MISSING_DECL=0 (informational; a missing `.summary` is NOT a missing log)
ARCHIVE_CHECK_VERDICT=INCOMPLETE
```

### 4.4 `--all --round 32` (the audited table, for §6)

```
$ python3 scripts/gate_round33.py --all --round 32    # exit 1
```

```
TABLE (round 32)
  S108CandidateGeomAllResidues           REJECTED      exit=0        printed=MISSING   targets=14    zero_ax=0   naive=0   defProp=0(param=0) witness=0(afree=0) md5ok=yes
  S109LayerTablePeriodicityUnderShift    REJECTED      exit=0        printed=MISSING   targets=15    zero_ax=0   naive=0   defProp=0(param=0) witness=0(afree=0) md5ok=yes
  A300CutFreeEightTenCriterion           REJECTED      exit=0        printed=MISSING   targets=25    zero_ax=0   naive=0   defProp=2(param=1) witness=0(afree=0) md5ok=yes
  A301CutFreeLowerBoundSharp             REJECTED      exit=0        printed=MISSING   targets=27    zero_ax=0   naive=0   defProp=0(param=0) witness=0(afree=0) md5ok=yes
  BP146PortVoltageExtremalStructure      REJECTED      exit=0        printed=MISSING   targets=11    zero_ax=0   naive=0   defProp=0(param=0) witness=0(afree=0) md5ok=n/a
  Round142RankUsedUnboundedProof         REJECTED      exit=0        printed=MISSING   targets=17    zero_ax=0   naive=0   defProp=1(param=0) witness=0(afree=0) md5ok=yes
  CaseI96Family18Assembly                REJECTED      exit=0        printed=MISSING   targets=41    zero_ax=0   naive=0   defProp=3(param=0) witness=0(afree=0) md5ok=yes
------------------------------------------------------------------------------
ARCHIVE_COMPLETENESS
MISSING_LOG_ITEM module=S108CandidateGeomAllResidues expected=research/gate-logs-2026-12-10-round32/S108CandidateGeomAllResidues.log alt=research/gate-logs-2026-12-10-round32/S108CandidateGeomAllResidues.lean.log
MISSING_LOG_ITEM module=S109LayerTablePeriodicityUnderShift expected=research/gate-logs-2026-12-10-round32/S109LayerTablePeriodicityUnderShift.log alt=research/gate-logs-2026-12-10-round32/S109LayerTablePeriodicityUnderShift.lean.log
MISSING_LOG_ITEM module=A300CutFreeEightTenCriterion expected=research/gate-logs-2026-12-10-round32/A300CutFreeEightTenCriterion.log alt=research/gate-logs-2026-12-10-round32/A300CutFreeEightTenCriterion.lean.log
MISSING_LOG_ITEM module=A301CutFreeLowerBoundSharp expected=research/gate-logs-2026-12-10-round32/A301CutFreeLowerBoundSharp.log alt=research/gate-logs-2026-12-10-round32/A301CutFreeLowerBoundSharp.lean.log
MISSING_LOG_ITEM module=BP146PortVoltageExtremalStructure expected=research/gate-logs-2026-12-10-round32/BP146PortVoltageExtremalStructure.log alt=research/gate-logs-2026-12-10-round32/BP146PortVoltageExtremalStructure.lean.log
MISSING_LOG_ITEM module=Round142RankUsedUnboundedProof expected=research/gate-logs-2026-12-10-round32/Round142RankUsedUnboundedProof.log alt=research/gate-logs-2026-12-10-round32/Round142RankUsedUnboundedProof.lean.log
MISSING_LOG_ITEM module=CaseI96Family18Assembly expected=research/gate-logs-2026-12-10-round32/CaseI96Family18Assembly.log alt=research/gate-logs-2026-12-10-round32/CaseI96Family18Assembly.lean.log
MISSING_LOG=7
MISSING_LOG_MODULES=['S108CandidateGeomAllResidues', 'S109LayerTablePeriodicityUnderShift', 'A300CutFreeEightTenCriterion', 'A301CutFreeLowerBoundSharp', 'BP146PortVoltageExtremalStructure', 'Round142RankUsedUnboundedProof', 'CaseI96Family18Assembly']
NOTE: the archive directory itself does not exist: research/gate-logs-2026-12-10-round32
RECORD_COMPLETE=no
AGGREGATE_7: all_pass=0 partial=0 rejected=7 failed=0
GATE_VERDICT=REJECTED_PRESENT
------------------------------------------------------------------------------
INPUT_SNAPSHOT (14 files consulted; re-verify with md5sum):
  5493dad4d44a1badbe09c5ef42d38750  scratch-codex/persist-a-width/A300CutFreeEightTenCriterion.lean
  3c878f8d0409cb97d9ca50c3a32c238a  scratch-codex/persist-a-width/A300CutFreeEightTenCriterion.summary
  72c081e6e42d5767e533a0b7fa56ab61  scratch-codex/persist-a-width/A301CutFreeLowerBoundSharp.lean
  1a0de41a2eadee7b8ca2316525530b6e  scratch-codex/persist-a-width/A301CutFreeLowerBoundSharp.summary
  4e63de694f1364b474471f2075a086de  scratch-codex/persist-b/S108CandidateGeomAllResidues.lean
  bd9dff0f9e0a6c14c1d716563fb85382  scratch-codex/persist-b/S108CandidateGeomAllResidues.summary
  44045a155677b8d8452ec7bde82c9687  scratch-codex/persist-b/S109LayerTablePeriodicityUnderShift.lean
  b327e2dbabe20cf69543557bfc375f37  scratch-codex/persist-b/S109LayerTablePeriodicityUnderShift.summary
  486837fd396e47dea5336e3a47171869  scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.lean
  c2e9200cf55b8296a5e92eeba3e9b7af  scratch-codex/persist-bprime/BP146PortVoltageExtremalStructure.summary
  9412f70ba7127abaaec6864bf269d8ce  scratch-codex/persist-c/Round142RankUsedUnboundedProof.lean
  de9c11cb2cdae8fe153274b2e049063b  scratch-codex/persist-c/Round142RankUsedUnboundedProof.summary
  700d4c0b5d7fc6f17b5e2d32fe854e15  scratch-codex/persist-d/CaseI96Family18Assembly.lean
  1938eef085fd42cd5f828c1b2cdf321d  scratch-codex/persist-d/CaseI96Family18Assembly.summary
INPUT_SNAPSHOT_MD5=83b860b5a453c1af1027d6afb689b3e0
------------------------------------------------------------------------------
TOOL_AST_AUDIT  md5=eb3e03aaae427054b0fe48c54346462e lines=2166
  AST_PARSED=True SUBPROCESS_IMPORTED=False
  AST_SUBPROCESS_CALLS=0 AST_OUTSIDE_COMPILE_HELPER=0 (this tool must not compile: 0/0 is the only acceptable answer)
SCOPE: byte-level audit of a gate RECORD. Nothing was compiled; no theorem is claimed true; no `.olean` was consulted.
```

---

## 5. Self-test inventory — all 67 assertions

37 positive, 30 negative. Every expectation is a literal constant written in
the self-test body except `pos_artifact_mutation_detected`, whose expected
outcome is *derived from the unmutated audit of the same record* (that is the
whole point of it) and which is therefore exempt from the literal rule but
still required to pass.

### 5.1 Positive controls (37)

| # | case | what it tests |
| -: | :--- | :--- |
| 1 | `pos_b_zero_axiom_rows_are_counted` | union rule: 2 + 3 rows ⇒ `printed=5` |
| 2 | `pos_b_naive_counter_would_undercount` | the defect: `naive=2`, shortfall `=3` |
| 3 | `pos_b_second_counter_agrees_with_first` | independent char scan also gives 5 |
| 4 | `pos_b_zero_axiom_only_log_counts_three` | a log of **only** zero-axiom rows counts 3 |
| 5 | `pos_b_zero_axiom_only_log_defeats_naive_zero` | same log: `naive=0` but `printed=3` |
| 6 | `pos_sorry_plain` | `sorry` in code is a hit |
| 7 | `pos_sorry_after_line_comment` | a hit after a `--` comment is still a hit |
| 8 | `pos_admit` | `admit` |
| 9 | `pos_custom_axiom_decl` | `axiom bad : False` |
| 10 | `pos_native_decide` | `native_decide` |
| 11 | `pos_ofReduceBool` | `Lean.ofReduceBool` |
| 12 | `pos_implemented_by` | `@[implemented_by …]` |
| 13 | `pos_private_theorem` | `private theorem` |
| 14 | `pos_private_lemma` | `private lemma` (also matched as `private theorem`) |
| 15 | `pos_string_literal_does_not_shield_real_sorry` | a string containing `/-` does not swallow the next line |
| 16 | `pos_char_literal_does_not_eat_line` | `'-'` / `'/'` do not eat the rest of the line |
| 17 | `pos_defprop_parameterised` | `def f (k : Nat) : Prop` is found |
| 18 | `pos_defprop_bare` | `def s106_open : Prop` is found |
| 19 | `pos_defprop_multiline_params` | head split across lines, `noncomputable` prefix |
| 20 | `pos_sorryAx_from_log_only` | `sorryAx` counted from log bytes, source clean |
| 21 | `pos_log_error_line_detected` | `error:` line in a log |
| 22 | `pos_clean_record_passes_with_witness` | a fully consistent synthetic record is `PASS` |
| 23 | `pos_a_missing_log_is_named_with_path` | `MISSING_LOG` names the module **and both** expected paths |
| 24 | `pos_a_missing_log_is_not_reported_as_a_failure` | a missing record is `REJECTED`, never `FAIL`, never `SORRYAX` |
| 25 | `pos_a_archive_check_counts_missing_and_empty` | one missing + one empty log, states reported separately |
| 26 | `pos_md5_drift_is_FAIL` | declared md5 ≠ source bytes |
| 27 | `pos_no_declaration_is_REJECTED` | no `.summary` anywhere |
| 28 | `pos_summary_without_EXIT_line_is_REJECTED` | summary exists, carries no `EXIT=` |
| 29 | `pos_EXIT_nonzero_is_FAIL` | `EXIT=1` declared |
| 30 | `pos_printed_below_targets_is_FAIL` | 3 targets, 2 rows ⇒ `UNPRINTED_TARGETS` |
| 31 | `pos_zero_axiom_drift_is_REJECTED` | declared `zero_axiom=0`, recounted 1 |
| 32 | `pos_parameterised_obligation_is_PARTIAL` | a parameterised `def : Prop` ⇒ `PASS_PARTIAL` |
| 33 | `pos_no_witness_row_is_PARTIAL` | no witness-named row ⇒ `PASS_PARTIAL` |
| 34 | `pos_d_fixmove_moves_once_then_zero` | run 1 moves 2 with bytes preserved, run 2 moves 0 |
| 35 | `pos_ast_finds_subprocess_in_compile_helper` | the AST audit sees `subprocess.run` in `compile_module` |
| 36 | `pos_ast_flags_subprocess_outside_helper` | and flags one outside a compile helper |
| 37 | `pos_artifact_mutation_detected` | four mutants are all rejected (§5.3) |

### 5.2 Negative controls (30)

| # | case | what it tests |
| -: | :--- | :--- |
| 1 | `neg_b_union_is_not_the_naive_counter` | `naive=0` while union `=3` on the zero-axiom-only log |
| 2 | `neg_a_archive_check_complete_is_zero` | complete synthetic archive ⇒ `missing=0 empty=0` |
| 3 | `neg_d_fixmove_second_run_leaves_digest_identical` | run 2 moves 0 **and** digests equal **and** nothing remaining |
| 4 | `neg_block_comment_sorry` | `/- … sorry … -/` is not a hit |
| 5 | `neg_nested_block_comment` | nested `/- /- -/ -/` is not a hit |
| 6 | `neg_line_comment` | `--` line of forbidden tokens is not a hit |
| 7 | `neg_docstring_header_like_the_real_modules` | the modules' prose header listing every forbidden token is clean |
| 8 | `neg_string_literal_sorry` | `"sorry axiom …"` in a string is clean |
| 9 | `neg_identifier_containing_sorry` | `not_sorry_free_helper`, `sadly` are clean |
| 10 | `neg_def_nat_and_arrow_not_prop` | `def n : Nat`, `Nat → Prop`, `def g (x:Nat) : Nat` are not `def:Prop` |
| 11 | `neg_defprop_inside_comment` | commented-out `def … : Prop` is not found |
| 12 | `neg_theorem_with_prop_typed_binder` | `theorem t (h : Prop) : True` is not a `def:Prop` |
| 13 | `neg_custom_axiom_as_argument_name` | a binder named `axiom_free` is not a custom axiom |
| 14 | `neg_clean_log_no_sorryAx_no_error` | a clean log has 0 `sorryAx`, 0 errors, 2 rows |
| 15 | `neg_stripper_exact` | exact stripped text, and stats `block=1 line=2 string=1 char=1` |
| 16 | `neg_stripper_preserves_offsets` | length and every newline offset preserved |
| 17 | `neg_ast_no_subprocess_in_this_tool` | this tool's own AST has 0 findings, no `subprocess` import |
| 18 | `neg_md5_of_this_tool_stable_across_two_reads` | the md5 the tool reports for itself is the file's md5 |
| 19 | `neg_reg_parameterised_a298_MatchAtUniform` | fixed regression: `a298_MatchAtUniform` at line 66, `Prop`, parameterised |
| 20 | `neg_reg_bare_s106_open` | fixed regression: `s106_open` at line 199, `Prop`, bare |
| 21–30 | `neg_real_targets_match_declaration_<module>` | recounted `targets` equals the **declaration's** `targets` and the source has zero forbidden hits, for all ten round-31 modules: A297 11, A298 15, A299 18, BP144 15, BP145 10, Round140 12, Round141 10, S103 14, S104 39, S106 12 |

### 5.3 `SELFTEST_ENCODES_ARTIFACT=0` — proven by mutation, not by consent

The tool builds one clean synthetic record that audits `PASS`, then feeds it
four **deliberately broken** variants and requires each to be rejected:

```
ARTIFACT_PROBE clean_record=PASS{}
ARTIFACT_PROBE mutant_dropped_zero_axiom_row=FAIL{UNPRINTED_TARGETS printed=1 targets=2;…}
ARTIFACT_PROBE mutant_planted_sorry_in_code=FAIL{SOURCE_FORBIDDEN sorry at line 1}
ARTIFACT_PROBE mutant_declared_EXIT_1=FAIL{EXIT_DECLARED_NONZERO 1}
ARTIFACT_PROBE mutant_unshaped_row=FAIL{UNSHAPED_LOG_ROWS=1 …}
```

Each mutant is compared against the **unmutated** audit of the same record, not
against a written-down expected verdict. A checker fitted to its own answers
would return `PASS` for all four; this one does not. The artifact flag is 0 only
when all four mutants are rejected **and** all literal expectations hold **and**
the two independent row counters agree on all 18 real archive logs.

---

## 6. Conclusion table — tool 口径 vs the Lead's hand gate

The Lead's hand verdicts are quoted from `research/CAMPAIGN_STATE.md`:
round 31's closeout table + round-30's closeout table (for the five carry-over
modules), and round 32's "Round-32 close — 10/10 gated PASS" table.

### 6.1 Round 31 — the ten modules whose records the archive holds

Tool run: §4.2. Hand verdict for all ten: `PASS`.

| # | module | tool 口径 | Lead hand | status |
| -: | :--- | :--- | :--- | :--- |
| 1 | `A297CutFreeDensityThreePoints` | `PASS` | `PASS` | **AGREE** |
| 2 | `A298CutFreeMatchCriterion` | `PASS_PARTIAL` | `PASS` | **DIFFER** — `WITNESS_ABSENT` + parameterised `def:Prop` `a298_MatchAtUniform` (a predicate definition, not an obligation — §7.3) |
| 3 | `A299CutFreeThreeQuarterBound` | `PASS_PARTIAL` | `PASS` | **DIFFER** — `WITNESS_ABSENT` only; no other axis differs |
| 4 | `BP144TurnAnglePopcountIdentity` | `PASS` | `PASS` | **AGREE** |
| 5 | `BP145PortVoltageSlackBound` | `PASS` | `PASS` | **AGREE** |
| 6 | `Round140RankUsedFiniteWindowGate` | `PASS` | `PASS` | **AGREE** |
| 7 | `Round141RankUsedPerWordThreshold` | `PASS_PARTIAL` | `PASS` | **DIFFER** — bare `def:Prop` `r141_all_states_open` (the known-false one) + `WITNESS_ABSENT` |
| 8 | `S103SurvivorPopcountParity` | `PASS` | `PASS` | **AGREE** |
| 9 | `S104TraceDriftConcatSplit` | `PASS` | `PASS` | **AGREE** |
| 10 | `S106CandidateGeomParityResidueTwo` | `PASS_PARTIAL` | `PASS` | **DIFFER** — bare `def:Prop` `s106_open` (witness row is present) |

**Round 31: 6 AGREE, 4 DIFFER.** Aggregate: tool `PARTIAL_PRESENT`
(6 PASS + 4 PASS_PARTIAL, 0 REJECTED, 0 FAIL) vs hand `10/10 PASS`.

Every difference is a *conservative* one and every one is an axis the hand gate
deliberately excludes: the Lead counts a bare `def : Prop` as "correctly
excluded from the theorem count" and counts non-vacuity from structural lemmas
rather than from a name; the tool cannot see intent, so it drops to
`PASS_PARTIAL`. **No difference is in the optimistic direction.**

Two records the Lead appended to the same directory *after* the closeout are
audited as EXTRA subjects and also come out `PASS_PARTIAL`:
`CaseI95EighteenthFamilyPrefix` (35/35, 3 bare `def:Prop`, no witness row),
`Round139RankOneRungNine` (63/63, 1 bare `def:Prop`, witness axiom-free),
`S107LayerTablePeriodMinimal` (8/8, no witness row).

### 6.2 Round 32 — the seven Lean modules

Tool run: §4.4. Hand verdict for all seven: `PASS`.

| # | module | tool 口径 | Lead hand | status |
| -: | :--- | :--- | :--- | :--- |
| 11 | `S108CandidateGeomAllResidues` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — log never archived; source side agrees (targets 14 = 14, md5 ok, `def:Prop` 0) |
| 12 | `S109LayerTablePeriodicityUnderShift` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — same; targets 15 = 15, md5 ok, `def:Prop` 0 |
| 13 | `A300CutFreeEightTenCriterion` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — same; targets 25 = 25, md5 ok. **Plus a substantive difference:** its summary declares `def:Prop=1`, the source has **2** (`a300_MatchAtUniform` parameterised + `a300_three_points_scope` bare) ⇒ `DEF_PROP_DRIFT declared=1 recounted=2` |
| 14 | `A301CutFreeLowerBoundSharp` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — same; targets 27 = 27, md5 ok, `def:Prop` 0 |
| 15 | `BP146PortVoltageExtremalStructure` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — same; targets 11 = 11, `def:Prop` 0. Its summary carries **no md5** at all, so md5 agreement is `n/a` (not `yes`) |
| 16 | `Round142RankUsedUnboundedProof` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — same; targets 17 = 17, md5 ok, `def:Prop` 1 (`r142_asymptotic_open`, bare, never asserted) |
| 17 | `CaseI96Family18Assembly` | `REJECTED` (`MISSING_LOG`) | `PASS` | **DIFFER** — same; targets 41 = 41, md5 ok, `def:Prop` 3 (the three bare assembly obligations) |

**Round 32: 0 AGREE, 7 DIFFER.** Aggregate: tool `REJECTED_PRESENT`
(7 REJECTED, `MISSING_LOG=7`) vs hand `10/10 PASS` (of which these are the 7
Lean lanes).

The reason is single and structural: **`research/gate-logs-2026-12-10-round32/`
does not exist.** Round 32's seven compile logs were never archived, so the
`printed/targets` axis cannot be audited for any of them — the same class of gap
as round 31's S107/CaseI95/Round139, which the Lead closed by hand-copying bytes
and recompiling. This is precisely what defect (a) was about: round 32's tool
would have printed `REJECTED_PRESENT` and said nothing about *why*, and a reader
could have mistaken it for "the logs exist and were rejected".

**What still agrees on the round-32 rows:** the source side is fully
recomputable and agrees with the Lead on every module — `targets` equals the
declared `printed` (14/15/25/27/11/17/41), every source md5 that a summary
records equals the file's md5, and `SOURCE_FORBIDDEN` never fires. So the
`DIFFER` rows are a statement about **record completeness**, not about the
mathematics.

### 6.3 Totals

| round | modules | AGREE | DIFFER | tool aggregate | hand aggregate |
| :--- | -: | -: | -: | :--- | :--- |
| 31 | 10 | 6 | 4 | `PARTIAL_PRESENT` | `10/10 PASS` |
| 32 | 7 | 0 | 7 | `REJECTED_PRESENT` (`MISSING_LOG=7`) | `7/7 PASS` |
| **both** | **17** | **6** | **11** | — | — |

Of the 11 differences: 8 are conservative `PASS → PASS_PARTIAL`/`REJECTED`
moves caused by record axes the hand gate does not score (witness naming,
bare-`def:Prop` presence, a never-archived log directory), and **1 is a
correction of the hand record in the pessimistic direction**
(`A300` `def:Prop` 1 → 2). The remaining 2 are the parameterised-`def:Prop` /
no-md5 informational flags on A298 and BP146 that travel with their rows.

---

## 7. KNOWN LIMITS

**This tool audits the RECORD, not the mathematics.** That sentence is the
whole section; the rest is what it implies.

### 7.1 What is actually being audited

The objects this tool reads are: a `.log` file of `#print axioms` rows, a
`.summary` file of transcribed counts, a `.lean` file's bytes, and an md5 of
both. It recomputes `printed`, `targets`, `zero_axiom`, `def:Prop` counts,
`sorryAx` occurrences and md5 agreement. It **does not** and **cannot** check:

* that any `#print axioms` row was produced by the compiler on *these* bytes
  (`EXIT` and the rows are transcribed; provenance is asserted by whoever wrote
  the `.summary`);
* that a theorem's statement is the intended one, or that a proof is
  non-circular, or that a hypothesis is not vacuous;
* that the mathematics is true. `[propext, Quot.sound]` on a row means the
  kernel used those axioms, not that the statement is what the paper claims.

A `PASS` here means exactly: *a log of this name exists at these bytes, carries
one row per `#print axioms` target in the source at this md5, contains no
`sorryAx` and no `error:`, the source carries no forbidden construct once
comments are stripped, at least one row is witness-named, and the `.summary`
declares `EXIT=0` with counts that recompute.* Nothing more. It cannot see a
false theorem, a theorem that was never written, a stale imported `.olean`, or a
definitional restatement dressed as a result. That gap is why a Lead gate sits
on top of any tool in this lane.

### 7.2 `WITNESS_ABSENT` means what it says and nothing else

`WITNESS_ABSENT` means **exactly** one thing: *the log contains no axiom row
whose declaration basename matches `witness|inhabited|nonvacuous`*. It does
**not** mean the module is vacuous, and it does **not** mean non-vacuity was
not proved. A module can prove inhabitedness through a lemma named
`…_nonempty`, `…_exists`, `…_realizable`, or by exhibiting a term inside a
theorem whose name says nothing about witnesses — and this tool will still
print `WITNESS_ABSENT`. Of the five round-31/round-32 modules carrying the flag
in §6, all five prove their inhabited content under other names; the hand gate
verified each one by reading the source. **The flag is a prompt to look, not a
finding.**

### 7.3 A parameterised `def : Prop` may be reported, and that is a false positive

`def <name> <params> : Prop` is a **predicate definition**. It can be a genuine
open obligation (`def caseI95_step_open : Prop` — bare), but it can equally be a
*usable predicate* that never needs a proof of its own.

Live example, and the reason this limit is written down: A298's
`a298_MatchAtUniform (k : Nat) (p : Row) : Prop` is a **predicate definition**
carrying a `Decidable` instance, consumed as a *hypothesis* by
`a298_prefBlock_matchAt_iff`. It is not a bare obligation waiting to be
discharged. The same shape appears in A300 as `a300_MatchAtUniform`. A
syntactic scanner cannot tell these apart, so it reports both, marks the module
`PASS_PARTIAL`, and prints `parameterised=[…] bare=[…]` so a human can decide.

**Rule a reader should apply:** the *bare* list is the obligation list; the
*parameterised* list is a "look here" list. `s106_open`,
`r141_all_states_open`, `r139_unicyclic_revisit_le_one_open`,
`caseI95_*_open`, `caseI96_*_open`, `r142_asymptotic_open`,
`a300_three_points_scope` are bare. `a298_MatchAtUniform`,
`a300_MatchAtUniform`, `s102_decides`, `BotFluxOccupied` are (or were)
parameterised predicates.

### 7.4 Other honest limits

* **`EXIT` is never observed.** Always `(declared)`, always attributed to a file.
* **`.olean` is never evidence.** `.olean` files are not opened, hashed or
  timed: their existence proves *some* run happened on *some* bytes.
* **md5 is integrity, not authorship.** It shows two files agree at this
  moment; it says nothing about who wrote them or when.
* **`--archive-check` is about record presence only.** `MISSING_LOG=7` is a
  statement about a missing directory and a missing deliverable; it is not a
  claim that round 32's mathematics is wrong, and it is not a licence to copy
  round-31 bytes into a round-32 directory.
* **`--fix-move` mutates the archive** (bytes preserved, md5 verified before and
  after). On a real archive it is a no-op only because the default manifest is
  "every subject present". A narrower `--manifest` moves files; run it twice and
  read `DIR_DIGEST`.
* **The self-test is not a proof of the tool.** 67 assertions is a lot of
  regression cover, not a guarantee. What they buy is that the four known
  defect classes fail loudly if reintroduced.
* **`def:Prop` detection is syntactic.** It cannot see a `Prop`-valued
  `abbrev` behind a type synonym, or an obligation written as
  `theorem … : Prop`.
* **Integer `--round` inference** keys off the `--archive` basename; an archive
  copied to an unrelated path needs an explicit `--round` or `--modules`.

---

## 8. Commands run (and exit codes)

```
python3 scripts/gate_round33.py --selftest                                              # 0, SELFTEST=OK, 67/67
python3 scripts/gate_round33.py --all --archive research/gate-logs-2026-12-10-round31    # 1, PARTIAL_PRESENT, MISSING_LOG=0
python3 scripts/gate_round33.py --archive-check --archive research/gate-logs-2026-12-10-round32  # 1, MISSING_LOG=7
python3 scripts/gate_round33.py --all --round 32                                        # 1, REJECTED_PRESENT, MISSING_LOG=7
python3 scripts/gate_round33.py --all --round 32 --json                                 # 1, JSON on stdout
python3 scripts/gate_round33.py --fix-move --archive research/gate-logs-2026-12-10-round31   # 0, MOVE_ELIGIBLE=0, DIR_UNCHANGED=yes
python3 scripts/gate_round33.py --fix-move --archive research/gate-logs-2026-12-10-round31   # 0, same digest
python3 scripts/gate_round33.py --fix-move --archive /tmp/r33_fixarch --manifest A297…,A298… --min-age 0  # 0, MOVE_ELIGIBLE=18
python3 scripts/gate_round33.py --fix-move --archive /tmp/r33_fixarch --manifest A297…,A298… --min-age 0  # 0, MOVE_ELIGIBLE=0, same digest
python3 scripts/gate_round33.py --modules A299…,S103… --table --archive research/gate-logs-2026-12-10-round31
python3 scripts/gate_round33.py --module A299CutFreeThreeQuarterBound --decl-dir research/gate-logs-2026-12-10-round30 --archive research/gate-logs-2026-12-10-round31
python3 scripts/gate_round33.py --scan  scratch-codex/persist-a-width/A300CutFreeEightTenCriterion.lean
python3 scripts/gate_round33.py --strip scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean
```

`--all` exits 1 by design unless the aggregate is `ALL_PASS`; `--archive-check`
exits 1 exactly when a log is missing or empty. Both non-zero exits here are
**results**, not tool errors.

---

## 9. Files owned by this lane, and integrity

Only two files were created or modified:

| path | md5 | lines |
| :--- | :--- | -: |
| `scripts/gate_round33.py` | `358a335f98ff7d444a2e5c376d72537b` | 2188 |
| `research/GATE_TOOL_ROUND33.md` | see `md5sum` at delivery | — |

`scripts/gate_round32.py` and `research/GATE_TOOL_ROUND32.md` were **not**
touched; `research/gate-logs-2026-12-10-round32/` was **not** created; no log
was copied, fabricated or relabelled; no `.lean` file anywhere was created,
edited or compiled; `lake` was never run. Probe archives and mutation records
live only under `/tmp`.

**SCOPE:** byte-level audit of gate *records*. Nothing was compiled; no theorem
is claimed true; no `.olean` was consulted; a `DIFFER` row in §6 is a statement
about the *record*, not about the mathematics.

---

## Lead post-gate note (round-33, `2026-12-10 12:0x +08:00`)

**Verified by running, not by reading.** `--selftest` → `SELFTEST_PASS=67/67`,
`SELFTEST_FORMAT=PASS=67/DENOM=67`, `SELFTEST_ENCODES_ARTIFACT=0`, `SELFTEST=OK`,
exit 0, with four live mutant probes actually firing (`dropped_zero_axiom_row`,
`planted_sorry_in_code`, `declared_EXIT_1`, `unshaped_row` all `FAIL{…}`).
`--archive-check --archive research/gate-logs-2026-12-10-round32` →
`ARCHIVE_EXISTS=NO`, **`MISSING_LOG=7`**, `ARCHIVE_CHECK_VERDICT=INCOMPLETE`, exit 1 —
the correct answer, and the seven `MISSING_LOG_ITEM` lines name the exact paths.
`--all --archive research/gate-logs-2026-12-10-round31` → `GATE_VERDICT=PARTIAL_PRESENT`,
`MISSING_LOG=0`, `INPUT_SNAPSHOT_MD5=781dd549c66701a861a803ab31e85bde`, exit 1 by design.
AST audit from the tool's own run: `AST_SUBPROCESS_CALLS=0 AST_OUTSIDE_COMPILE_HELPER=0`.

**The one fix the Lead applied, and why.** The lane's `DEF_PROP_DRIFT` check compared
a declaration's `def:Prop=N` against `len(scan["def_prop"])`, i.e. against **all**
`def … : Prop` including parameterised predicate defs. `A300CutFreeEightTenCriterion`
declares `def:Prop=1` (bare obligations) while the source has **2** (`a300_MatchAtUniform (k) (p) : Prop`
is a `Decidable` predicate used as a hypothesis, plus the bare `a300_three_points_scope`),
so the tool emitted `REJECTED / DEF_PROP_DRIFT declared=1 recounted=2` against a source
that is clean. That is a **false REJECTED**, which reads as "the lane lied" — the same
"a number that looks like a failure inside a gate log" hazard this campaign has now hit
three times (round-30 log format, round-32 `SELFTEST_PASS`, here). Fixed surgically at
`gate_round33.py:~1014`: the check now computes both `n_all` and `n_bare`, accepts
**either** convention as non-drift while always printing which one matched
(`DEF_PROP_CONVENTION declared=1 matched=BARE all=2 bare=1 …`), and reserves
`REJECTED / DEF_PROP_DRIFT declared=… recounted_all=… recounted_bare=…` for the case
that matches **neither** convention. No other logic, threshold, or self-test case was
touched; `--selftest` still returns **67/67** after the edit, and A300's row is now
`MISSING_LOG` + `DEF_PROP_OBLIGATION` + `DEF_PROP_CONVENTION` with **no** drift claim.

**Independent re-check of the lane's A300 claim.** `grep -nE 'def [A-Za-z0-9_]+.*: *Prop'`
on the A300 source returns exactly **two** hits — line 75 `a300_MatchAtUniform` (parameterised)
and line 336 `a300_three_points_scope` (nullary). The lane's "source has 2" is right; its
label "drift" was the tool's convention bug, not a defect in the source or the summary.

**`--fix-move` idempotency, re-run by the Lead on a `/tmp` copy of the round-31 archive:**
run 1 `MOVE_ELIGIBLE=0 MISFILED_REMAINING=0 DIR_DIGEST_BEFORE=AFTER=fa47aa25eefabb74f401cc0894900f6c`;
run 2 byte-identical. The real archive was therefore already well-formed, and no file was
moved by the Lead.

**Record verdict for F8 round 33: PASS**, `scripts/gate_round33.py`
`358a335f98ff7d444a2e5c376d72537b` (2188 lines) + this document; `scripts/gate_round32.py`
byte-unchanged at `ab54e092a5460357b60325043e5ffaad`; `research/gate-logs-2026-12-10-round32/`
**still absent by design** — the gap is now *named*, not hidden.
