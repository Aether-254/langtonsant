# GATE_TOOL_ROUND32

Round-32 lane F8. Audit tool for the round-31 gate archive
`research/gate-logs-2026-12-10-round31/`.

| item | value |
| :--- | :--- |
| tool | `scripts/gate_round32.py` |
| md5 | `ab54e092a5460357b60325043e5ffaad` |
| lines | 1696 (`wc -l`; 1697 `len(src.split("\n"))`) |
| run | `python3 scripts/gate_round32.py --self-test` → `SELFTEST=OK` |
| self-test | `SELFTEST_PASS=60/60` (`SELFTEST_POS=30/30`, `SELFTEST_NEG=30/30`) |
| artifact | `SELFTEST_ENCODES_ARTIFACT=0` |
| AST audit | `AST_SUBPROCESS_CALLS=0 AST_OUTSIDE_COMPILE_HELPER=0`, `SUBPROCESS_IMPORTED=False` |

Anything below that is a hardcoded number is either my own md5/lines or a
`SELFTEST_*` tally. Every audit number in this file was **recounted from bytes
by the tool** in the run that printed `INPUT_SNAPSHOT_MD5=d19743df087aa1486f8d7bfea3dfd3ad`.

---

## 1. What this tool DOES

1. **Recomputes, never attests.** Every count is derived from the bytes of a
   `.log` or a `.lean` on disk, and printed next to the rule that produced it:

   - `printed` = number of log lines matching **either** row shape,
     `depends on axioms` **or** `does not depend on any axioms`;
   - `targets` = number of `^#print axioms` lines in the **comment-stripped**
     source (column-0 only; indented occurrences are counted separately and
     reported as a rejection, never silently included);
   - `zero_axiom` = log rows whose axiom list is empty (`[]`);
   - `inhabited_witness` = log rows whose basename matches
     `witness|inhabited|nonvacuous`, plus the sub-count with an empty axiom
     list (strongest form).

2. **Scores the round-30 counting defect instead of hiding it.** A counter
   written as `"depends on axioms" in line` cannot see a zero-axiom row, so it
   under-counts by exactly the number of such rows. The tool keeps that
   defective counter (`naive_count`) and prints both numbers side by side:

   ```
   printed     15  = 12 `depends on axioms` + 3 `does not depend on any axioms`
   naive_count 12  <-- the round-30 defect; it cannot see zero-axiom rows (under by 3)
   ```

   Two self-test cases pin this down by arithmetic, not by consent:
   `pos_zero_axiom_rows_are_counted` (5 == 2 + 3) and
   `pos_defect_would_undercount` (naive == 2, shortfall == 3).

3. **Computes one of four verdicts** from the triple `(EXIT, printed/targets,
   inhabited_witness)`:

   | verdict | meaning |
   | :--- | :--- |
   | `ALL_PASS` | every manifest module is `PASS` |
   | `PARTIAL_PRESENT` | worst is `PASS_PARTIAL`: auditable and consistent, but a `def … : Prop` obligation exists, or the log has no inhabited-witness row |
   | `REJECTED_PRESENT` | some module is not auditable: record absent, no `EXIT=` declared, declaration disagrees with the recount, or a `private theorem`/`private lemma` |
   | `FAIL` | a real failure: empty log, `sorryAx` in the log, `error:` line, `EXIT` declared nonzero, md5 drift, `printed != targets`, `printed == 0`, or a forbidden token in the de-commented source |

   `EXIT` is transcribed from a `.summary` and is **always printed as
   `EXIT=<n>(declared)`**, next to the declaration file it came from. This tool
   has no way to observe an exit status, so it never says it did.

4. **De-comments before scanning.** A real Lean comment stripper: nested
   `/- -/` blocks, `--` to end of line, string literals (with escapes),
   character literals, identifier ticks. Removed bytes become spaces, so line
   numbers and total length are preserved (asserted by
   `neg_stripper_preserves_offsets`). Forbidden tokens are then looked for in
   code only: `sorry`, `admit`, custom `axiom ` declarations, `native_decide`,
   `Lean.ofReduceBool`, `implemented_by`, `private theorem`, `private lemma`.

5. **Separates a `def … : Prop` OBLIGATION from a theorem.** A
   `def <name> <params> : Prop` is an assembly obligation; it owns no
   `#print axioms` row and must not be counted as a theorem. Two fixed
   regression cases, both real declarations found by the structural scanner:

   | case | file | line | form |
   | :--- | :--- | ---: | :--- |
   | `a298_MatchAtUniform` | `scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean` | 66 | parameterised |
   | `s106_open` | `scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean` | 199 | bare |

6. **Detects `sorryAx` from the log only.** Source `sorry` and log `sorryAx`
   are two different axes; the log axis is counted from log bytes and reported
   separately (`pos_sorryAx_from_log_only` proves a log with `sorryAx` and a
   source with no `sorry` both behave correctly).

7. **Audits itself.** `ast`-walks its own source and asserts there are zero
   `subprocess.run`/`Popen`/`os.system`-class calls and no `subprocess` import
   (`neg_ast_no_subprocess_in_this_tool`), with two positive controls proving
   the audit can see `subprocess.run` inside a compile helper and can flag one
   outside it.

8. **Other modes.** `--strip FILE` (prints the de-commented source plus the
   length/newline invariants), `--scan FILE` (targets, forbidden hits,
   `def:Prop` with `parameterised=`), `--module M`, `--all`, and
   `--fix-move [--dry-run] [--manifest …]`.

9. **Proves idempotence by running twice.** `--fix-move` reports
   `MOVE_ELIGIBLE`, then a `DIR_DIGEST` of the archive (md5 over `name, md5`
   pairs) before and after. Two consecutive real runs:

   ```
   MOVE_ELIGIBLE=0   DIR_DIGEST_BEFORE=4cbaf9cefe0e929fee2b7a4968ef4088   DIR_UNCHANGED=yes
   MOVE_ELIGIBLE=0   DIR_DIGEST_BEFORE=4cbaf9cefe0e929fee2b7a4968ef4088   DIR_UNCHANGED=yes
   ```

   The self-test's positive control (`pos_fixmove_moves_once_then_zero`,
   temp dir) proves the moving path works: run 1 moves 2 files with bytes
   preserved, run 2 moves 0, and the directory digest is equal. A real
   archive is only mutated by an explicit narrower `--manifest`; a dry run with
   the brief's eight names reports `MOVE_ELIGIBLE=10` and changes nothing
   (`DIR_UNCHANGED=yes`, 15 files still present).

---

## 2. What this tool DOES NOT DO

- **It does not compile anything.** No `lake`, no `lean`, no `subprocess`
  import at all (`AST_SUBPROCESS_CALLS=0`). No `.lean` was written or built for
  this lane.
- **It does not observe `EXIT`.** Every `EXIT` value is a *declaration*
  transcribed from a `.summary`; the tool prints `(declared)` and names the
  file. A green table means "the record is internally consistent and
  recomputes", not "I ran the compiler".
- **It does not treat an `.olean` as evidence.** `.olean` files are never
  opened, hashed or timed. Their existence proves that *some* run happened at
  *some* time on *some* source bytes, which is not the claim under audit.
- **It does not decide mathematics.** No theorem is claimed true; no proof
  step is checked. A `#print axioms` row proves only which axioms the kernel
  used on the bytes that were compiled.
- **It does not repair the archive.** `--fix-move` relocates records between
  directories only, preserves bytes (md5 before == after), skips files touched
  within `--min-age` seconds, and is a no-op the second time.
- **It does not resolve `def … : Prop` into anything.** Detecting an
  obligation marks the module `PASS_PARTIAL`; it does not attempt the proof.
- **It does not vouch for the sources' provenance.** It hashes the source it
  read and compares that hash with the declaration's; agreement is reported,
  authorship is not.

---

## 3. Observed results over `research/gate-logs-2026-12-10-round31/`

Run: `python3 scripts/gate_round32.py --all` (exit 1: aggregate is not
`ALL_PASS`). `INPUT_SNAPSHOT_MD5=d19743df087aa1486f8d7bfea3dfd3ad` over 36
consulted files.

**The archive does not contain what the brief says it contains.** 15 files,
10 subjects, and **zero `.summary` files**:

```
ARCHIVE_FILES=15
ARCHIVE_BY_KIND {'ATTEMPTS': 5, 'LOG': 10}
ARCHIVE_DECLARATIONS=0 []
MODULES_NAMED=8 PRESENT=5 ABSENT=3
ABSENT_MODULES ['S107LayerTablePeriodMinimal', 'CaseI95EighteenthFamilyPrefix', 'Round139RankOneRungNine']
```

- `S106, A298, A299, BP145, Round141` are present as `<M>.log`.
- `S107, CaseI95, Round139` have **no log in this archive** — a
  `Round139` log does not exist anywhere; `S107` and `CaseI95` logs exist only
  in the round-30 archive. The tool therefore prints `printed=ABSENT/8`,
  `ABSENT/35`, `ABSENT/63` and reason `RECORD_ABSENT`, and refuses to borrow
  the older bytes as if they were this gate's.
- The remaining **5 subjects are round-30 carry-overs**: `A297, BP144,
  Round140, S103, S104` appear here with `.lean.log` bytes **identical** to the
  round-30 archive (`LOG_BYTES_IDENTICAL_TO_ROUND30=yes` for all five, plus an
  `.attempts.log` each).

Because the archive holds no declarations, `EXIT` is read from the round-30
`.summary` files (`DECL_DIR=research/gate-logs-2026-12-10-round30`), and every
module block names that file. Cross-checks against those declarations found
**no drift**: md5, `targets`, `printed` and `zero_axiom` all recompute to the
declared values for every module with both a log and a declaration.

### Verdict table (named eight)

| module | verdict | EXIT (declared) | printed/targets | zero_ax | naive (defect) | def:Prop | witness |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- | ---: |
| S106CandidateGeomParityResidueTwo | PASS_PARTIAL | 0 | 12/12 | 3 | 9 | 1 bare | 1 (0 axiom-free) |
| A298CutFreeMatchCriterion | PASS_PARTIAL | 0 | 15/15 | 3 | 12 | 1 parameterised | 0 |
| A299CutFreeThreeQuarterBound | PASS_PARTIAL | 0 | 18/18 | 1 | 17 | – | 0 |
| BP145PortVoltageSlackBound | PASS | 0 | 10/10 | 3 | 7 | – | 3 (3 axiom-free) |
| Round141RankUsedPerWordThreshold | PASS_PARTIAL | 0 | 10/10 | 5 | 5 | 1 bare | 0 |
| S107LayerTablePeriodMinimal | REJECTED | 0 | ABSENT/8 | – | – | – | – |
| CaseI95EighteenthFamilyPrefix | REJECTED | 0 | ABSENT/35 | – | – | 3 bare | – |
| Round139RankOneRungNine | REJECTED | 0 | ABSENT/63 | – | – | 1 bare | – |

```
AGGREGATE_NAMED_8:   all_pass=1 partial=4 rejected=3 failed=0
AGGREGATE_PRESENT_5: all_pass=1 partial=4 rejected=0 failed=0
GATE_VERDICT_NAMED_8=REJECTED_PRESENT
GATE_VERDICT_PRESENT_5=PARTIAL_PRESENT
```

Both numbers are printed because they answer different questions: the *named*
aggregate asks "is the brief's claim auditable", and it is not (3 of 8 records
are absent); the *present* aggregate asks only about bytes that exist, and no
present record contains a failure.

### Carry-over subjects (not in the brief's list)

| module | verdict | printed/targets | zero_ax | naive |
| :--- | :--- | :--- | ---: | ---: |
| A297CutFreeDensityThreePoints | PASS | 11/11 | 2 | 9 |
| BP144TurnAnglePopcountIdentity | PASS | 15/15 | 3 | 12 |
| Round140RankUsedFiniteWindowGate | PASS | 12/12 | 7 | 5 |
| S103SurvivorPopcountParity | PASS | 14/14 | 6 | 8 |
| S104TraceDriftConcatSplit | PASS | 39/39 | 20 | 19 |

The last column is the whole point of the tool: a round-30-style counter would
have reported `19/39` for S104, `5/12` for Round140, `8/14` for S103 — three
"unprinted targets" alarms that are artifacts of the counter, not of the gate.

No `sorry`, `admit`, custom `axiom`, `native_decide`, `Lean.ofReduceBool`,
`implemented_by`, `private theorem` or `private lemma` was found in any of the
13 module sources after stripping comments (`SOURCE_FORBIDDEN` never fired).

---

## 4. Self-test

```
$ python3 scripts/gate_round32.py --self-test
SELFTEST_POS=30/30
SELFTEST_NEG=30/30
SELFTEST_PASS=60/60
SELFTEST_FORMAT=PASS=60/DENOM=60 (denominator is P+N=30+30=60, not the numerator)
ARTIFACT_CHECK expectations_are_literal_constants=True (60/60 cases)
ARTIFACT_CHECK two_independent_counters_agree_on_archive=yes (15 files)
ARTIFACT_CHECK real_file_controls_use_declared_targets=13/13
SELFTEST_ENCODES_ARTIFACT=0
SELFTEST=OK
```

The round-30 format defect is fixed by printing `SELFTEST_PASS=<P>/<P+N>` — the
denominator is `P+N`, spelled out on the next line (`60`), not a numerator or a
hand-written constant.

`SELFTEST_ENCODES_ARTIFACT=0` rests on three checks, all visible in the output:

1. **Every expectation is a literal constant written in the self-test body.**
   No case computes its expected value by calling the function it tests
   (60/60 cases flagged literal).
2. **Two independent implementations of the row rule agree** on all 15 real
   archive logs: the regex counter and a character-scan counter
   (`count_printed_chars`). A rule that were fitted to its own answers could
   not survive a second, differently-written implementation.
3. **Real-file controls compare against an external source**: the recounted
   `targets` of 13 real modules are checked against the `targets=`/`total=`
   number the gate *declaration* asserted, not against the tool's own earlier
   output (13/13 agree).

Positive controls (30) cover: the zero-axiom counting rule and the naive
under-count, `sorry`, `admit`, custom `axiom`, `native_decide`,
`Lean.ofReduceBool`, `implemented_by`, `private theorem`, `private lemma`,
parameterised and bare `def:Prop`, multi-line parameterised heads,
log-only `sorryAx`, `error:` lines, `PASS`/`FAIL`/`REJECTED`/`PASS_PARTIAL`
verdicts on synthetic records (md5 drift, missing `EXIT=`, `EXIT=1`, short
`printed`, zero-axiom drift, obligation, no witness), `--fix-move` idempotence,
and the two AST controls.

Negative controls (30) cover: nested block comments, line comments, the real
modules' "no `sorry`" docstring header, string literals, identifiers containing
`sorry`, `def … : Nat`/`Nat -> Prop` non-hits, `def:Prop` inside comments, a
`(h : Prop)` theorem binder, `axiom` used as a binder name, a clean log, the
stripper's exact output, offset preservation, the tool's own AST (no
`subprocess`), the tool's own md5 stability, the two fixed regression cases,
and 13 real-module `targets`-vs-declaration controls.

---

## 5. Commands used (and their exit codes)

```
python3 scripts/gate_round32.py --self-test          # 0, SELFTEST=OK, 60/60
python3 scripts/gate_round32.py --all                # 1, GATE_VERDICT_NAMED_8=REJECTED_PRESENT
python3 scripts/gate_round32.py --fix-move           # 0, MOVE_ELIGIBLE=0, DIR_UNCHANGED=yes
python3 scripts/gate_round32.py --fix-move           # 0, MOVE_ELIGIBLE=0, same DIR_DIGEST
python3 scripts/gate_round32.py --fix-move --dry-run --manifest <the eight>   # 0, MOVE_ELIGIBLE=10, nothing moved
python3 scripts/gate_round32.py --scan  scratch-codex/persist-a-width/A298CutFreeMatchCriterion.lean
python3 scripts/gate_round32.py --strip scratch-codex/persist-b/S106CandidateGeomParityResidueTwo.lean
```

`--all` exits 1 by design unless the aggregate is `ALL_PASS`; a non-`ALL_PASS`
aggregate is a result, not a tool error (the self-test exits 0 on its own).

No `.lean` file was created or compiled, no `lake build` was run, and no file
outside `scripts/gate_round32.py` and this document was touched.
