LANE=F8 ROUND=30 FILE=scripts/gate_round30.py

# ROUND 30 — lane F8: four named defects of the round-29 gate, fixed

**Object.** `scripts/gate_round30.py` (2 477 lines, md5 `1bef5151dde4716c552a804e732f8230`),
a stdlib-only Python 3 gate, plus this file (md5 printed in §9). **Not** `gate_round29.py`:
that file (1 860 lines, md5 `05ddac19…`) and `research/GATE_TOOL_ROUND29.md` are archive and
were not modified. No `.lean` file was opened for writing, no `lake build`, no network, no
process spawned except `/usr/local/bin/lean` (the campaign's 2-slot `flock` wrapper), no git
commit. `git status` confirms zero modified tracked files.

**Scope honesty up front (important).** Three of the four fixes below change what the tool
*says* and *how it is tested*; only fix 4 changes a real behaviour (a `--fix-move` loop that
round 29 could not terminate). **Making the aggregate verdict readable is a defect in the
reporting layer, not a reduction in the number of auditable-module holes: after the fix there
are still 2 modules rejected and 4 modules partial out of 13.** Any reading of this document as
"the round-29 findings got better" is wrong. TIER: KERNEL (the run in §5 is measured).

---

## 1. Run it

```bash
cd /root/langtonsant

# the thirteen round-29 artifacts (default when no module is named)
python3 scripts/gate_round30.py

# also name the six sibling-lane modules that may not exist yet (they become MISSING)
python3 scripts/gate_round30.py --expect-absent

# controls only / one module / several modules
python3 scripts/gate_round30.py --selftest
python3 scripts/gate_round30.py --module scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean
python3 scripts/gate_round30.py --modules a.lean b.lean c.lean --archive /tmp/g

# class S: read-only scan, then the idempotent rename
python3 scripts/gate_round30.py --stale DIR
python3 scripts/gate_round30.py --stale DIR --fix-move      # second identical run: stale=0

# re-audit a directory of summaries; audit another tool's self-test
python3 scripts/gate_round30.py --reaudit DIR
python3 scripts/gate_round30.py --selftest-audit scripts/some_selftest.py
```

`LEAN_PATH` is set inside the tool to `.lake/build/lib/lean` plus the five `persist-*`
directories; every compile is `/usr/local/bin/lean -M1536 -DwarningAsError=true -o
<archive>/<Name>.olean` run with `cwd` = the module's own directory. The archive default is
`/tmp/gate30-archive`, so a plain run writes nothing into the repository. Exit code 0 only for
aggregate `ALL_PASS` with a full self-test, a clean AST audit, and no `MISSING` module.

---

## 2. Fix 1 — the aggregate verdict has four names

**The defect.** Round 29 printed a single run-level word and printed `GATE_VERDICT=FAIL`
whenever not every module was a plain `PASS`. A run whose worst module merely left a
`def : Prop` unprinted therefore ended with the same word as a run in which nothing compiled.
That is a reading defect, and it is the one this lane was told to fix first.

**The fix.** The per-module verdict keeps its round-29 name (`PASS`, `PASS_PARTIAL`,
`REJECTED_PRIVATE_DECL`, …); only the run-level word changed, and it is now *computed* from
the partition that is printed beside it (`AGGREGATE_PARTITION`), so the word can never
disagree with the table:

| aggregate | meaning |
| :--- | :--- |
| `ALL_PASS` | every present module is `PASS` |
| `PARTIAL_PRESENT` | worst is `PASS_PARTIAL`: compiled, auditable, at least one obligation has no axiom row |
| `REJECTED_PRESENT` | some module compiled but is not auditable (private decl, forbidden source, no `EXIT=`, foreign/stale summary) |
| `FAIL` | some module really failed: compile error, timeout, md5 drift, `-M1536` cap, `maxErrors`, `sorryAx` in the log, a source `axiom`, a 0-byte log, a print target with no axiom row, or no present module at all |

Severity is `FAIL > REJECTED_PRESENT > PARTIAL_PRESENT > ALL_PASS`; each row of the table also
gets an explicit `MODULE_VERDICT=<Name> <verdict>` line, and `INDEX.tsv` now labels its
per-module column `MODULE_VERDICT=` so it cannot be confused with the run-level word.
TIER: KERNEL for the four names on real and synthetic records; TIER: TOOL-CLAIM for the claim
that this is more readable — readability is not measurable here.

**Measured.** Identical commands, before/after the naming change, produce the same
per-module table (§5); only the last line differs. Round 29 would have ended this run with
`GATE_VERDICT=FAIL`; round 30 ends it with:

```
AGGREGATE_PARTITION: all_pass=7 partial=4 rejected=2 failed=0 missing=0
AGGREGATE_REASON=2 module(s) compiled but cannot be audited: …S97RankParityBPlusTwoFour.lean=REJECTED_PRIVATE_DECL, …S98BotOccupiedWordCharacterization.lean=REJECTED_PRIVATE_DECL
GATE_VERDICT=REJECTED_PRESENT  (aggregate; modules=13, selftest_pass=True, ast_audit=True, missing=0)
```

A single fully-passing module really does end at `ALL_PASS` with exit 0 (measured:
`--module …/S99StaircaseNetXWitness.lean` → `GATE_VERDICT=ALL_PASS`, exit 0). TIER: KERNEL.

---

## 3. Fix 2 — parameterised `def … : Prop` is found structurally

**The defect.** A nullary pattern `def [Name] *: *Prop` cannot see

```lean
def s102_decides (m P : Nat) (w : Nat → Bool) : Prop
```

which is exactly the S102 obligation `S102BotOccupiedArcWordDecision` left unprinted.

**The fix.** The detection is AST-free but structural, and rests on a stated invariant rather
than on a regex: `type_text_of()` slices the declaration head at the **last depth-0 `:`**, so
every binder group — `(m P : Nat)`, `{α : Type}`, `[DecidableEq α]`, `(w : Nat → Bool)`,
`(h : (1 : Nat) = 1)` — lies to the *left* of the slice and can never be mistaken for the
result type, however many `:`/`→`/`=` it contains. `_strip_binders()` then removes a
`∀ x,` / `(x : T) →` prefix written into the type, redundant outer parens are dropped, and the
surviving head must be **exactly** `Prop`. That last condition is *stricter* than round 29's
`head[:4] == "Prop"`, which accepted `def f : Prop → Prop` as a `def:Prop` obligation; that
false positive is now a self-test negative.

Two fixed regression cases, as instructed:

* `scratch-codex/persist-b/S102BotOccupiedArcWordDecision.lean` — must yield exactly one
  `def:Prop`, `s102_decides`.
* `scratch-codex/persist-b/S98BotOccupiedWordCharacterization.lean` — must yield exactly one
  `def:Prop`, `BotFluxOccupied`.

Both are asserted on the **shape** (a parameterised `def … : Prop` must be detected), and the
observed unprinted set is *printed* rather than asserted:

```
REGRESSION_CASES: S102=defs_prop:s102_decides unprinted:s102_decides | S98=defs_prop:BotFluxOccupied unprinted:BotFluxOccupied
```

Asserting "S102 has exactly 1 unprinted" would recreate the very class-T trap this tool
rejects (a test that fails forever once the artifact is repaired). The shape is the invariant;
the count is a measurement. TIER: KERNEL for the two measurements above; TIER: TOOL-CLAIM that
the shape assertion is the right invariant.

**Honest note on impact.** Running both parsers over all thirteen modules gives *identical*
`def:Prop` sets and identical theorem counts before and after the change (measured pairwise,
13/13 equal). So fix 2 strengthens the detector without moving any number in this round's
table — the round-29 tool already caught `s102_decides` and `BotFluxOccupied`; what it lacked
was a test that would notice if it stopped. TIER: KERNEL.

---

## 4. Fix 3 — the reason for rejecting `private` is corrected (rule kept, reason withdrawn)

**Withdrawal.** Round 28/29 wrote: *"Lean cannot address a private declaration with
`#print axioms` … it can never be audited."* **That sentence is false and is withdrawn.**
TIER: KERNEL — measured on this toolchain (Lean 4.36.0, `/tmp/f8r30/exp`):

```
$ cat Pvt3.lean
namespace Demo.Priv
private theorem hidden_theorem : True := trivial
theorem visible : True := trivial
end Demo.Priv
#print axioms Demo.Priv.hidden_theorem
$ lean -o Pvt3.olean Pvt3.lean
'_private.Pvt3.0.Demo.Priv.hidden_theorem' does not depend on any axioms    <-- inside the module: WORKS

$ cat Cons3.lean
import Pvt3
#print axioms Demo.Priv.visible
#print axioms Demo.Priv.hidden_theorem            <-- unknownIdentifier
$ LEAN_PATH=. lean Cons3.lean
'Demo.Priv.visible' does not depend on any axioms
Cons3.lean:3:14: error(lean.unknownIdentifier): Unknown constant `Demo.Priv.hidden_theorem`
```

So: **inside** the declaring module the *source* name prints a full axiom row (naming the
mangled `_private.<Module>.0.<Name>`); the mangled spelling cannot even be parsed
(`unexpected token '.'`), the guillemet spelling is `unknownIdentifier`, and from **any**
importing module every spelling fails.

**The replacement reason, printed by the tool next to the verdict** (`PRIVATE_REASON=` in the
`.summary`, and in every `reason:` line):

> a private declaration is addressable only INSIDE its own module (measured: `#print axioms
> <source name>` prints `'_private.<Module>.0.<Name>'` there, while the mangled spelling, the
> guillemet spelling and every import-time reference fail with `unknownIdentifier`); therefore
> it cannot be re-audited from ANY other module, and a coverage figure that counts it as
> audited is inflated.

`REJECTED_PRIVATE_DECL` is kept unchanged: a private theorem is un-auditable *for anyone but
the file itself*, so a coverage number that counts it is inflated, and a lane that drops the
in-file `#print` (as S97 and S98 both effectively do — they print the public theorems only)
leaves no way to recover the row. The tool now also refuses the withdrawn sentence: the
self-test asserts it does not appear in any reason line.

**Second measured detail (new, and it matters for the counters).** `private lemma` is a
*syntax error* on Lean 4.36.0 — `private` accepts `theorem`/`def`/`instance`/… but not
`lemma`:

```
$ printf 'private lemma hidden_lemma (n : Nat) : n = n := rfl\n' > PvtL.lean
$ lean PvtL.lean
PvtL.lean:1:7: error: unexpected identifier; expected 'abbrev', 'axiom', …, 'theorem'…
```

Consequence: on this toolchain `private_lemmas` is structurally 0 for any module that compiles
(a source containing one cannot pass anyway). It is kept as a counter, not relied on.
TIER: KERNEL.

---

## 5. Fix 4 — `--fix-move` is idempotent (the one real behaviour change)

**The defect.** A renamed record still ends in `.summary` and its own `file=` field still
resolves, so round 29 re-classified its own quarantined files as stale and moved them again.
Measured, round-29 tool on the same directory, second pass:

```
MOVED …/S100FinalHeadingCountDetermined.STALE.20261210T005939Z.summary
   -> …/S100FinalHeadingCountDetermined.STALE.20261210T005939Z.STALE.20261210T005948Z.summary
STALE_SCAN: 7 summary file(s): stale_summary=2 moved=2
```

A third run would move them again. TIER: KERNEL.

**The fix.** `*.STALE.*.summary` names are *quarantined*: excluded from the stale set,
counted separately, never re-moved. Measured on `/tmp/f8r30/logs29-stale` (a copy of
`research/gate-logs-2026-12-10-round29` with the S102 md5 and the S100 line count corrupted,
so both really are stale):

```
run 1:  STALE_SCAN: 7 summary file(s): stale_summary=2 moved=2 quarantined=0    (exit 0)
        MOVED …S100FinalHeadingCountDetermined.summary -> …S100FinalHeadingCountDetermined.STALE.20261210T005939Z.summary BYTES_PRESERVED=yes
        MOVED …S102BotOccupiedArcWordDecision.summary  -> …S102BotOccupiedArcWordDecision.STALE.20261210T005939Z.summary  BYTES_PRESERVED=yes
run 2:  STALE_SCAN: 5 summary file(s): stale_summary=0 moved=0 quarantined=2    (exit 0)
run 3:  exit 0, nothing moved
```

`--fix-move` renames only: no file is deleted, and the bytes before/after are compared and
reported (`BYTES_PRESERVED=yes`). The self-test additionally proves the control is not
vacuous: the *same bytes* under a live name are still `STALE_SUMMARY`. TIER: KERNEL.

**Class S and class T are unchanged in intent.** `SELFTEST_ENCODES_ARTIFACT=0` is still
printed on every run and a non-zero value still fails the run; the round-29 log directory is
still scanned read-only by `--stale`.

**A side finding worth recording.** `--reaudit research/gate-logs-2026-12-10-round29` (read
only) reports the round-29 archive's own per-module summaries as **not gate records**:

```
REAUDIT: 7 summary file(s): rejected_no_exit=1 stale_summary=0 drift=0 no_verdict=0 not_pass=0 foreign_format=6 missing=0 quarantined=0 moved=0
```

Six carry `GATE_TOOL=manual-by-lead` (so `FOREIGN_FORMAT`: classified, never converted into a
verdict) and `F9_CENSUS.summary` has no anchored `EXIT=` (`REJECTED_NO_EXIT`). Their md5/`lines`
dimension does match the live sources, which is why `--stale` calls them `OK` — but an
md5 match is not a gate record. The round-29 *table* in `GATE_TOOL_ROUND29.md` came from the
tool and is unaffected; the round-29 *archive* cannot be re-audited. TIER: KERNEL.

---

## 6. Self-test inventory (printed on every run)

```
AST_AUDIT: tokens=(…, 'subprocess', …) sanctioned=1 outside=0 detail={'subprocess': [(1381, 'subprocess.run', 'gate_one')]}
AST_AUDIT_OK=yes sanctioned=1 outside=0
SELFTEST_ENCODES_ARTIFACT=0
REGRESSION_CASES: S102=defs_prop:s102_decides unprinted:s102_decides | S98=defs_prop:BotFluxOccupied unprinted:BotFluxOccupied
SELFTEST_PASS=50/44  (positive=50/50 negative=44/44 total=94)
SELFTEST_COUNTS=positive=50 negative=44 total=94 failed=0
```

`SELFTEST_PASS=<positive>/<negative>`; 94 controls, **50 positive ≥ 30** and **44 negative
≥ 30**, all passing. Every fixture is created under `tempfile.TemporaryDirectory()`; none is
written into the repository. `subprocess.run` appears exactly once in the whole file, inside
`gate_one` — no selftest, no stale scan and no re-audit can spawn or compile anything.

The ≥ 30-negative requirement is met with margin, and 18 of the 44 negatives are new in
round 30 and target precisely the two new mechanisms:

*parameterised `def:Prop` (8 negatives)* — `Nat → Prop`; an arrow inside a binder; `Prop → Prop`;
`List Prop`; a parenthesised `(Nat → Prop)` result; `PropX`; a colon-less `def f := 3`; a
`theorem` whose type is `Prop`.

*four-name aggregate / MISSING (9 negatives)* — a `MISSING` module is not `FAIL` and lands in
its own bucket; a run of only-`MISSING` modules is `FAIL` (fail-closed); the round-29
readability defect (a `PARTIAL_PRESENT` run is not `FAIL`); `MISSING` blocks exit 0 unless
`--allow-missing`; `run_ok` refuses `PARTIAL_PRESENT` with a clean self-test; `run_ok` refuses
when the tool's own self-test failed; an unknown per-module verdict cannot be laundered into
`ALL_PASS`; a quarantined summary is never re-classified as stale; the idempotence control is
not vacuous.

New positives include the seven Prop-shape cases (param3 / implicit+instance / noncomputable /
colon-in-binder / multi-line head / `abbrev` / structure field), the two inline fixtures
(S102-shape, S98-shape), the two real-artifact regression cases, four aggregate-name cases, the
`MISSING` render/round-trip, the round-29-tool format acceptance, the `MODULE_VERDICT=` index
label, the printed `PRIVATE_REASON`, and the `--fix-move` idempotence + byte-preservation pair.

Carried forward from round 29 unchanged: `sorryAx`-only-from-the-log (plus the real class-8
`/tmp` module that really compiles to `'demo_recovers' depends on axioms: [sorryAx]`), the
wrapped-axiom-row joiner, `REJECTED_NO_EXIT`, `DRIFT`, `FOREIGN_FORMAT`,
`REJECTED_FORBIDDEN_SOURCE`, `REJECTED_CUSTOM_AXIOM`, CRLF twin parsing, the
`render_summary`/`index_row` determinism check, and `SELFTEST_ENCODES_ARTIFACT`.

---

## 7. Real-module table — the thirteen round-29 artifacts (measured, not predicted)

Archive `/tmp/gate30-real` (and `/tmp/gate30-real13` for the thirteen alone). Every present
row has `EXIT=0`, 0 errors, 0 warnings, 0 cap hits, `SORRYAX_IN_LOG=0`, and
`md5_before == md5_after`. Full 32-hex md5s below; total wall time for all 19 named modules:
**94 s**, and two consecutive runs produced byte-identical `INDEX.tsv`,
`INDEX.LANE-F8.tsv` and per-module `.summary` files (`cmp` clean; only the append-only
`*.attempts.log` grows by design).

| # | module | md5 | thm printed/total | `def:Prop` printed | `PRIVATE_DECLS` | open obligations (unprinted) | verdict |
| --: | :--- | :--- | :-: | :-: | --: | :--- | :--- |
| 1 | `S96PrunerSurvivorCompleteness` | `8314909dab0b83283cfeca76a019c0a1` | 7/7 | 0/2 | 0 | `s96_no_consistent_word_24`, `s96_survivorComplete_24` | **PASS_PARTIAL** |
| 2 | `S97RankParityBPlusTwoFour` | `8c376cb80b16b3b68c4ec1919ff483e4` | 11/12 | 1/1 | **1** | `en_gate_black` (private) | **REJECTED_PRIVATE_DECL** |
| 3 | `S98BotOccupiedWordCharacterization` | `7e96c129945de0cc59ece830eaa2ed62` | 11/15 | 0/1 | **4** | 4 private helpers + `BotFluxOccupied` | **REJECTED_PRIVATE_DECL** |
| 4 | `S99StaircaseNetXWitness` | `c34a273668d79d121ce4b1265c1095ca` | 16/16 | 0/0 | 0 | — | **PASS** |
| 5 | `A295CutFreenessWidthStructure` | `021b511a6a990051ff0bd933812ce92f` | 27/27 | 0/1 | 0 | `CutFreeBelow` | **PASS_PARTIAL** |
| 6 | `A296CutFreeSurvivorType` | `356e00e71652c7ccdeda48055456dcdb` | 17/17 | 1/1 | 0 | — | **PASS** |
| 7 | `Round138RankOneEvenSeparationGate` | `c2230479200d46c5c97b1ed9d08189fc` | 15/15 | 0/2 | 0 | `EvenSep`, `ThirdTraversal` | **PASS_PARTIAL** |
| 8 | `CaseI92SeventeenthFamilyWitness` | `d292fdd7c1393b3c1b6b7ef5522e2f7e` | 9/9 | 0/0 | 0 | — | **PASS** |
| 9 | `CaseI93SecondFamilyWitness` | `a0959dd611eaca3aaa8032b4d6faf615` | 9/9 | 0/0 | 0 | — | **PASS** |
| 10 | `BP143NonMonotonePortQuantity` | `8b0d5cd104f6a27571ca6ace470e06ff` | 16/16 | 0/0 | 0 | — | **PASS** |
| 11 | `S100FinalHeadingCountDetermined` | `4cf0c1270fbe8dd0d05249976296bd69` | 19/19 | 0/0 | 0 | — | **PASS** |
| 12 | `S101SurvivorCountStratification` | `cf9de8db3dee4d9c566e0e3bcb027a11` | 72/72 | 0/0 | 0 | — | **PASS** |
| 13 | `S102BotOccupiedArcWordDecision` | `e82d1d1272e061ab022bb0f8ff22ea10` | 12/12 | **0/1** | 0 | `s102_decides` | **PASS_PARTIAL** |

Read it plainly:

* The seven modules round 29 also gated land on **exactly the round-29 verdicts** (S96 partial,
  S97 rejected, S98 rejected, S99 PASS, A295 partial, R138 partial, CaseI92 PASS) — fix 2 did
  not move a number (§3), and the two rejected modules are rejected for the same declarations
  (`en_gate_black`; `downDepartures_even_layer_split`, `filter_or_length_of_disjoint`,
  `inDir_vertical_of_even_layer`, `outDir_down_iff_on_even`), now with the corrected reason.
* **`S102` is `PASS_PARTIAL`, not `PASS`**: all 12 theorems have axiom rows, but the
  parameterised `def:Prop` `s102_decides` has none. This is also what the round-29 lane's own
  summary recorded (`DEF_PROP=1 … MIS-REPORT`) once it corrected itself, and it is the reason
  fix 2 exists. Any report claiming S102 is a clean `PASS` is reading a `12/12` and stopping.
* **`S96` is `PASS_PARTIAL`**, not `PASS`: two `def:Prop` obligations
  (`s96_no_consistent_word_24`, `s96_survivorComplete_24`) carry no axiom row.
* Seven modules are full `PASS` at 100 % theorem coverage with no open `def:Prop`:
  S99, A296, CaseI92, CaseI93, BP143, S100, S101.

### The six sibling lanes (named, not yet written)

`--expect-absent` also names the six modules other lanes are writing this round. A `.lean` that
does not exist is `MISSING`: **not `FAIL`**, and never evidence.

| module | state |
| :--- | :--- |
| `scratch-codex/persist-b/S103BotLayerFluxWitness.lean` | `MISSING` |
| `scratch-codex/persist-b/S104SubwordTransport.lean` | `MISSING` |
| `scratch-codex/persist-b/S105ResidualFluxBudget.lean` | `MISSING` |
| `scratch-codex/persist-bprime/BP144NonMonotoneMonotoneGap.lean` | `MISSING` |
| `scratch-codex/persist-a-width/A297CutFreeRankDefect.lean` | `MISSING` |
| `scratch-codex/persist-c/Round140RankOneOddSeparationGate.lean` | `MISSING` |

```
AGGREGATE_PARTITION: all_pass=7 partial=4 rejected=2 failed=0 missing=6
MISSING=6 (file does not exist: not a FAIL, and not evidence)
GATE_VERDICT=REJECTED_PRESENT  (aggregate; modules=19, selftest_pass=True, ast_audit=True, missing=6)
```

Three guards keep `MISSING` from becoming a silent skip, since round 29 deliberately failed a
missing file:

1. `MISSING` contributes to no bucket, so it can never buy `ALL_PASS`; a run in which **every**
   named module is missing is aggregate `FAIL` (`no present module at all`) — measured:
   `GATE_VERDICT=FAIL`, exit 1. TIER: KERNEL.
2. Any `MISSING` keeps the exit code nonzero unless `--allow-missing` is passed *and* the
   present modules are all `PASS`. Measured: the 13-module run exits 1, the single-`S99` run
   exits 0.
3. Each `MISSING` record also probes the repository for a file with the same
   `S#/BP#/A#/Round#` token, so a wrong guess at the path is visible as such:
   `no .lean with the same S#/BP#/A#/Round# token exists anywhere under scratch-codex/ either`
   (measured for all six). The paths above are therefore *placeholders for names*, and the tool
   says so rather than implying the file is at that exact path. TIER: KERNEL.

---

## 8. What `PASS` still cannot see (unchanged from round 29, restated because it matters)

`PASS` means: *the kernel accepted this file, at this source md5, with an axiom row for every
theorem and every `def : Prop`, no forbidden source token, and no `sorryAx` in the log.* It
does **not** mean the mathematics is right, and this tool cannot see:

* **a false theorem** — `#print axioms` on `2 + 2 = 5` is as clean as on `2 + 2 = 4`;
* **a theorem that should exist but was never written** — nothing here enumerates the
  obligations a lane *ought* to have stated; a file that states nothing is `PASS` with 0/0;
* **a stale imported `.olean`** — `LEAN_PATH` resolves whatever is on disk at that second, so a
  `P` proved against a superseded `P` upstream is invisible here;
* **a constant hidden behind a variable** — a bound introduced as `def c := 7` and used as a
  numeric cap is audited as a definition, not as the claim it encodes;
* **the meaning of `private`** beyond the coverage statement in §4;
* **anything semantic about summaries or self-tests**: those checks are byte/source heuristics,
  and a summary with no recorded md5 and no recorded `lines=`, or a self-test that hides its
  artifact constant behind a variable, is outside their field of view.

This tool **cannot verify mathematical correctness** and no output of it should be quoted as
doing so. What it can say is narrow and checkable: the kernel accepted these bytes, and every
declared obligation has (or does not have) an axiom row that names it. TIER: TOOL-CLAIM for
the boundary list; TIER: KERNEL for each individual counter that backs the `PASS` word.

Two things this round must not be read as claiming:

1. **The aggregate word getting prettier is not a defect disappearing.** Two modules are still
   unauditable (2 rejected) and four still carry an obligation with no axiom row.
2. **`REJECTED_PRESENT` is not a new finding.** S97's `en_gate_black` and S98's four private
   helpers were already rejected by round 29; what changed is that the reason printed beside
   them is now true.

---

## 9. Files, hashes, and what was not touched

| file | lines | md5 |
| :--- | --: | :--- |
| `scripts/gate_round30.py` | 2 477 | `1bef5151dde4716c552a804e732f8230` |
| `research/GATE_TOOL_ROUND30.md` | this file | not embeddable (a file cannot contain its own md5 and stay true); the value is in the lane reply and in the round-30 log |

The tool hash above was re-checked after the last edit to the tool: `md5sum
scripts/gate_round30.py` → `1bef5151dde4716c552a804e732f8230`, 2 477 lines, and
`python3 scripts/gate_round30.py --selftest` exits 0 on that exact file.

Untouched (archive, verified by `md5sum` before and after):
`scripts/gate_round29.py` = `05ddac1967dbf6a85d95afeef9dc5c8b`,
`research/GATE_TOOL_ROUND29.md` = `e03da50a551bfcde55efe7146f6b1c49`.
`git status` reports **no modified tracked file**; the only new paths from this lane are the two
files above. `SingleBlackEarly` / `SingleBlackFull` were not opened, `lake build` was not run,
no network call was made, and the only spawned processes are the `lean` invocations inside
`gate_one` (AST audit: `sanctioned=1 outside=0`).
