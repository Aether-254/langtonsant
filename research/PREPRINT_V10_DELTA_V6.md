# Preprint v10 — delta v6 (against canonical Audit **v2.4**)

**Status: DRAFT. Nothing is published.** No preprint has been posted, no tag cut, no release made, no
Zenodo deposit, no PDF built. No venue, no priority claim. This file is the paper-ready statement of
what changed **after 21:00 on 2026-12-09**, written against the canonical aggregate
**v2.4 = `343` modules / `224,231` lines / `9,121` theorems / `2,060` axiom-free**, which **remains
canonical** and is unchanged by anything in this file.

**Supersedes.** This file **supersedes `research/PREPRINT_V10_DELTA_V5.md`** and, through it,
V4/V3/V2/DRAFT. (V5 is a moving target: it was 622 lines when first read for this delta at 22:20
+08:00 and 601 lines at 22:26, edited by another lane. The two sentences corrected below are quoted
**verbatim**, so the supersession is pinned to text, not to a line number.)
**Two V5 statements are corrected here, and only two:**

1. **V5 §0 item 10, §9.4 bullet 3 and §14** said *"14 proved = 13 standard + 1 resource-classed"* and
   called the `(7t−1, 6t−1)`, `q = 5` object a **candidate** 15th family at 13 of 54 classes. Both are
   **superseded**: the `q = 5` object is **proved** and the count is **15 proved = 14 standard +
   1 resource-classed** (§1.3, §2).
2. **V5 §10.4's "ungated sources in the frontier" observation** about
   `scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean` is **resolved for that file**: the
   frontier bytes were re-gated at 22:16 and **passed** `-M1536` (§1.1). The observation stands for
   `CaseI83Fam14StepClosures.lean`, which is **not** part of this update.

Everything else in V5 is carried forward unchanged in substance and is **not restated** here.

**Write discipline.** Only this file was written. No `.lean` file was edited, no `lean`/`lake build`/
`pdflatex` was run, nothing was moved or deleted, and `CAMPAIGN_STATE.md`, `ROUND21_MANIFEST.md`, the
gate logs and the quarantine directory were **read only**. Every figure below is either (a) measured
here with `wc -l` / `sha256sum` / `grep -c` on a named absolute path, (b) quoted from a **gate-log**
record, or (c) marked **UNVERIFIED**. Numbers that V5 already established are cited to V5's section,
not re-derived.

---

## 0. Source key — every key resolves to an absolute path

| key | absolute path | what it is |
| :--- | :--- | :--- |
| `[C]` | `/root/langtonsant/research/CAMPAIGN_STATE.md` | campaign log, cited by **section marker** (§EB, §EC, …), never by line number |
| `[F82]` | `/root/langtonsant/scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean` | the **passing** 22:15 bytes (3,574 lines) |
| `[G22]` | `/root/langtonsant/research/gate-logs-2026-12-09-round21/CaseI82.final.log` | the gate log of the passing bytes |
| `[Q]` | `/root/langtonsant/quarantine-2026-12-09/CaseI82Fam14ClosureCaseSplit.FAILED_MEMCAP.lean` and its colocated `.log` | the **failing** 20:56 bytes |
| `[QR]` | `/root/langtonsant/quarantine-2026-12-09/CaseI82_83_FAM14_QUARANTINE_REASON.txt` | the quarantine reason record |
| `[R21]` | `/root/langtonsant/research/ROUND21_MANIFEST.md` | round-21 reproducibility manifest (226 lines) |
| `[S21]` | `/root/langtonsant/scripts/reproduce_round21.sh` | the reproduction driver |
| `[T21]` | `/root/langtonsant/research/gate-logs-REPRO/summary.tsv` | the persisted 7-module tally |
| `[M1875]` | `/root/langtonsant/research/gate-logs-2026-12-09-round21/CaseI80Fam14Cases.M1875.log` | the persisted Class-B log for family 14 |
| `[M70]` | `/root/langtonsant/scratch-codex/persist-d/CaseI70NineFamilyMaster.lean` | families 1–9 definitions |
| `[M74]` | `/root/langtonsant/scratch-codex/persist-d/CaseI74TwelveFamilyMaster.lean` | families 10–12 definitions |
| `[M78]` | `/root/langtonsant/scratch-codex/persist-d/CaseI78ThirteenthFamilyExcess.lean` | family 13 |
| `[M80]` | `/root/langtonsant/scratch-codex/persist-d/CaseI80Fam14Cases.lean` | family 14 |
| `[BP141]` | `/root/langtonsant/scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean` | the `w208` certificate |
| `[W]` | `/root/langtonsant/scratch-codex/persist-bprime/bp141_slack_census_wide.py` | the wide slack census |
| `[D]` | `/root/langtonsant/research/daytona-2026-12-08/` | Daytona archive (`SUMMARY.md`, `sat-logs/`) |

Scope words are used exactly as in V5: **finite-window**, **abstract tier**, **word tier**.
Two new in v6: **class coverage** = a `∀`-statement over the disjuncts of a named predicate, not a
classification of all reachable states; **Class-B** = verified only at `-M1875`, never a `-M1536`
frontier member.

---

## 1. What changed since v5

### 1.1 ★ The rewritten `CaseI82Fam14ClosureCaseSplit` **passes `-M1536`**, and the `q = 5` family is closed

**The gate record**, verbatim from the last line of
`/root/langtonsant/research/gate-logs-2026-12-09-round21/CaseI82.final.log` `[G22]`:

```
=== LEAD FINAL GATE CaseI82Fam14ClosureCaseSplit (v2, Lead axiom audit) ===
EXIT=0 wall=72s mem_err=0 errors=0 sorryAx=0 axiomfree=4
```

The same log carries **12 emitted `#print axioms` results** — 6 × `[propext, Classical.choice,
Quot.sound]`, 2 × `[propext, Quot.sound]`, and **4 × "does not depend on any axioms"**:

| axiom-free target | line of its `#print` in `[F82]` |
| :--- | ---: |
| `LangtonsAnt.CaseI82.witness_root_4` | 3568 |
| `LangtonsAnt.CaseI82.witness_root_5` | 3569 |
| `LangtonsAnt.CaseI82.m82` | 3570 |
| `LangtonsAnt.CaseI82.cap82` | 3571 |

These counts are **measured here** (`grep -cE '^[[:space:]]*#print axioms' [F82]` = **12**;
`grep -c 'does not depend on any axioms' [G22]` = **4**) and agree with `[C] §EB`.

**The bytes that passed** — measured here while writing this file, all by `wc -lc`, `sha256sum`,
`ls --time-style=full-iso`:

| fact | value |
| :--- | :--- |
| source path | `/root/langtonsant/scratch-codex/persist-d/CaseI82Fam14ClosureCaseSplit.lean` |
| lines | **3,574** |
| bytes | **218,204** |
| mtime | **2026-12-09 22:15:15 +08:00** |
| SHA-256 | **`6f2f1341b40caaabc5a65ddfc5e52ae06c4b4bbc09c95a25caba7b2a2f8cce74`** |
| `.olean` | **8,214,416 B**, mtime **22:16:27** |
| gate log | **1,167 B**, 14 lines, mtime **22:16:27** |

**Two same-named artefacts coexist, with opposite verdicts. Cite mtime or SHA, never the name.**

| version | where | lines / bytes | SHA-256 | verdict |
| :--- | :--- | :--- | :--- | :--- |
| **20:56 (quarantined)** | `/root/langtonsant/quarantine-2026-12-09/CaseI82Fam14ClosureCaseSplit.FAILED_MEMCAP.lean` | **3,479 / 268,064** (mtime 20:56:40) | **`8b3711b4a827a33d2e88ff8f38c236302e2a67f6a97f4b426bf069a9cc9fcca0`** | `EXIT=1`, 39 s, **81 × excessive memory** `[QR; C §DQ]`; **0 `#print axioms`** |
| **22:15 (passing)** | `[F82]` | **3,574 / 218,204** | **`6f2f1341…cce74`** | `EXIT=0`, 72 s, `sorryAx`=0, 12 targets `[G22]` |
| 22:07 (intermediate) | **no longer on disk** (overwritten at 22:15) | 3,548 / 216,814 per `[C] §EB` | — | `EXIT=0`, 72 s, `-M1536`, per `[C] §EB` |

Three byte-histories are now attached to one name (272,106 B at the 20:43 gate record; 268,064 B on
disk at 20:56; 218,204 B at 22:15). The first two are the **same failing artefact** seen before and
after an unrecorded rewrite; the third is the **passing** one. V5 §10.4's third count (218,204 B,
"ungated") is **this** artefact, and it is now gated.

**What it proves** — `[F82]` line 3507, `caseI82_fam14_full_linear_excess`:

```
{t : Int} {P : Nat} {w : Nat → Bool}
  (ht : 4 ≤ t) (h : ConsistentWord P w) (hdrift : wordDrift P w = (6*t-1, -(7*t-1)))
  {M : Int} (hMex : ∃ i, i < P ∧ lvl (7*t-1) (6*t-1) (wordPos w i) = M)
            (hmaxP : ∀ j, j < P → lvl … (wordPos w j) ≤ M)
  {H : Int} (hH : ∀ m, M - H ≤ lvl … (wordPos (repeatWord P w) m)) :
    19 * t - 4 + 2 * ((t - 1) / 2) ≤ H
```

with `a82 t = 7t − 1`, `b82 t = 6t − 1` (`[F82]`, §1), i.e. **`a + 2b + E(t) ≤ H` with
`E(t) = 2⌊(t−1)/2⌋ − 1`**, the sharp linear excess law for the `q = 5` family.

**Why 56/56 is kernel-enforced and not a numeral.** The header's table (`[F82]` lines 40–45) is
13 east + 15 north + 13 west + 15 south = **56**; measured here, `grep -c 'theorem fam14_case_'`
gives **56** and the per-heading counts give **13 / 15 / 13 / 15**. Coverage is not asserted by a
`def … : Nat := 56` (contrast `CaseI83`, V5 §10.2): `phi82_step` (`[F82]`:3261) `rcases`es the
heading and then `rcases`es **every disjunct of `pred82`** (`[F82]`:275) with **no catch-all branch**,
dispatching each to a named `fam14_case_*` lemma; `caseI82_class_covers` (`[F82]`:3498) is literally
`(phi82_step ht hs hleg).1`. A missing disjunct would fail to compile. `no_drift_of_depth_cap82`
(`[F82]`:3401) then propagates `pred82` along the **actual** trace by induction on `n` from the
top-layer east state (base case proved inline from `k82_r3`), so coverage is proved for the trace, not
sampled.

**The reported root cause of the earlier failure** `[C] §EB`: 5 of the failing `omega` goals needed
`m82 t` **even** — `obtain ⟨ze, hme⟩ := m82_even (t := t)` in every case body — a two-line fix, not a
redesign. Treat this as the campaign's own attribution, not an independently verified post-mortem.

**Citation traps, both real:**

- `/root/langtonsant/research/gate-logs-2026-12-09-round22/CaseI82Fam14ClosureCaseSplit.lean.log` is
  **0 bytes** (mtime 22:20:29). A reader who greps "round22" finds an empty log and may conclude no
  gate ran. The **real** log is `[G22]`, in the **round21** directory.
- `[G22]` records **no command line and no source hash**. Its binding to `[F82]` is by **mtime**
  (source 22:15:15 < log/`.olean` 22:16:27) and by the **12 target names appearing verbatim** in both
  the log and the source (`[F82]` lines 3563–3574). **UNVERIFIED:** which binary path
  (`/usr/local/bin/lean` vs the unwrapped `/root/lean-4.36.0-linux/bin/lean`) produced `[G22]`; the
  log does not say, and `[C] §EB` states only that the Lead ran it.

### 1.2 Correction inside the file: the label block, not just the ledger

`[F82]` now opens with a `*** LABEL CORRECTION ***` block (lines 8–18) stating that its object
`(7t−1, 6t−1)` is the **fifteenth** Case I family, that the ladder rule is
`(a,b) = (c·t−1, (c−1)·t−1)` with `c = n − 8`, that the genuine 14th is `(6t−1, 5t−1)`, and that the
identifier `Fam14` is retained **only** because renaming would break imports. V5 §9's hazard is
therefore closed **inside the file that could mislead a reader**, not only in the campaign log.

### 1.3 The family ledger changes from 14 to **15**

V5's count `14 proved = 13 standard + 1 resource-classed` was correct when written and is now
superseded. The `q = 5` object moved from **"candidate 15th, 13/54 classes"** to **"15th, proved at
`-M1536`"**, so:

> **15 proved = 14 standard + 1 resource-classed (`-M1875` only).**

`CaseI81Fam14PotentialClosure` (20:01) and `CaseI82Fam14EastBandClosure` (13 of 54 east classes) are
now **superseded partials** of the same 15th family — kept on disk as the declared-partial trail, not
as the theorem (the east-band module closed **13 of the 54 classes**, V5 §8.3). The full ledger is §2.

### 1.4 The reproducibility appendix now exists as an artefact

`[R21]` (226 lines) + `[S21]` + `[T21]` make the round-21 gate replayable from a clean shell with one
command, with the seven module hashes pinned. §3 is the paper-ready digest. Two findings recorded in
`[R21]` §2 bear directly on how numbers in this repository may be counted (§3.3).

### 1.5 `BP141.w208` — **no change**, only a re-pinned cross-reference

V5 §5.6 already carries the off-midpoint result and V5 §11 already carries the census. v6 adds
**nothing** to either and repeats neither argument. The two are consistent on one number:

| statement | source |
| :--- | :--- |
| `∃ m P (w : Nat → Bool), EvenOffMidpointWordRealised m P w ∧ tailVoltageSlack m P w = 2` | `[BP141]`:183 (`even_offmid_min_two_realised_by_word`), witness `w208` at `[BP141]`:76, `P = 208`, `m = 4`, `k = 6`, `N = 50`, `v_N = 6`, `slack = 2` |
| `m ≤ 1024`, `k = 1..12`, `N = 2..26`: **2,780,160** systems, **0** counterexamples to `2 ≤ slack` off the midpoint, `min slack = 2` at every rung | `[W]`:16, `:41`, `:571`; `[C] §DZ` |

Both say the off-midpoint minimum is **exactly `2`**; one says it is **attained by a word**, the other
says it is **never violated** on the enumerated domain. They are independent lanes agreeing on a
number — which is corroboration, **not** a proof (§4 item 1, §5(c)).

---

## 2. Family ledger v6 — 15 rows

q is the quotient label carried in each module's own header; the ladder rule is
`(a,b) = (c·t−1, (c−1)·t−1)`, `c = n − 8`, `q = c − 2` (`[F82]` lines 8–18, `[C] §DX`). Gate class is
quoted from `[C] §EC` for rows 1–15 and, for rows 14–15, from the persisted logs named in the last
column.

| # | `(a,b)` | param | q | proof module (absolute path under `/root/langtonsant/scratch-codex/persist-d/`) | gate class | evidence |
| --: | :--- | :--- | --: | :--- | :--- | :--- |
| 1 | `(2b−1, b)` | `b ≥ 4` | 1 | `CaseI53FullLinearExcess` (via `[M70]`:76–78) | standard | `[M70]` `abbrev Fam1` |
| 2 | `(3t−1, 2t−1)` | `t ≥ 4` | 1 | `CaseI57RLastLinearExcess` (via `[M70]`:80–82) | standard | `[M70]` `abbrev Fam2` |
| 3 | `(5k+2, 3k+1)` | `k ≥ 2` | 1 | `CaseI58MidResidueExcess` (via `[M70]`:85–87) | standard | `[M70]` `abbrev Fam3` |
| 4 | `(3t+1, 2t+1)` | `t ≥ 4` | 2 | `CaseI60FourthFamilyExcess` (via `[M70]`:91–93) | standard | `[M70]` `abbrev Fam4` |
| 5 | `(2t+2, t+2)` | `t ≥ 7` | 1 | `CaseI61FifthFamilyExcess` (via `[M70]`:97–100) | standard | `[M70]` `abbrev Fam5` |
| 6 | `(5k+3, 3k+2)` | `k ≥ 2` | 1 | `CaseI64SixthFamilyExcess` (via `[M70]`:102–105) | standard | `[M70]` `abbrev Fam6` |
| 7 | `(4t+1, 3t+1)` | `t ≥ 4` | 3 | `CaseI65SeventhFamilyExcess` (via `[M70]`:107–110) | standard | `[M70]` `abbrev Fam7` |
| 8 | `(4t−1, 3t−1)` | `t ≥ 4` | 3 | `CaseI67EighthFamilyExcess` (via `[M70]`:112–115) | standard | `[M70]` `abbrev Fam8` |
| 9 | `(5t+1, 4t+1)` | `t ≥ 4` | 4 | `CaseI69NinthFamilyExcess` (via `[M70]`:117) | standard | `[M70]` `abbrev Fam9` |
| 10 | `(6t+1, 5t+1)` | `t ≥ 4` | 5 | `CaseI71TenthFamilyExcess` | standard | `[M74]`:18; `family10_beyond_a2b_one` at `CaseI71…:2158` |
| 11 | `(7t+1, 6t+1)` | `t ≥ 4` | 6 | `CaseI72EleventhFamilyExcess` | standard | `[M74]`:19; `family11_beyond_a2b_one` at `CaseI72…:2455` |
| 12 | `(8t+1, 7t+1)` | `t ≥ 4` | 7 | `CaseI73TwelfthFamilyExcess` | standard | `[M74]`:20; `family12_beyond_a2b_one` at `CaseI73…:2966` |
| 13 | `(5t−1, 4t−1)` | `t ≥ 4` | 3 | `CaseI78ThirteenthFamilyExcess` | standard | `[M78]`:7 header, `def Fam13` at 1574 |
| **14** | **`(6t−1, 5t−1)`** | `t ≥ 4` | **4** | **`CaseI80Fam14Prefix` + `CaseI80Fam14Cases`** | **Class-B, `-M1875` only** | `[M80]`:2778 `def Fam14`; `[M1875]` `EXIT=0 wall=112s`, 36 targets, `sorryAx=0`, axiom-free 5 |
| **15** | **`(7t−1, 6t−1)`** | `t ≥ 4` | **5** | **`CaseI82Fam14ClosureCaseSplit`** | **standard, `-M1536`** (peak ≈1.51 GiB) | `[F82]`:3507 `caseI82_fam14_full_linear_excess`; 22:15 bytes, SHA `6f2f1341…cce74`; gate `[G22]` |

**Tally: 15 proved = 14 standard + 1 Class-B.** Sentences in rounds 19–20 saying
"14 = 13 standard + 1 resource-classed" were correct then and are superseded now. The 15th family is
**not** in the canonical aggregate (§5(d)); it is a round-21+ frontier result.

---

## 3. Reproducibility appendix

### 3.1 The seven-module hard gate, replayable

`[S21]` replays exactly what the Lead did, in the same order, through the same **2-slot `flock`
wrapper** `/usr/local/bin/lean` (the real binary `/root/lean-4.36.0-linux/bin/lean` is refused, so the
memory gate cannot be bypassed). It sets a **seven-entry `LEAN_PATH`** (`.lake/build/lib/lean`,
`audit-v21/build`, `persist-a-width`, `persist-b`, `persist-bprime`, `persist-c`, `persist-d`),
writes only into **`/root/langtonsant/research/gate-logs-REPRO/`** (`<Module>.olean.log`,
`olean/<Module>.olean`, `summary.tsv`), and never overwrites an in-tree `.olean` (`-o` is redirected).

**Hard guards** (exit **97**): `SingleBlackEarly`/`SingleBlackFull` named, any argument containing
`lake`, or an unknown argument. **Environment guards** (exit **98**): a missing `LEAN_PATH` entry, a
missing `LangtonsAnt.olean`, or `/usr/local/bin/lean` resolving into `/root/lean-*/bin/lean`.

**Five pass criteria per module** (`[R21]` §1): compile exits `0`; `grep -c sorryAx` = 0;
`grep -c Lean.ofReduceBool` = 0; `grep -c 'excessive memory'` = 0; `grep -c error` = 0.

### 3.2 The seven modules, with hashes re-verified here

All seven hashes below were **re-computed by me** with `sha256sum` on 2026-12-09 after 22:20 (+08:00)
and are **identical** to `[R21]` §2 and `[T21]`; `wc -lc` likewise reproduces every line/byte figure.
Counts are `#print axioms` **commands in command position**, not textual occurrences (`[R21]` §2).

| # | module | absolute path | lines | SHA-256 | prints | ax-free | verdict |
| --: | :--- | :--- | --: | :--- | --: | --: | :--- |
| 1 | `Round132RankWindowThreeGate` | `/root/langtonsant/scratch-codex/persist-c/Round132RankWindowThreeGate.lean` | 290 | `9538a9f32b293e757a69fcf21723ff58e60e9caa10d4928c69191c62d673358f` | 24 | 14 | PASS |
| 2 | `BP141EvenAttainmentWordProbe` | `/root/langtonsant/scratch-codex/persist-bprime/BP141EvenAttainmentWordProbe.lean` | 267 | `6321ce43cae4b0be942a147c5703b7b39099294fef77fa749e304a97823250aa` | 10 | 1 | PASS |
| 3 | `S81LayerTablePeriodLowerBound` | `/root/langtonsant/scratch-codex/persist-b/S81LayerTablePeriodLowerBound.lean` | 307 | `d067f105163a2f8e42b256a70241a130840a658c7c8f51dc68f03cd5f51e2873` | 10 | 1 | PASS |
| 4 | `A288WidthTenObstructionStructure` | `/root/langtonsant/scratch-codex/persist-a-width/A288WidthTenObstructionStructure.lean` | 342 | `6881a8e09d6fe337b37448b081e08abc1c798e4fa0f2a0e696686eb695eac5aa` | 12 | 1 | PASS |
| 5 | `B141PortVoltageLowerBoundMaster` | `/root/langtonsant/scratch-codex/persist-bprime/B141PortVoltageLowerBoundMaster.lean` | 356 | `fcc5dfc6aeba3766ed9555f8cacec0be5bf4cd6f841e4713099ed12a2ef48b03` | 13 | 1 | PASS |
| 6 | `CaseI82Fam14EastBandClosure` | `/root/langtonsant/scratch-codex/persist-d/CaseI82Fam14EastBandClosure.lean` | 929 | `0bc2050222d28b47ce5510517e558cebd88e79d5f02a6c182abcd51622fa9c22` | 8 | 2 | PASS |
| 7 | `Structural98UpperR9BandClassification` | `/root/langtonsant/scratch-codex/persist-d/Structural98UpperR9BandClassification.lean` | 353 | `3b25f0d55c17f125e88c9c3c7fd6e6a655646003f77a1623ca7296ff30dabf04` | 19 | 7 | PASS |
| | **totals** | | **2,844** | | **96** | **27** | **7/7** |

`[T21]` header records `generated=2026-12-09T14:17:19Z`, i.e. **22:17:19 +08:00** on this host
(`date` reports `CST`, UTC+08:00) — three minutes after the `CaseI82` closure gate, consistent with
`[C] §EA`'s "7 modules, 0 `sorryAx`" round-21 close. The sums **2,844 lines / 96 targets / 27
axiom-free** are my own arithmetic over the table and agree with `[R21]` §2.

**What the 7/7 asserts.** For each module: kernel-checked compilation at `-M1536` with
`-DwarningAsError=true`; none of the four forbidden tokens in the log; and a **fully printed axiom
base** for the targets each module declared, every printed set a subset of
`{propext, Classical.choice, Quot.sound}`. "Axiom-free" = printed **no** axioms (27 of 96), **not**
"proved without the standard classical base" (`[R21]` §3).

### 3.3 Two counting findings that must travel with any re-use of these numbers

**(F1) A naive `grep '#print axioms'` over-counts.** The driver counts **command position**
(`^\s*#print axioms`); prose mentions inside headers inflate a textual count. Measured here:

| module | textual `grep -c` | command position | delta |
| :--- | --: | --: | --: |
| `Round132RankWindowThreeGate` | 25 | **24** | +1 (prose at `[M Round132]`:37) |
| `BP141EvenAttainmentWordProbe` | 11 | **10** | +1 |
| `B141PortVoltageLowerBoundMaster` | 14 | **13** | +1 |

This is why `[C] §DW`'s printed counts differ from the gate logs by exactly one for those three
modules. **Quote emitted lines, or command-position counts, never a raw text grep.**

**(F2) Wall time is a measurement, not a module property.** The seven compiles queue on the 2-slot
`flock` gate alongside other lanes, so timings move by tens of seconds: `BP141` measured **41 s**
(round-21 Lead), **47 s** and **62 s** (two reproduction runs); `Structural98` measured **2 s, 26 s,
1 s**. Nothing in the gate depends on wall time (`[R21]` §2). **Do not** cite "× s" as a property of a
module, and do not compare timings across rounds as if they were controlled.

`[R21]` records the brief's claim of **three reproduction runs at `TALLY: 7 PASS / 0 FAIL`**. The
**persisted** evidence is: one tally (`[T21]`, `generated 2026-12-09T14:17:19Z`, 7 PASS rows), one set
of seven logs, and `[R21]` §2's note that already tabulates three `BP141` measurements. The per-run
tallies of the two earlier runs are **not** on disk — see §6 item 1.

### 3.4 What this appendix does **not** cover

- **Not** the `CaseI82` `q = 5` closure of §1.1, which is **not one of the seven** and is **not**
  reproduced by `[S21]` (`[R21]`, "What a reader must NOT conclude" (b)).
- **Not** `SingleBlackEarly` / `SingleBlackFull` (refused: 1–2 GiB each; use
  `scripts/build_cells.py`).
- **Not** the quarantined twins `CaseI82…FAILED_MEMCAP.lean` / `CaseI83…FAILED_MEMCAP.lean`.
- **Not** the canonical aggregate: the seven are **outside** the v2.4 snapshot
  (`scratch-codex/audit-v24/`), and `2,844 / 96` must never be folded into
  `343 / 224,231 / 9,121 / 2,060`.
- `error = 0` is a **log grep on a compile**, not a coverage audit: it does not establish that every
  public theorem of each module has a `#print axioms` target.

---

## 4. What is still open

1. **The midpoint class, `slack = 0`.** `EvenMidpointWordOpen : Prop := ∃ m P w, EvenMidpointWordRealised m P w`
   is **neither proved nor refuted**. Both standard instances are proved *not* midpoint words
   (`w104_not_midpoint`: `v_N = 3 ≠ 4`; `w208_not_midpoint`: `v_N = 6 ≠ 8`), the abstract tier **is**
   realised (`even_midpoint_abstract_realised`, axiom-free), and `even_midpoint_open_or_refuted`
   (`[BP141]`:249) is **only `Classical.em`** — bookkeeping with no content. Evidence: `[BP141]`,
   V5 §5.6.
2. **Span-6 emptiness.** Whether a span-6 `ResidualGapThree` word exists is **open**, and by
   `BP140`'s own verdict it *is* the midpoint question at `m = 2` (V5 §6). Best current evidence is
   **envelope-bounded absence, explicitly not a theorem**: 307,965 surviving candidates with 0
   `ConsistentWord`s found (`bp141_span_six_m_small_probe.py`, V5 §6), and the 104 rotations of the
   standard highway have spans `{9,10,11,13}` — never 6.
3. **Front A at `n ≥ 194`: neither realised nor `¬∃`.** The tower's last recorded rungs are `n = 188`
   and `n = 192` **realised**, `n = 190` a genuine `¬∃`-over-all-blocks obstruction
   (`no_spinCompatible_ninetyFive`, `A287…`, V5 §7.1); `n = 8` realised and `n = 10` a
   16-conjunct shape lemma (`A288…`). **No module for `n = 194` (`M = 97`) exists** in
   `/root/langtonsant/scratch-codex/persist-a-width/` (directory listing: last width modules are
   `A286…`, `A287…`, `A288…`), and the `A239` odd-half-width parity-cut theorem that closed `M = 95`
   is **not instantiated at `M = 97`**. So for `n = 194` the repository has **no** theorem in either
   direction — not "presumably obstructed". See §6 item 4.
4. **Front D, the 16th family.** By the ladder rule, `n = 16 → c = 8 → (8t−1, 7t−1)`, `q = 6`.
   **No such module is on disk** in `/root/langtonsant/scratch-codex/persist-d/` at write time, and
   its status is **open**: `[C] §EC` states a `q = 6` lane was dispatched "via the now-proven
   successor-table recipe", but a dispatch is not a theorem and no artefact, log or `.olean` for it
   exists here. Ladder-derived, not an established claim.
5. **Daytona: the CaDiCaL version is missing.** **2 of 6** `s UNSATISFIABLE` verdicts (`P = 64`,
   `P = 74`) rest on a solver identified **only by name**. `P64_cadical.out` and `P74_cadical.out` are
   **16 B, one line each** in `/root/langtonsant/research/daytona-2026-12-08/sat-logs/` — no banner,
   no version, no timing, so `grep -ic version` = 0 and no re-attempt is possible from here. `[D]`
   `SUMMARY.md` now states this explicitly. The box-relative UNSAT rows have **no retained
   LRAT/LPR** object, so all six are `\SAT`-grade.
6. **Mutual disjointness of the `q = 4` and `q = 5` objects is probe-level only.** No kernel lemma in
   the repository asserts `¬ (Fam14_(6,5) a b ∧ Fam14_(7,6) a b)`; `pairwise_disjoint_with_13`
   covers `Fam1…Fam13` and stops (V5 §9.4; `[C] §EC` records a disjointness lane as *dispatched*, not
   delivered). The arithmetic is a two-line `omega`, but it is **not written down**.
7. **Family 14 remains Class-B.** `CaseI80Fam14Cases` is verified at **`-M1875`** (`[M1875]`:
   `EXIT=0`, 112 s, 36 targets, 0 `sorryAx`, 5 axiom-free), **not** at `-M1536`, and must never be
   counted as a normal `-M1536` frontier member (V5 §10.3).
8. **`Structural91`/`92`/`94` audit status** is still unresolved: each has a pre-snapshot `.olean`
   (18:51–18:58) yet none is among v2.4's 26 new modules (V5 §8.1). No standalone theorem is quoted
   from them.

---

## 5. What a reader must NOT conclude

**(a) Do not cite `CaseI82Fam14ClosureCaseSplit` by name.** Two artefacts with opposite verdicts
share it: the **20:56 quarantined** bytes (3,479 lines, 268,064 B, SHA `8b3711b4…`, `EXIT=1`, 81
memory errors, 0 `#print axioms`) and the **22:15 passing** bytes (3,574 lines, 218,204 B,
SHA `6f2f1341…`, `EXIT=0`, 12 targets). A name-based citation is meaningless here, and the round22
directory contains a **0-byte log** that is not a gate record. Cite **mtime + SHA + log path**.

**(b) Do not conclude the `q = 5` closure is a statement about the ant, or about all words.** It is a
**word-tier depth bound**: `ConsistentWord`, an explicit drift `(6t−1, −(7t−1))`, a top-phase
attainment hypothesis, a maximality hypothesis, and a period-displacement hypothesis `hH`
(`[F82]`:3507–3520). The 56/56 count is **class coverage of the predicate `pred82`** propagated along
that trace — it is not a classification of the ant's reachable states on any board, and it is not a
universal highway/escape/periodicity statement.

**(c) Do not conclude the Front B′ midpoint question, or span-6, moved.** `w208` attains the
**off-midpoint** `slack = 2`; `slack = 0` remains open, `even_midpoint_open_or_refuted` is
`Classical.em`, and the census's 0 counterexamples over `m ≤ 1024` is **numerical evidence**, not a
kernel statement. The 15th family's excess law is a *Front D ladder* result and says nothing about
either.

**(d) Do not fold the new artefact into the canonical aggregate.** `3,574` lines, `12` axiom targets,
`8,214,416 B` of `.olean`, and the 2,844 / 96 round-21 totals all sit **outside**
`v2.4 = 343 / 224,231 / 9,121 / 2,060`. That aggregate is unchanged and remains the only quotable
total.

**(e) Do not print "15 proved" without its split.** It is **14 standard + 1 Class-B (`-M1875` only)**,
and the Class-B member is one family proved across **two** modules
(`CaseI80Fam14Prefix` + `CaseI80Fam14Cases`). Nor may "15" be read as "15 in v2.4", or as
"the 15th family was always part of the count".

**(f) Do not equate a `#print axioms` text grep with emitted results, and do not quote wall time as a
module property.** Both defects are reproducible on the round-21 seven (§3.3): naive counts are
`25/11/14` against `24/10/13` actually emitted, and `BP141`'s wall time is `41/47/62 s` across three
runs of the same bytes.

**(g) Do not conclude that a passing gate makes a module audited.** `error = 0` is a log grep; coverage
of `#print axioms` targets is the v2.4 audit's job, and all seven modules are **outside** that
snapshot. A 3,500-line "verified" module that ships **0** axiom targets is un-auditable — which is
exactly what the 20:56 `CaseI82` bytes did before the Lead added 12 targets (`[C] §EB`).

---

## 6. Explicit UNVERIFIED list — do not quote these as established

1. **"Three reproduction runs, each 7 PASS / 0 FAIL."** Only **one** tally is persisted
   (`[T21]`, `generated 2026-12-09T14:17:19Z`, 7 PASS rows), plus one log set and `[R21]` §2's three
   `BP141` timings. The other two runs' tallies/verdicts are **not on disk**. `[R21]` itself states a
   single verdict line.
2. **The 22:07 intermediate bytes (3,548 lines / 216,814 B).** They were overwritten at 22:15 and are
   **not on disk**; their gate numbers (`EXIT=0`, 72 s) survive only as prose in `[C] §EB`. Since
   `[G22]` carries no hash, the binding of the 72 s record to the 22:15 bytes rests on **mtime order
   plus the 12 target names**, not on a byte-level match.
3. **`[C] §EB`'s class distribution `10 E / 10 N / 11 S / 10 W`** (sum 41) **does not reproduce**
   against `[F82]`: the file's header (lines 40–45) and my `grep -c 'theorem fam14_case_'` both give
   **13 / 15 / 13 / 15 = 56**. The file's own numbers are used in §1.1; the provenance of the
   10/10/11/10 figure is **UNVERIFIED** (it may count a different class naming or a subset).
4. **Front A at `n ≥ 194`.** I inspected `/root/langtonsant/scratch-codex/persist-a-width/` and `[C]`
   only. A module for `n = 194` outside those could not be ruled out; and the claim that the `A239`
   parity cut *would* close `M = 97` is an **inference**, not a cited theorem.
5. **The 16th family's existence as work in progress.** `[C] §EC` records the dispatch; nothing on disk
   (`ls` of `persist-d/` at write time) evidences a source, log or `.olean`. A lane may have written
   after this file.
6. **Which `lean` binary produced `[G22]`.** The log has no `cmd:` line; `[C] §EB` says "Lead gate"
   and `[F82]`'s header prescribes `/usr/local/bin/lean`, but the log itself does not record it.
7. **Daytona host CPU/RAM, GPU-penalty magnitude, per-pair `T_entry` median, `queued_P = 29`, and the
   cause of the 8 no-verdict SAT jobs** — carried unchanged from V5 §13.3 items 1–6. Nothing in v6
   depends on them.
8. **Authorship / round attribution of the 22:15 rewrite** of `[F82]`, and the unrecorded rewrite
   between the 20:43 gate record and the 20:56 quarantine move (V5 §10.2). Recorded, not resolved.

---

*End of delta v6. Nothing is published.*
