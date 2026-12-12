# Preprint v10 — delta v9 (against canonical Audit **v2.4**; builds on delta v8)

**Status: DELTA DRAFT — this is not a release.** No preprint posted, no tag cut, no GitHub Release, no Zenodo deposit, no PDF built, no venue chosen, no priority claim staked. **Nothing here has been submitted or archived anywhere**, in any form, by anyone. No publishing API, no `zenodo`, no `gh`, no `git push` was invoked by this lane.

**Additive to v8, not a replacement.** `research/PREPRINT_V10_DELTA_V8.md` stays operative for `[S87]`/`[S88]`/`[S89]`/`[B147]`/`[A292]`/`[R135]`/`[CI90]` and for its seven scope corrections (§10 there). V9 adds six sections (§2–§7, one per round-26/27 module) plus a family-scope section (§8), a **failed-artifact** section (§9), a corrections list (§11) and a referee-hazard section (§13), and **retracts nothing of V8's except the items enumerated in §11**. The canonical aggregate **v2.4 = `343` modules / `224,231` lines / `9,121` theorems / `2,060` axiom-free** is **unchanged, canonical, untouched**: none of the six gated modules appears in `scratch-codex/audit-v24/`, so none is in the v2.4 count.

**Scope tags — identical to V8's, unchanged.**

| tag | meaning | established by |
| :--- | :--- | :--- |
| **[K]** | kernel theorem | `EXIT=0` + that theorem's `#print axioms` line in a gate record |
| **[K0]** | kernel theorem, **axiom-free** (`does not depend on any axioms`) | same |
| **[KD]** | kernel theorem whose *content* is a finite `decide` (closed numerals / a literal list) | same |
| **[O]** | **open** `def … : Prop`; no proof exists | it is a `def`, never a `theorem` |
| **[E]** | external computation (Python/BFS), **outside the kernel** | a report, not a theorem |
| **[P]** | port-system / abstract-integer tier, **not a `Nat → Bool` word** | a `PortSystem` record or a bare `Nat → Nat` potential |
| **[F]** | **failed artifact** — a gate that did **not** pass | `EXIT≠0`, or `printed/total` shortfall, or no gate record at all |

**No new mathematics of mine.** Every claim restates a named declaration (file + line), a named gate record, or a named report. The only arithmetic is counting: literal-list lengths (§2.2), `#print axioms` commands (§0.2), the `71×24+23` chunk split (§2.2). Each is reproducible by the command in its footnote.

**Write discipline.** Only two files created: this one and `research/ROUND27_DAYTONA_DIGEST.md`. **No `.lean` file was written, edited, reformatted or compiled**; **no `lean`, `lake`, `lake build`, `pdflatex` was run**; `SingleBlackEarly`/`SingleBlackFull` were not named. Only `ls`, `wc`, `stat`, `md5sum`, `grep`, `sed`, `awk`, `find` and `sort` were used. **Snapshot: `2026-12-10 02:58 +08:00`.** Other lanes were writing while this was written; where a file moves under the delta, §9.3 records every revision I saw rather than a single reading.

---

## 0. Source key — every key resolves to an absolute path

### 0.1 The six round-26/27 gated modules, plus one failure

| key | absolute path | lines / bytes | md5 (measured here) | gate |
| :--- | :--- | ---: | :--- | :-: |
| `[S90]` | `/root/langtonsant/scratch-codex/persist-b/S90PrunedEnvelopeKernelSlice.lean` | 2,810 / 66,537 | `d59b84bfe79d335cf0597abfd8a56373` | **`EXIT=0`** |
| `[S91]` | `/root/langtonsant/scratch-codex/persist-b/S91SeamFluxContradiction.lean` | 250 / 11,984 | `dc66ace45099dc810525c6b5164552ed` | **`EXIT=0`** |
| `[S92]` | `/root/langtonsant/scratch-codex/persist-b/S92SeamCountingLawSharp.lean` | 401 / 19,640 | `b9050fb9e5a009256c829c0aa5654321` | **`EXIT=0`** (`wall=0s`, §11.2 `V9-C9`) |
| `[R136]` | `/root/langtonsant/scratch-codex/persist-c/Round136RankOneUnconditional.lean` | 346 / 16,720 | `f54082e734746f12f5a6934f3b6d5aec` | **`EXIT=0`** |
| `[B148]` | `/root/langtonsant/scratch-codex/persist-bprime/B148PortVoltageLowerBound.lean` | 403 / 17,918 | `713c0a9a9a4371bc9f0846a872353617` | **`EXIT=0`** |
| `[A293]` | `/root/langtonsant/scratch-codex/persist-a-width/A293WidthTenCutClassification.lean` | 330 / 15,697 | `ede5543da9e22899811157a23241bc5d` | **`EXIT=0`** (`wall=0s`, §11.2 `V9-C9`) |
| `[CI91]` | `/root/langtonsant/scratch-codex/persist-d/CaseI91SeventeenthFamilyClasses.lean` | **2,883** gated / **2,803** at last read | gated `0b34fae7…`; last read `8310b569d10c099b61353bd57aaf232d` | **[F] `EXIT=1`**, no gate on any later revision (§9.3) |

All six passing md5s equal the `md5_before`/`md5_after` pair of their `.summary` (**stable=yes ×6**) — the one provenance claim here that does not rest on a docstring. `[CI91]`'s md5 does **not** match its record; §9 says exactly what that means.

Imports cited below: `[TD]` = `TwoCellDiagonalExtremal.lean`; `[PWE]` = `PeriodicWordEnumeration.lean` (`checkNoWords` `:16`, `checkNoWords_sound` `:19`, `checkNoWordsRange` `:31`, `checkNoWords_of_blocks` `:42`); `[R91]` = `persist-c/Round91Rank1And2UndirectedGate.lean` (`Rank1UndirectedGate` `:435`); `[R96]` = `persist-c/Round96RankOneUnicyclic.lean`; `[B144]` = `persist-bprime/B144PortVoltageFiniteWindowGate.lean` (`pvUpTo` `:89`); `[CENS]` = `research/BP143_CONSISTENCY_CENSUS_ROUND24.md`; `[F8]` = `research/FAM17_CAP_BFS.md`; `[C]` = `research/CAMPAIGN_STATE.md`, cited **by quoted sentence, never by line number** (append-only log).

### 0.2 Gate records and the counting discipline

| key | record | gate line |
| :--- | :--- | :--- |
| `[G90]` | `S90PrunedEnvelopeKernelSlice.summary` | `EXIT=0 wall=332s lines=2810 errors=0 memcap=0 forbidden_source=1` |
| `[G91]` | `S91SeamFluxContradiction.summary` | `EXIT=0 wall=1s lines=250 errors=0 memcap=0 forbidden_source=0` |
| `[G92]` | `S92SeamCountingLawSharp.summary` | `EXIT=0 wall=0s lines=401 errors=0 memcap=0 forbidden_source=2` |
| `[GR136]` | `Round136RankOneUnconditional.summary` | `EXIT=0 wall=5s lines=346 errors=0 memcap=0 forbidden_source=1` |
| `[GB148]` | `B148PortVoltageLowerBound.summary` | `EXIT=0 wall=6s lines=403 errors=0 memcap=0 forbidden_source=2` |
| `[GA293]` | `A293WidthTenCutClassification.summary` | `EXIT=0 wall=0s lines=330 errors=0 memcap=0 forbidden_source=2` |
| `[GCI91]` | `persist-d/CaseI91….summary` **and** `.lean.log` | `EXIT=1 wall=13s lines=2883 errors=101 memcap=100 prints=0` |
| `[GATE]` | `scripts/gate_md5_stable.sh` | md5-before/after runner, unchanged from V8 §2.5 |

`#print axioms` accounting, measured here in **both** the `.lean.log` and the `.summary` of each module. **cmd** = lines matching `^\s*#print axioms`; **text** = every string occurrence.

| module | cmd | text | thms declared | prints | **printed `def`s** | **axiom-free lines** | **axiom-free *theorems*** |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `[S90]` | 100 | 101 | 100 | 100 | **0** | 0 | **0** |
| `[S91]` | 6 | 6 | 5 | 6 | **1** (`s91_residual_word_open`) | 2 | **1** |
| `[S92]` | 12 | 12 | 11 public (+5 private) | 12 | **1** (`s92_seam_unconditional_open`) | 1 | **1** |
| `[R136]` | 12 | 13 | 12 | 12 | **0** | 3 | **3** |
| `[B148]` | 22 | 22 | 22 | 22 | **0** | 1 | **1** |
| `[A293]` | 23 | 23 | 23 | 23 | **0** | 10 | **10** |
| **total** | **175** | **177** | **173 public** | **175** | **2** | **17** | **16** |

Reproduce: `for F in <files>; do grep -cE '^[[:space:]]*#print axioms' $F; grep -c '#print axioms' $F; grep -c '^theorem' $F; done`.

**Three things this table settles, and one it re-confirms.**

(a) **`printed/total` is now the primary gate field, not `EXIT`.** All six print every public theorem they declare; `[CI91]` prints **0 of 71** (§9).
(b) **Two of the seventeen axiom-free lines are `def : Prop`, not theorems** — so the round-26/27 axiom-free *theorem* total is **16**, exactly as V8 §0.2's extended rule requires. `[S91]` and `[S92]` both print their open `Prop` and both print it as axiom-free or near-axiom-free; the naive count is 17+1 = inflated by 2.
(c) **No axiom set exceeds `{propext, Classical.choice, Quot.sound}`** in any of the six, `sorryAx` = 0 everywhere, `native_decide` = 0 everywhere.
(d) **Re-confirmed against V8's `[GR135]` defect (§6.4 there):** for all six modules the `.summary`'s axiom-line count **equals** the `.lean.log`'s, row for row (`100/100`, `4+2/4+2`, `11+1/11+1`, `9+3/9+3`, `21+1/21+1`, `13+10/13+10`). **The summary generator did not drop an axiom-free row in this round.** The `[GR135]` hazard is not closed (the generator is unchanged) but it did not fire.

`forbidden_source` is a **text** grep on prose (`scripts/gate_md5_stable.sh:18`, pattern `sorryAx|Lean.ofReduceBool|^axiom |^opaque |native_decide|implemented_by`), not a trust claim. Measured hits: `[S90]`:65, `[S92]`:12, `[B148]`:63, `[A293]`:44, `[R136]`:69; `[S91]` reports `0`. Every hit is a docstring line that **lists what is absent** — the same shape V8 §0.2 documented for round 25.

---

## 1. What changed since v8 — six additions, one failure, four status updates, zero retractions

| § | module | addition | grade | why it is new |
| :--- | :--- | :--- | :--- | :--- |
| §2 | `[S90]` | survivor scan at **`P = 22`** (1,727 masks, 72 chunks) **and** a measured memory budget | **[K]**/**[KD]**/**[O]** | V8 §2.3 recorded `P = 22` as "no survivor list materialised"; it is materialised now, and the *budget* is the reusable result |
| §2.4 | `[S90]` | **`P ≤ 12` re-derived in-tree** as blocked range scans | **[K]** | V8 §2.4 attributed `P = 2…12` to imported `PeriodicWordSmall`; **that `.olean` is absent** in this build (§2.4) |
| §3 | `[S91]` | the structural/seam-vs-layer-balance route is **dead for a tier reason** | **[K]** + 1 **[K0]** | V8 §3.4 said "two routes, one bottleneck"; S91 shows a *third* route cannot exist |
| §4 | `[S92]` | exact seam counting law; **one** unconditional identity (`visit_B1_exact`) | **[K]** + **[KD]** + **[O]** | V8's `[S89]` had the census and the reduction; S92 has the exact value |
| §5 | `[R136]` | honest **miss**: the target *is* the published open `Rank1UndirectedGate`; the corridor is the real result | **[K]** + 3 **[K0]** | V8 §6.2 listed rank-1 as dichotomy-conditional; R136 shows *why* it cannot be closed this way |
| §6 | `[B148]` | the port-voltage tier's `c = 1` is **definitional**; the tier is **retired** | **[K]** + **[P]** | V8 §4.4 kept the port tier as an untested layer; it now has a decided verdict |
| §7 | `[A293]` | `n = 10` family verdict, four empty rows + four other-side witnesses | **[KD]** + **[K]** | V8 §5 had `n = 8` only; this is the `M = 5` rung |
| §8 | `[A292]`/`[A293]` | **family-relative** scope, stated once and for all | — | V8 §5.3's limits were `n = 8`-specific; the correction generalises |
| §9 | `[CI91]` | a **failed artifact**, recorded as such | **[F]** | it is the round's only new information about family 17, and it is negative |

**Four status updates to V8's text** (§11): V8 §2.4's `P = 2…12` provenance narrowed; V8 §3.4's "two routes" becomes "two routes + one proved dead"; V8 §6.2's rank-1 conditional becomes "rank-1 conditional **and** identical to a published open gate"; V8 §5.3's family-relative warning generalises to `n = 10`. **No V8 result is retracted.**

---

## 2. Front B — `[S90]`: the `P = 22` slice, and the budget that is the real deliverable

### 2.1 What the module contains, and what it refuses to conclude

| component | declaration | line | content | grade |
| :--- | :--- | --: | :--- | :--- |
| blocked scans | `s90_block_*` (14 theorems) | `[S90]`:81–135 | `checkNoWordsRange P start 512 = true` over `P = 2…12` | **[KD]** `[propext]` |
| scan glue | `s90_checkNoWords_2…12` (6) | `[S90]`:137–190 | `checkNoWords P = true` via `[PWE].checkNoWords_of_blocks` | **[K]** `[propext, Quot.sound]` |
| **full negation** | `s90_no_consistent_word_2…12` (6) | `[S90]`:193–221 | **`∀ w, ¬ ConsistentWord P w`** | **[K]** |
| survivor table | `survivors22_c0…c71` (72 `def`s) | `[S90]`:226–2311 | **1,727** literal masks surviving `prunePrefix 22 10` | `def` |
| chunk scan | `s90_s22_c0…c71_inconsistent` (72) | `[S90]`:2317–2675 | each 24-mask chunk decided | **[KD]** `[propext]` |
| **the affordable half** | `s90_s22_survivors_inconsistent` | `[S90]`:2677 | `checkNoWordsMasks 22 survivors22 = true` | **[KD]** `[propext]` |
| **completeness** | `s90_complete_22` | `[S90]`:2689 | `survivorComplete 22 10 survivors22` | **[O]** |
| **headline** | `s90_no_consistent_word_22` | `[S90]`:2696 | `∀ w, ¬ ConsistentWord 22 w` | **[O]** |
| conditional discharge | `s90_no_consistent_word_22_of_complete` | `[S90]`:2700 | `s90_complete_22 → s90_no_consistent_word_22` | **[K]** `[propext, Quot.sound]` |

It reuses `[S87]`'s vocabulary verbatim — `pruning_sound`, `s87_master`, `checkNoWordsMasks`, `survivorComplete`, `maskWord` — and imports nothing else (`[S90]`:70 is its only `import`). **No second vocabulary, no second potential.**

### 2.2 The numbers a paper may quote — measured, not read off the header

**Measured here** by counting literal `0x…` entries between `def survivors22_cN` boundaries:

| quantity | measured | header's claim | agrees? |
| :--- | ---: | ---: | :-: |
| survivor `def`s | **72** (`c0…c71`) | "**24-word chunks** (72 chunks)" (`[S90]`:25) | ✓ |
| mask literals | **1,727** | "**1727** words survive" (`[S90]`:23) | ✓ |
| chunk sizes | **71 × 24 + 1 × 23** | "24 masks" each | ✓ |
| chunk theorems | **72** | "`s90_s22_c<N>_inconsistent` (24-word chunks, 72 of them)" (`[S90]`:37) | ✓ |
| `2^22` | 4,194,304 | 4,194,304 (`[S90]`:39) | ✓ |
| survivor proportion | **0.041 %** | not stated | — |

**One internal docstring defect, harmless but citable:** every chunk docstring reads `Survivor chunk N of 71` for `N = 0…71` — i.e. **72 chunks labelled "of 71"**. The count of `def`s (72) and of theorems (72) is measured; only the prose is off by one. Not a result, not a hazard, and worth one clause if a referee counts docstrings.

**Do not count the 72 chunk lemmas as 72 results.** `[G90]`'s 100 prints decompose as **72 chunk leaves** + **14 block leaves** + **6 scan glue** + **6 full negations** + **1 survivor glue** + **1 conditional discharge** = 100. The paper sentence is: *one finite check over 1,727 literal masks, kernel-decided in 72 pieces*.

### 2.3 The emptiness theorem stays CONDITIONAL, and the floor does not move

`s90_complete_22` (`[S90]`:2689) is `survivorComplete 22 10 survivors22` — the `2^22 = 4,194,304`-word enumeration. It is a `def : Prop`, **[O]**, and `[S90]`:2685–2688 records why: *"a single 256-word block of it OOMs at `-M1536`, and the whole sweep is far beyond the kernel."*

So:

- **`P ≤ 22` has NOT moved from [E] to [K].** What moved: `P = 22` now has its *affordable half* kernel-checked, exactly as `P = 18, 20` did in `[S87]`.
- **The floor stays a measurement.** `[CENS]`:15 states the census gives **`P ≥ 27`, i.e. `P ≥ 28`** once `P` is forced even; `[CENS]`:219 states `P = 28` is unexamined and would cost "roughly" more than the whole `P ≤ 26` sweep. V8 §2.4's `P ≥ 28` is unchanged. (The round-27 campaign log writes the floor as "`P ≥ 27`"; that is the pre-parity form of the same census sentence and must not be quoted as a weaker floor — §14.3.)
- **Non-vacuity:** `[S90]`:44–50 applies the campaign's rule correctly. `¬ ConsistentWord 22 w` is not "vacuously true"; `ConsistentWord 22 w` has **no known inhabitant** (census: 0 of 134,217,664 words for `P ≤ 26`; first certified word is the 104-step highway). This is an emptiness statement the campaign means.

### 2.4 The `P ≤ 12` re-derivation — a real finding about *this build*

V8 §2.4 attributed `P = 2, 4, 6, 8, 10, 12` to imported `PeriodicWordCheck*` / `PeriodicWordSmall.no_consistent_word_small`, graded **[K]**. Read as a *proof-existence* claim that is true; **but in this build the `.oleans` are not there**: `find . -name 'PeriodicWord*.olean'` returns exactly **one** file, `./.lake/build/lib/lean/PeriodicWordCheck8.olean` — no `PeriodicWordSmall.olean`, no `PeriodicWordCheck12.olean`.

`[S90]`:27–28 says so explicitly (*"the `.olean` for `PeriodicWordSmall` / `PeriodicWordCheck12` is not present in this build"*) and re-derives the range from `[PWE]`'s `checkNoWordsRange` + `checkNoWords_of_blocks` + `checkNoWords_sound`, in pieces small enough to check: widths `4, 16, 64, 256` (one block each), `2 × 512` for `P = 10`, `8 × 512` for `P = 12`.

**Correction to V8 §2.4, and to V8 §8's "kernel region" table:** the six full negations are **[K] with an in-tree gate record now**, not "imported". The theorem *statements* are unchanged (`∀ w, ¬ ConsistentWord P w`); what is new is that the citation no longer has to point at a file that is not on disk. This is the only place in the delta where a *provenance* claim improves rather than degrades.

### 2.5 The measured memory budget — the reusable, quotable result of the round

`[S90]`:52–60 records the curve, and it is the part a *future* lane should read before commissioning any deeper sweep:

| quantity | value in `[S90]`:54–60 | status |
| :--- | :--- | :--- |
| import baseline (`S87` → `PeriodicWordEnumeration` → `BoundedMemory`) | **~0.96 GB** | measurement, prose only |
| 24-word `decide +kernel` chunk at `P = 22` | **~1.22 GB** alone | measurement, prose only |
| 48-word chunk at `P = 22` | **~1.50 GB**, "right at the cap" | measurement, prose only |
| 64-word chunk | **OOM** | measurement, prose only |
| `k = 8` storage for 7,371 masks | **~0.22 GB** → 1.18 GB + 0.26 GB = ~1.44 GB, **unusable** | arithmetic in prose |
| `k = 10` storage for 1,727 masks | **~0.05 GB**, leaves "a safe margin for 24-word chunks" | arithmetic in prose |

**Scope limit on this table, stated flatly.** (i) It is **prose in a docstring**, not a theorem: no gate can check it, and the `-M1536` cap only reports *that* something did not OOM (`memcap=0` in `[G90]`), never the peak. (ii) **The round-27 campaign log states the peak as "1.40 GB" and the OOM threshold as "48-word"**, while the module states `~1.22 GB` for 24 words, `~1.50 GB` for 48 words and OOM at **64** words. These are **two different claims**: the log's `1.40 GB` is not in the file, and the file's `48 words = at the cap` versus the log's `48-word OOM` differ by one notch. I did **not** run anything and cannot adjudicate; **quote the module's numbers with the module as the source, and quote the log's as the log's** (§14.2). (iii) `[G90]`'s `wall=332s` is a **measurement, not a property** — and it is the longest of the six, so it is at least consistent with a 1.2 GB-class reduction.

---

## 3. Front B — `[S91]`: the structural route is **dead**, for a tier reason

### 3.1 The claim, and why "dead" is a positive result

The commissioned plan (quoted in `[S91]`:8–40) was: *derive a quantitative identity from the seam → compare with `[B145]`'s even-midpoint layer balance `EvenMidpointLayerBalance m P w := lE = lN + m/2` → obtain a contradiction → refute `ResidualGapThree` without `S84`.*

`s91_residual_even_midpoint_iff_m_le_three` (`[S91]`:125), **[K]** `[propext, Classical.choice, Quot.sound]`:

```
(ConsistentWord P w) → (0 < m) → (wordDrift P w = diagDrift m) → ResidualGapThree P w →
  EvenMidpointLayerBalance m P w ↔ m / 2 = 1
```

and the same verdict re-derived through the other lane's reduction, `s91_residual_layer_balance_via_b145` (`[S91]`:156), via `[B145].b145_layer_balance_iff_arc_count_consistent` plus the residual identities `northCount = windingNumber + 3` and `lN = 1`.

**The reason the route is dead, in one sentence (the module's own, `[S91]`:64–72):** `EvenMidpointLayerBalance` is a **census** quantity — a single comparison of two global counts, each already pinned by `BP129.gap_three_forces_branch3B6_surviving_subcase` to `lE = 2`, `lN = 1` — while the seam is an **ordering** predicate quantifying over *which* phases sit on layer `B + 1`. **No hypothesis about ordering can change a count that is already decided.** The two invariants live in different tiers and cannot collide.

The strongest reading of the result is therefore *negative and structural*: **this particular contradiction cannot exist**, and the module proves it rather than failing to find it.

### 3.2 The corollary a paper may quote, and its exact condition

`s91_residual_not_even_midpoint` (`[S91]`:184), **[K]**: `ResidualGapThree` + `4 ≤ m` ⇒ `¬ EvenMidpointLayerBalance m P w`.

Read as a **conditional**: *a span-6 residual word with `m ≥ 4`, if one exists, is provably off the even-midpoint.* It does **not** refute the class, does not produce a word, and does not touch `m = 2, 3` — where the same iff says the residual word would be *exactly on* the midpoint. **`ResidualGapThree`'s inhabitance is unknown**: `[CENS]` finds 0 consistent words for `P ≤ 26` and the first certified word is at `P = 104`; `[S91]`:219–234 states the open `Prop` `s91_residual_word_open` (`∃ m P w, 3 ≤ m ∧ ConsistentWord P w ∧ wordDrift P w = diagDrift m ∧ ResidualGapThree P w`) and neither proves nor refutes it. By V8 §4.4's rule (inherited from V7 §4.4), a theorem whose hypothesis set has **no known inhabitant** is a *conditional*, never evidence about the hypothesis.

### 3.3 Non-vacuity, done the way the campaign requires

Two non-vacuity statements, and they are of different strengths — the module distinguishes them (`[S91]`:196–208):

- `s91_m_le_three_arith_nonvacuous` (`[S91]`:200), **[K0]**: `(∃ m, 3 ≤ m ∧ m/2 = 1) ∧ (∃ m, 4 ≤ m ∧ m/2 ≠ 1)` — the arithmetic split is two-valued. Axiom-free, closed numerals.
- `s91_layer_balance_predicate_nonvacuous` (`[S91]`:211), **[K]**: on the real word `stdHighwaySE`, `EvenMidpointLayerBalance 0 104 …` **holds** and `EvenMidpointLayerBalance 2 104 …` **fails**. So the predicate itself is two-valued on real words.

**What neither shows:** that the *residual-conditioned* theorems have an instance. Both witnesses live outside `ResidualGapThree`. The correct sentence: *"the layer-balance predicate is non-vacuous on real words; the theorems that use it are conditional on a residual word no one has."*

`s91_residual_word_open` (`[S91]`:234) is a `def`, prints `does not depend on any axioms` — and is therefore **not** an axiom-free theorem (§0.2(b)).

---

## 4. Front B — `[S92]`: one genuinely unconditional identity, and the exact seam count

### 4.1 The unconditional core

`[S92]` defines the layer-local counts (`[S92]`:109–119: `turnOnLayer`, `whiteSouthOnLayer`, `blackNorthOnLayer`) over imported `upDepartures` / `downDepartures` / `visitCountOnLayer` (`[S46Struct]`, `[S49LayerLowerBound]`), and proves:

| declaration | line | statement | hypotheses | axiom set |
| :--- | --: | :--- | :--- | :--- |
| `s92_seam_crossing_balance` | `:247` | `upDepartures(B) = downDepartures(B+1)` | **drift only** | `[propext, Quot.sound]` |
| `s92_bot_up_eq_visit` | `:282` | `upDepartures(B) = visitCountOnLayer(B)` | **`layer (wordDrift) = 0` only** | `[propext, Quot.sound]` |
| **`s92_visit_B1_exact`** | `:290` | **`visitCountOnLayer(B+1) = upDepartures(B) + upDepartures(B+1)`** | **drift only** | `[propext, Quot.sound]` |
| `s92_bot_phases_le_m` | `:311` | `visitCountOnLayer(B) ≤ m` | `ConsistentWord`, `0 < m`, drift | `[propext, Classical.choice, Quot.sound]` |

`s92_visit_B1_exact` is the **one genuinely unconditional identity** the round produced: the layer-table normal form `n_ℓ = u_{ℓ-1} + u_ℓ` specialised to `ℓ = B + 1`, needing only that the word has diagonal drift. It is **non-vacuously instantiable**: `stdHighwaySE` at `(m, P) = (2, 104)` has exactly that drift (`s92_std_highway_witness`, `[S92]`:366), so the statement has a real inhabitant, unlike everything in §3.

**Sharpening the brief, honestly.** The brief says "the rest residual-conditional". Measured: of `[S92]`'s 11 public theorems, **5 carry `ResidualGapThree`** (`down_B1_eq_whiteS` `:254`, `whiteS_B1_eq_bot_up` `:270`, `visit_B1_eq_whiteS_add_upB1` `:300`, `whiteS_B1_le_m` `:318`, `whiteS_B1_eq_m_of_botOccupied` `:329`), **5 carry only drift/`ConsistentWord`** (the four above plus `std_highway_witness` `:366`), and **1 is a closed-numeral witness** (`arithmetic_witnesses` `:375`, **[K0]**). So the accurate sentence is *"three exact identities are drift-conditional (i.e. instantiable), five are residual-conditional (i.e. not)"* — not "one unconditional and the rest conditional". The distinction matters because drift-conditional statements can be *used*.

### 4.2 The law, in the form a paper would state it

Composing `:247`+`:254` gives `s92_whiteS_B1_eq_bot_up` (`:270`):

> on a span-6 residual word, the number of white `S → W` phases on the seam layer `B + 1` **equals** the number of upward departures from the bottom layer.

then `:270`+`:311` gives `s92_whiteS_B1_le_m` (`:318`): **`≤ m`**, and under `S42.BotOccupied m P w` gives `s92_whiteS_B1_eq_m_of_botOccupied` (`:329`): **`= m`**, the sharp value. The single non-trivial extra hypothesis of the sharp form is named in the docstring (`[S92]`:65–80) and is exactly the lane-saturation content of "the bottom layer carries `m` phases" — schema inflation avoided, as V6's rule demands.

The two vanishing terms are the real content of §§1–2 of the file (`[S92]`:120–214, `:216–240`): on the *even* layer `B + 1` the arrival direction is vertical, so a downward departure is exactly (white `S→W`) or (black `N→W`); and the residual's black `N→W` gate sits only on `B + 5` (`Branch3B6UpperGate`), so on `B + 1` it is **0**. Five `private` helper theorems carry this and are correctly **not** in the audit list (they are lemmas, not results).

### 4.3 Three lanes, one missing input — the round's clearest convergence

| lane | route | ends at |
| :--- | :--- | :--- |
| `[S89]` (V8 §3.3) | seam-layer identification → run-order counting | needs `Nat.repeat (nextPhase P) d s₀ = e` — the **run length** |
| `[S91]` (§3 here) | structural comparison with `[B145]`'s layer balance | **dead**; names `BP130.BottomSheetDisplacement` + stable-time monotonicity as the only remaining input for *any* structural route |
| `[S92]` (§4 here) | exact flux/counting law | needs **`S42.BotOccupied`** + `BP130.BottomSheetDisplacement` + run monotonicity |

**One input, named three ways.** `[S92]`:56–64 and `[S91]`:219–232 name the same two objects in the same words. That is the honest status: *"the `m ≥ 3` seam input is reduced by three independent routes to (a) `BottomSheetDisplacement` + run monotonicity and (b) `BotOccupied`; none is discharged, and no route can be closed by counting alone."* Three routes stopping at one bottleneck is **one measurement, not a proof** — and after `[S91]` it is a *proved* statement that at least one of those routes **cannot** be closed by the seam.

`s92_seam_unconditional_open` (`[S92]`:349) is the open `Prop`, printed, `[propext, Quot.sound]` — a `def`, so **not** a theorem.

---

## 5. Front C — `[R136]`: the honest miss, and the corridor that is the real result

### 5.1 The commission failed, in the most useful possible way

The brief was: *remove the Round-93 dichotomy from the rank-1 envelope, or prove it necessary by exhibiting `rUsedUpTo ≤ 1 ∧ undMult > 2`.* `[R136]` does **neither**, and says so (`[R136]`:54–73). What it does instead:

1. **identifies the target as an already-published open statement** — `[R91].Rank1UndirectedGate` (`:435`, a `def : Prop`, docstring *"OPEN IN GENERAL"*), and `[R96]`:40–42 states the rank-1 instance *"remains open in general"*. `[R136]` does **not** cite `[R91]` (`grep -c Rank1UndirectedGate` in `[R136]` = **0**), so the identification is mine, from the statements: `[R136]`:241's `r136_rank_one_envelope_unconditional_open` is literally `∀ s N u v, rUsedUpTo s N ≤ 1 → undMult s N u v ≤ 2` = `Rank1UndirectedGate` quantified. **This is the finding: the round-26 rank-1 commission was assigned the published open gate, and the campaign has now spent two rounds (135, 136) on its two conditional slices.**
2. **locates the obstruction corridor exactly.** `r136_rank_one_counterexample_obstruction` (`[R136]`:194), **[K]**: `¬ undMult ≤ 2 → rUsedUpTo ≤ 1 → rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 8 ≤ N`. Any counterexample must be **unicyclic, revisit-heavy and long**. That is a real narrowing: it says the rank-1 gate is not a small-case phenomenon.
3. **reduces the gate to one cleaner statement.** `r136_rank_one_envelope_of_global_revisit_le_one` (`[R136]`:221), **[K]**: `(∀ s N, rUsedUpTo s N = 1 → revisitCount s N ≤ 1) →` the unconditional rank-1 envelope. The antecedent is `r136_unicyclic_revisit_le_one_open` (`[R136]`:251), **[O]**. So the gap is now *one arithmetic fact about unicyclic windows*, and `[R136]`:59–61 and `:249–250` record an exhaustive 3×3 search to `N = 150` plus 300,000 random patches to `N = 400` finding **no** unicyclic window with `revisitCount ≥ 2` — **[E]**, and the module labels it as search, not proof.

### 5.2 Two of the twelve theorems are restatements, not new content

| `[R136]` declaration | line | already proved at |
| :--- | --: | :--- |
| `r136_rank_one_envelope_of_revisit_le_one` | `:123` | `[R96].undirected_mult_le_two_of_revisit_le_one` (`[R96]`:138) |
| `r136_rank_one_envelope_of_small_horizon` | `:133` | `[R96].undirected_mult_le_two_of_le_seven` (`[R96]`:126) |
| `r136_rank_zero_witness` / `r136_rank_one_witness` | `:259`, `:266` | `[R135].r135_rank_zero_witness` / `…_rank_one_witness` (V8 §6.4) |

`[R96]`:40–44 says in its own words that *"what is proved unconditionally are the two sufficient horizons (`N ≤ 7`) and the two sufficient revisit regimes (`revisitCount ≤ 1`)"* — i.e. `[R136]`'s §2 "two unconditional sufficient regimes" is a re-derivation of a published result. **The genuinely new parts are the dichotomy collapse (`:159`), the obstruction corridor (`:194`), the reduction (`:221`) and the master bundle (`:290`) — four of twelve.** The three axiom-free theorems are two re-derived witnesses plus one existential repackaging (`r136_envelope_nonvacuous`, `:273`), so **`[R136]`'s axiom-free count 3 is not 3 new facts**.

Mechanical note: `r136_rank_one_envelope_of_small_horizon` states `N ≤ 7` but calls `[R87].undirected_mult_le_two_of_le_eight` (`[R136]`:137), so the file's own bound is one notch weaker than the lemma it uses. Conservative, not wrong; worth one clause.

### 5.3 Where the rank tier now stands

V8 §6.2's table is unchanged in content and sharpened in reading:

- **rank 0: unconditional** (`[R136]`:107) — the only unconditional rank slice in either round.
- **rank 1: conditional**, and now known to be *equivalent in generality* to a published open `Prop` (`[R91]`:435) — not closeable by the dichotomy because the dichotomy is exactly what fails on the corridor.
- **rank 2: conditional** (V8 §6.2).
- **Windows are retired** (round-27 campaign log's Front-C line): nothing here revives the window tier; the only live object is `rUsedUpTo = 1 ∧ 2 ≤ revisitCount ∧ 8 ≤ N`.

---

## 6. Front B′ — `[B148]`: `c = 1` is definitional, and the port tier is retired

### 6.1 What is proved, in its own tier

| tier | declarations | grade | content |
| :--- | :--- | :--- | :--- |
| **word (`Nat → Bool`)** | `turnVoltageUpTo_succ_eq_of_right/_left`, `_succ_trichotomy`, `_succ_le_add_one`, `_succ_ge_sub_one`, `_descent_one`, `_descent_ge_one`, `_descent_not_zero`, `_descend_n`, `_descend_n_zero` (`[B148]`:89–214) | **[K]** | the step law for `turnVoltageUpTo w N d = rightCount N w d − leftCount N w d` |
| word witnesses | `word_descent_witness` (`:223`), `word_descent_witness_black` (`:232`) | **[K]** | `stdHighwaySE` at phase 1 attains a `−1` step |
| **abstract (`Nat → Nat`)** | `descent_accumulate` (`:252`), `descent_run_length` (`:270`), `strict_run_hits_zero` (`:279`), `cannot_descend_past_floor` (`:289`), `ramp_*` ×5 (`:299–355`) | **[K]** / **[P]** | a self-contained descent theory for any nonneg integer potential |
| open | `b148_wrapping_run_word_open` (`:371`) | **[O]** | a real consistent word with a strictly descending *nonneg* port-voltage run |

22 prints / 22 theorems, **1 axiom-free** (`descent_numeral_witness`, `:356`). Axiom sets: `[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`.

### 6.2 Why `c = 1` is definitional, not a theorem about ports

The module's own headline (`[B148]`:33–44) is *"`c = 1` is tight and parameter-free"*. That is true and it is **not informative**, for a reason the definitions make explicit:

`turnVoltageUpTo` is `rightCount − leftCount` — a **difference of two unit counts**. Each step therefore increments one counter by 1 or neither, so a step changes the voltage by `+1`, `−1` or `0` **by the successor recursions themselves** (`[B148]`:89–130 unfolds `BP70.rightCount_succ` / `leftCount_succ` and evaluates two `if`s). A *descent* step is by construction a `−1` step. Hence `turnVoltageUpTo_descent_one` (`:158`) and `turnVoltageUpTo_descent_not_zero` (`:174`) are restatements of the definition's granularity: **the step size of a walk whose steps are unit counts is 1**. No port geometry, no ant dynamics, no `m`, no layer enters. The abstract tier §2 then proves the same elementary statement for *any* `Nat → Nat` with unit steps — a standard "a descending run of length `n` costs at least `n`" argument.

**And the quantity the lane was commissioned about is not in the file.** `grep -c pvUpTo B148PortVoltageLowerBound.lean` = **0**. `pvUpTo` — the count that `[B144]` and `[B146]` are about — is defined at `[B144]`:89 and appears **zero times** in `[B148]`, whose docstring (`[B148]`:10–12) names `turnVoltageUpTo` instead. So the round's port-voltage result is about a *different* potential from the one the tier was built on.

**The retirement sentence, in the form the delta should keep:** *the port-voltage vocabulary does not yet connect to words.* Three specific gaps, all stated by the modules rather than by me:

1. `[B148]`'s word tier is about a **signed** potential that starts at 0 and goes negative (`[B148]`:362–370), so its natural floor is not 0 and the "must hit bottom in `f 0` steps" conclusion needs a **nonneg** potential no word is known to carry — that is exactly why `b148_wrapping_run_word_open` is `[O]`.
2. The abstract tier is explicitly **not** a word statement (`[B148]`:15–21): "it makes **no** claim about any particular word; it is not re-branded as a `Nat → Bool` result."
3. `pvUpTo` appears 0 times, so `[B146]`'s window induction was never reached by this lane.

A referee sentence: *"`c = 1` is the granularity of a unit-count potential; the potential in the file is not the potential in the tier; and the tier is retired until `pvUpTo` is connected to a word."*

---

## 7. Front A — `[A293]`: the `n = 10` rung, and the family-relative limit stated once

### 7.1 The verdict

`[A293]` decides, for every block of `A232.allEightCutFree10` and every half-width cut `k ∈ {1,2,3,4}`, whether `A243.CutAtM 5 k B` holds. **All four rows are empty.**

| row | statement | line | content |
| :--- | :--- | --: | :--- |
| `k = 1` (`2 + 8`) | `n10_no_cut_one` | `[A293]`:136 | no member is cut at `1` |
| `k = 2` (`4 + 6`) | `n10_no_cut_two` | `[A293]`:142 | no member is cut at `2` |
| `k = 3` (`6 + 4`) | `n10_no_cut_three` | `[A293]`:148 | no member is cut at `3` |
| `k = 4` (`8 + 2`) | `n10_no_cut_four` | `[A293]`:154 | no member is cut at `4` |

Engine: `allEightCutFree10_cut_verdict_certificate` (`[A293]`:117), a **[K0]** single `decide` over the eight-block family × four cuts, lifted pointwise by `all_true_of_list_all` (`[A293]`:96). Independent second route: `cutAtM_false_of_cutFree` (`[A293]`:255) turns `A232`'s `CutFree` — proved *structurally*, not by `decide` — into the same four rows (`allEightCutFree10_cut_verdict_from_cutFree`, `:266`, **[K]**). **Two independent routes to the same verdict is the right shape**, and it is the only module this round that has it.

23 prints / 23 theorems / **10 axiom-free** (the certificate, the four `*_witness_M` leaves, the four `exists_cut_*`, and `cutAtM_false_of_cutFree`).

### 7.2 The verdict goes *against* the `n = 8` pattern — say so

At `n = 8` (`[A292]`, V8 §5.1) exactly **one** cut location dies (`k = 2`) and the other two are **realized**. At `n = 10` (`[A293]`:20–27) **every** nontrivial cut dies. So the `M = 5` survivor is *indecomposable at every half-width cut*, and the obstruction is **uniform rather than localised**. That is a genuine change of character and it must be reported as such: the `n = 8` intuition ("one dead row, two live rows") does not lift.

**Non-vacuity here is the other side of the cut, not the same family** (`[A293]`:34–41, `:166–213`): for each `k` the module exhibits a *different* half-width-5 block that **is** cut at `k` (`n10CutOneWitness = A219.B2 ++ A234.n8_1`, etc.). So "no block of the family is cut at `k`" is a statement about the family, sitting next to a genuine inhabitant of `∃ B, CutAtM 5 k B`. This is the correct construction and it is the strongest non-vacuity argument in the delta.

### 7.3 Scope limits — four, and the first is the one that gets lost

1. **Family-relative, not width-universal.** The claim is *"those eight `n = 10` survivors are cut-free at every half-width cut"* — **not** "every `n = 10` block is uncuttable". `A232.allEightCutFree10` is **8 blocks**, sourced (`[A293]`:12–16) from the records of `a224_n10_survivors.jsonl` with `"cuts": []`, i.e. an **external census = [E]** for *completeness of the family*. The eight-block verdict is **[KD]**; "these are all the `n = 10` survivors" is **[E]**. Quote them separately or not at all.
2. **Not about the ant.** Every statement concerns the closed-block combinatorial system (`Width`, `MatchAt`, `SpinCompatible`, `CutAtM`); `[A293]`:43–50 says so, and no trajectory, `run` or drift appears.
3. **`n = 10` only.** Nothing touches `n = 6`, `n = 8` (that is `[A292]`), or `n ≥ 194`.
4. **`wall=0s` in `[GA293]`** — see §11.2 `V9-C9`. Corroborated by `.olean` mtime (`A293….olean` 01:57:18 > `.lean` 01:54:37, measured), so the build happened; the field is a sub-second truncation of `scripts/gate_md5_stable.sh:8/11`'s `date +%s` arithmetic.

### 7.4 The append/union lemma is STILL ABSENT — and `[A293]`'s docstring repeats the category error

V8 §5.2 and V8 §10 (`V7-C1`) established: `all_true_of_list_all` is a **`List.all` lift** (`l.all p = true → ∀ x ∈ l, p x = true`), and the lemma V7:427 names as missing is a **block-concatenation** rule (`checkBlock lo mid ∧ checkBlock mid hi → checkBlock lo hi`) for the `2^18` `[S86]` certificate. **That gap is still open.** No module in this delta supplies it.

**New instance of the same error, one rung up.** `[A293]`:92–95 says of `all_true_of_list_all`:

> *"Proved by induction on `l`; this is the same lemma whose absence was the named defect of round 24's `S86`, and the one `A292` re-proved for `n = 8`."*

That sentence is **false in the way V7-C1 warned about**: a `List.all` lift is not a composition rule, so it cannot be "the lemma whose absence was the defect". `[A292]`:85 made the same claim in V8 §5.2 and was corrected there; `[A293]` **propagated** it. Any draft that cites either module for the `S86` gap must cite V7:427 instead and say the gap is open. **This is the delta's one genuinely new *defect* finding**, and it is a prose defect in a passing module — the exact class the campaign's prose-vs-code audit is supposed to catch.

---

## 8. Family counts — the honest form, unchanged, and what this round did to them

**`15 proved = 14 standard + 1 resource-classed` remains the only quotable family count** and this round does not touch it: no module here proves a new family.

| object | honest quotable form | this round's effect |
| :--- | :--- | :--- |
| families 1–15 | **`15 proved = 14 standard + 1 resource-classed`** | none |
| family 16 (`q = 6`) | *"64/64 class closure, 3 assembly `Prop`s open — NOT proved"* | none |
| family 17 (`q = 7`) | **`cap` law verified as evidence (two independent engines), 12/72 classes kernel-closed, 3 assembly obligations open** | **none** — `[CI91]` was to close the remaining 60 and **failed** (§9) |
| `[A292]`/`[A293]` | *finite classification of an externally-sourced block family, not a family proof* | `n = 10` row added; **neither adds to family 17** |

Family 17's `12/72` is unchanged from V8 §7: **12 of 72 fine `pred90` classes**, both halves each, over a table whose completeness as the reachable set is BFS-evidenced (**[E]**, `[CI90]`:29–31). V8 §7.4's rule stands: **two labelled fractions (12/12 coarse, 12/72 fine) until a `pred86 ↔ pred90` bridge ships; no single fraction over "the family" is quotable.** `cap86 t = 25t − 3 + m86 t` remains **[E]** — `[F8]`'s independent re-derivation, `t = 4…20`.

**No family count moved this round.** That is the round's Front-D result, and it is negative.

---

## 9. `[CI91]` — a FAILED artifact, recorded as negative information

### 9.1 The record, read in full

| field | value | source |
| :--- | :--- | :--- |
| `EXIT` | **1** | `[GCI91]` |
| `wall` / `lines` | 13 s / 2,883 | `[GCI91]` |
| error lines | **101** = **100 × `(kernel) excessive memory consumption detected`** + **1 × `maximum number of errors (100; from option maxErrors) reached, exiting`** | `.lean.log`, counted |
| `memcap` | **100** | `[GCI91]` |
| first failures | `:43` (`c90_r3`), `:56`, `:57`, `:50` (`X86_lowK`), then ~95 more; `maxErrors` stops the run at `:366` | `.lean.log` |
| `theorems_declared` / `prints` | **71 / 0** → **print coverage 0/71** | `[GCI91]` |
| `sorryAx` / `native_decide` / `forbidden_source` | 0 / 0 / 0 | `[GCI91]` |
| `md5_before` = `md5_after` | `0b34fae7` (8-hex, as recorded) | `[GCI91]` |
| `.olean` | **none** | `ls`, measured |
| gate-log directory copy | **none** — the log lives beside the source (`persist-d/`) | `ls` of `gate-logs-2026-12-09-round26/` |

**`[CI91]` is a failed artifact. It is not a result, not a partial, and not a printed-but-weak module — it printed nothing.** Its 71 theorems are *declarations in a file that does not compile*.

### 9.2 The failure is instructive, and the lesson is about the gate, not about family 17

**The failure is not the import.** `import CaseI90SeventeenthFamilyExtend` alone elaborates in 0.95 s with no cap hit (**the Lead's probe**, quoted from `[C]`; I ran no `lean`). So the blowup is entirely in `[CI91]`'s own elaboration — and the failing declarations are *trivial on their face*: `X90_r2`/`c90_r2`/`X90_r3`/`c90_r3` are `have hnegall : (¬ o ≤ m86 t + 1) ∧ … := by omega` followed by `simp [X86, hneg, …, h2]`, over `X86`/`c86` which are nine-branch nested `if`s on `Int` (`CaseI86SeventeenthFamilyPrefix.lean`:76/87). Nine branches cannot need 1.5 GB; a **defeq explosion** in `simp [X86]` over symbolic `t k o` can, and every later proof term inherits the unexpanded `simp` term.

**The rule this buys, which belongs in the delta because it is about evidence discipline:** `md5_before = md5_after`, `forbidden_source = 0`, `sorryAx = 0` and a 201 KB source are **not** evidence of a passing gate. A module can be perfectly clean and produce **nothing**. The gate is three-part — **`EXIT=0` AND every theorem printed AND an inhabited witness** — and any one alone is decoration. This delta grades `[CI91]` **[F]** and nothing else.

### 9.3 A repair is **in flight**, and it has **not landed** — three revisions, one gate record

The source moved **twice** while this delta was being written. Measured, in order:

| revision | mtime | lines | bytes | md5 | gate record? |
| :--- | :--- | ---: | ---: | :--- | :--- |
| the **gated** revision | 02:47 (per `[C]`) | **2,883** | 201,695 | `0b34fae7` (8-hex, as recorded) | **`EXIT=1`**, wall 13 s, log at 02:49 |
| first observed edit | 02:51 | **2,883** | 201,695 | `e046c6eb4ff24bccd3fc4cfb7ba3bb60` | **none** |
| revision read last (02:58) | **02:55** | **2,803** | **201,375** | **`8310b569d10c099b61353bd57aaf232d`** | **none** |

The `.lean.log` and `.summary` beside the source are **still the 02:49 pair** (`wall=13s EXIT=1 lines=2883 prints=0`), and no `.olean` exists at any revision.

**So, precisely:** the only gate record `[CI91]` has ever had describes a source that no longer exists; the current source has **no** gate record; **80 lines have been removed** (2,883 → 2,803) between two ungated revisions; and nothing in the archive says **which** lines, or whether a declaration was dropped. A repair lane (round-27 P7) is running per `[C]`'s dispatch table. **A repair in flight is not a repair**, and an ungated 80-line reduction is exactly the shape of the hazard the brief bans — a *documented split* (fewer theorems, each printed, the drop stated) is a PASS; a silent truncation is not, and **from the file system alone the two are indistinguishable**.

The correct record for this delta, and for any draft written before a new `EXIT=0` record appears, is therefore:

> `[CI91]` (2,883 lines as gated, 71 theorems) **does not compile**: `EXIT=1`, 100 kernel memory errors + `maxErrors` exit, **0 of 71 prints**, no `.olean`. Its source has since been edited twice without a new gate — now 2,803 lines — so even the failure is not reproducible from the recorded md5, and the content of the change is unverified. **Family 17 remains at 12/72 with 3 assembly obligations open, and the remaining 60 fine classes are exactly as open as they were before the round.**

If a repair lands later, the delta to this section is: the new `EXIT`/`prints` numbers, the new md5 pair, **the stated diff** (which declarations moved or went), and a fresh log — in that order. Nothing less is a landing.

---

## 10. What this delta does NOT claim

1. **Not: `P ≤ 22` is a theorem.** §2.3 — `s90_complete_22` (`[S90]`:2689) is a `def : Prop`; the census stays **[E]**, the reduction and the `P = 18, 20, 22` survivor scans are kernel.
2. **Not: the floor moved.** §2.3 — `[CENS]` gives `P ≥ 27` ⇒ `P ≥ 28`; unchanged.
3. **Not: the memory budget is a theorem, or a single agreed number.** §2.5 — it is docstring prose, `~1.22 GB` (24 words) / `~1.50 GB` (48 words) / OOM at 64 in the module, `1.40 GB` / 48-word OOM in the campaign log; no gate can check either.
4. **Not: the 72 chunk theorems are 72 results.** §2.2 — one finite check over 1,727 literal masks.
5. **Not: the seam is refuted, discharged, or even known to be instantiable.** §3.2, §4.2 — `s91_residual_word_open` and `s92_seam_unconditional_open` are `def`s; no span-6 residual word is known to exist.
6. **Not: `[S91]` proves the layer balance unconditionally.** §3.1 — the iff is `ResidualGapThree`-conditional on an uninhabited-antecedent hypothesis; what it proves unconditionally is that the *route* is dead.
7. **Not: `[S92]`'s counting law is unconditional.** §4.1 — three identities are drift-conditional (usable), five are residual-conditional (not), one is a numeral witness. Only `visit_B1_exact` is the "unconditional identity" in the paper's sense.
8. **Not: the rank-1 envelope is proved.** §5.1 — `[R136]`'s two open `Prop`s are `def`s, and the target is identical to the published open `[R91].Rank1UndirectedGate`.
9. **Not: `[R136]`'s §2 is new.** §5.2 — the two "unconditional sufficient regimes" are `[R96]`'s, re-derived; the new content is the collapse, the corridor, the reduction, the master.
10. **Not: `c = 1` is a port-voltage theorem.** §6.2 — it is the granularity of a unit-count potential; `pvUpTo` appears **0 times**; the port tier is **retired** until `pvUpTo` connects to a word.
11. **Not: `[B148]`'s open `Prop` is discharged or refuted.** §6.1 — `b148_wrapping_run_word_open` (`:371`) is a `def`, and it is not even in the file's own `#print axioms` list (22/22 covers theorems only).
12. **Not: every `n = 10` block is uncuttable.** §7.3 — **8 blocks**, externally sourced, cut-free at four cuts. Family-relative.
13. **Not: `[A293]` closes the `S86` gap, or supplies a composition lemma.** §7.4 — `all_true_of_list_all` is a `List.all` lift; the append/union lemma is **absent**, and `[A293]`:92–95's docstring claiming otherwise is **wrong**.
14. **Not: `[CI91]` is a partial.** §9 — `EXIT=1`, 0 prints, no `.olean`; 71 declared theorems, 0 checked.
15. **Not: family 17 moved.** §8 — 12/72, unchanged; `cap86` is **[E]**.
16. **Not: any `decide`-derived content generalises.** Every **[KD]** row is a kernel-checked *finite* statement; none generalises in `m`, `P`, `N`, `t`, or over a family.
17. **Not: any external computation is a theorem.** `[CENS]`, `[F8]`, the `n = 10` family source, and `[R136]`'s search stay **[E]**.
18. **Not: anything here joins v2.4.** All six passing modules are outside `scratch-codex/audit-v24/`.
19. **Not: wall time, `forbidden_source`, or mtimes are module properties.** §0.2, §11.2 `V9-C9`.
20. **Not published, tagged, deposited, or priority-claimed.** Nothing was run against GitHub or Zenodo.

---

## 11. Corrections and carry-forward — V8's seven survive; nine new items

### 11.1 V8's §10 corrections: all seven carried forward, none undone

| V8 item | V9 status |
| :--- | :--- |
| **V7-E1** (V7:105 over-generalises "all over the same arithmetic core") | **stands.** Only the first two `[S85]` rows instantiate `4m + 12`; the third is the enumeration route. Nothing this round touches it |
| **V7-S1** (V7:402–407 "no such module exists") | **stands and extends.** `[S87]` exists and refused; `[S90]` exists and also refuses (`s90_complete_22` **[O]**) |
| **V7-S2** (V7:355/486 "one point") | **stands.** `[B147]`'s ray `(2k, 104k)` is untouched this round |
| **V7-U1** (`lE = lN = 11` unverified → now **[KD]**) | **stands.** `[S91]`/`[S92]` both *use* the decided `lE = 2`, `lN = 1` residual census, not the 11/11 |
| **V7-U2** (`diagDrift` unread → read) | **stands.** `diagDrift m = (m, −m)` is now used as a hypothesis shape in `[S91]`, `[S92]`, `[B148]` |
| **V7-C1** (`[A292]`'s `List.all` lift ≠ block composition) | **stands, and is VIOLATED by `[A293]`:92–95** — see `V9-C1` below |
| **V7-C2** (count `theorem`s only; `def : Prop` prints axiom-free) | **stands, and fires twice this round** — `[S91]` and `[S92]` each print an open `def` (§0.2(b)) |
| **V8 §5.2 / §10 (append/union lemma absent)** | **stands.** Still absent; `[A293]` does not supply it (§7.4) |
| **V8 §5.3 (family-relative scope for `[A292]`)** | **generalises to `[A293]`** (§7.3) — "the eight" is not "all" |

### 11.2 New items

- **V9-C1 (new instance of V7-C1, prose defect in a passing module):** `[A293]`:92–95 claims `all_true_of_list_all` is "the same lemma whose absence was the named defect of round 24's `S86`". **False.** It is a `List.all` lift. Any draft must not inherit the sentence, and `[A292]`:85's identical claim stays corrected per V8 §5.2.
- **V9-C2 (narrowing of V8 §2.4, improving provenance):** `P = 2…12` is **not** "imported" in this build — `PeriodicWordSmall.olean` and `PeriodicWordCheck12.olean` are absent (measured: only `PeriodicWordCheck8.olean` exists), and `[S90]`:27–28 re-derives the range from `[PWE]` with its own gate record. V8 §2.4's *grade* **[K]** is unchanged; the *citation* must point at `[S90]` now.
- **V9-C3 (`[R136]`'s target is a published open gate):** `r136_rank_one_envelope_unconditional_open` (`[R136]`:241) = `[R91].Rank1UndirectedGate` (`:435`) quantified over all `s N u v`. Two rounds (135, 136) on its conditional slices. Any draft must cite `[R91]`, not present it as a fresh gap.
- **V9-C4 (`[R136]` §2 overlaps `[R96]`):** two of twelve theorems restate `[R96]`:126/:138; the three axiom-free theorems are two re-derived witnesses + one repackaging. Count **four** new theorems, not twelve.
- **V9-C5 (`[B148]`'s open `Prop` is outside its own audit):** 22 prints cover 22 theorems; `b148_wrapping_run_word_open` (`:371`) is not printed, unlike `[S91]`/`[S92]` which do print theirs. Bookkeeping asymmetry, not a trust defect — but it means `[B148]`'s "printed/total = 22/22" is *theorems only*, and a reader counting `def`s gets 23 declarations.
- **V9-C6 (`[S90]` chunk docstrings are off by one):** 72 chunks labelled "of 71". Cosmetic; measured counts (72 defs, 72 theorems, 71×24+23 literals) are correct.
- **V9-C7 (`[S90]`'s budget numbers disagree with the campaign log's):** module `~1.22 GB` @ 24 words / `~1.50 GB` @ 48 / OOM @ 64; log `1.40 GB` peak / 48-word OOM. Both unverifiable here; **attribute each to its source** and do not average them.
- **V9-C8 (`[CI91]`'s md5 no longer matches its gate record, twice over):** the source was edited at 02:51 (same 2,883 lines) and again at 02:55 (**2,803 lines, −80**) after the 02:49 gate, with no new gate and no `.olean` at any revision. The failure is recorded but **not reproducible from the recorded md5**, and an ungated 80-line reduction is indistinguishable from a silent truncation without the stated diff. §9.3
- **V9-C9 (`wall=0s` is a harness artefact, not a verdict):** `scripts/gate_md5_stable.sh:8/11` computes `wall` as `date +%s` differences, so any sub-second build records `wall=0s`. `[S92]` and `[A293]` both do — and both have `.olean` mtimes **after** their source mtimes (measured), so both really built. The campaign's standing "discard `wall=0s` gates and re-gate" rule (`[C]` §P2) is therefore **the right instinct applied to the wrong discriminator**: the cheap check is `ls -la <Module>.olean` vs `<Module>.lean`, not the `wall` field. Two of six round-26 modules are affected, so the rule as written would have discarded two passing modules.

---

## 12. Zenodo / GitHub Release readiness — checklist only, nothing executed

Target: concept DOI **`10.5281/zenodo.24973140`** (auto-tracks the latest release; the v0.1.1 sibling `10.5281/zenodo.24973141` is recorded in `[C]`). **Verdict: not reachable on this round's artifacts.** No deposit, no upload, no API call was made by this lane, and none may be made by a lane.

### 12.1 The campaign's own bar, and where rounds 26–27 sit

`[C]`'s standing bar (quoted, not line-cited): a release needs **a family *assembly* theorem**, **or a closed word-level Front B′ statement**, **or family 17 at its full fine total plus master**.

| bar item | status after §2–§9 | met? |
| :--- | :--- | :-: |
| a family assembly theorem | family 17: 12/72; master + drift bound **[O]**; `[CI91]` **[F]** | **no** |
| a closed word-level Front B′ statement | `b148_wrapping_run_word_open` **[O]**; port tier retired | **no** |
| family 17 at full fine total plus master | 12/72, no `pred86 ↔ pred90` bridge, no repair | **no** |
| the seam input discharged | **[O]** in `[S89]`, `[S91]`, `[S92]`; one route *proved dead* | **no** |
| the `P ≤ 26` census promoted to **[K]** | `[S90]` refuses; completeness **[O]** | **no** |

**Nothing in this delta clears the bar.** Every round-26/27 module is a partial, a reduction, a finite classification, a proved dead end, or a failure — which is what a *delta draft* is for.

### 12.2 Additional requirements for a v-next deposit (unordered checklist)

| # | requirement | present? | evidence / gap |
| :-: | :--- | :-: | :--- |
| R1 | **LRAT/LPR objects** for the six box-relative Daytona UNSAT verdicts | **absent** | round-27 digest re-confirms: no `*lrat*`/`*lpr*`/`*.proof` in the archive |
| R2 | an **identified CaDiCaL build** for the two 16-byte `P64`/`P74` verdicts | **absent** | `grep -ic version` = 0 on both |
| R3 | promotion of the six passing modules into a canonical audit (`v2.4`+1) at 100 % print coverage | **absent** | `grep -rl` over `scratch-codex/audit-v24/` returns nothing for all six |
| R4 | a **Lead-gated reproduction manifest** for the round set | **absent** | `[C]` records it as a prerequisite, not built |
| R5 | a fix to the summary generator's axiom-row handling | **not done, did not fire** | §0.2(d): all six summaries match their logs this round; the `[GR135]` hazard is unclosed but not active |
| R6 | a `pred86 ↔ pred90` bridge before any family-17 fraction is quoted | **absent** | §8 |
| R7 | **independent cross-model review** of the six modules | **absent** | this delta is a one-model restatement pass: md5s, line numbers, counts, gate fields and print coverage re-verified; **no proof re-derived** |
| R8 | the Daytona D-list (D3, D4, D5, D7, D13) fixed or explicit | **partly** | digest re-verifies the two surviving prose defects |
| R9 | a decision on whether the preprint quotes `[CENS]` (**[E]**) at all, and with what label | **absent** | V7 §4.2 supplies the wording; no draft assembles it |
| R10 | Zenodo metadata, version bump, DOI chain (`24973140` → next sibling) | **not started** | **must not be started by a lane**; release is a Lead action |
| R11 | **a decision on `[CI91]`**: repaired-and-gated, or split-and-gated, or dropped | **absent** | §9.3 — a repair is in flight; a repair is not a result |

### 12.3 The three nearest-to-ready items, named so the checklist is not vacuous

- **`[A293]`'s `n = 10` classification** is complete, both-directions, has two *independent* proof routes, four other-side witnesses, and an inhabited family. Release-grade **as a finite, family-relative classification** — and it says so in its own scope.
- **`[S90]`'s `P ≤ 12` negation** is release-grade **[K]** on its own: six unconditional emptiness theorems, in-tree, 100 % printed.
- **`[S92]`'s `visit_B1_exact`** is a clean unconditional identity with a non-vacuous instantiation (`stdHighwaySE`) — release-grade as a lemma, not as a seam result.

None suffices alone, and this file does not attempt the deposit.

---

## 13. What a referee would reject — fourteen sentences that should not survive review

1. **"`P ≤ 22` is empty."** No: `P = 22`'s affordable half is kernel; completeness is `[O]`. The only defensible sentence is *"the reduction completeness→emptiness is kernel and the survivor scans at `P = 18, 20, 22` are kernel-checked."*
2. **"`[S90]` proves 100 theorems about the census."** No: 72 of the 100 prints are chunk leaves of one finite check over 1,727 masks. Count one check.
3. **"The memory budget shows 1.40 GB."** No: the module says ~1.22 GB at 24 words and ~1.50 GB at 48; the 1.40 figure is the campaign log's, and neither is checkable by any gate. Cite one, attribute it.
4. **"The seam is refuted."** No: the seam is not even known to be instantiable; `[S91]` kills a *route*, and proves that as a theorem.
5. **"`[S91]` shows the residual word is off the even-midpoint."** No: for `m ≥ 4` **if a residual word exists**; at `m = 2, 3` the same iff puts it *on* the midpoint.
6. **"The layer balance iff `m/2 = 1` is a theorem about the highway."** No: it is conditioned on `ResidualGapThree`, a hypothesis with no known inhabitant.
7. **"`[S92]` closes the seam counting problem."** No: five of its eleven theorems are residual-conditional and the sharp value needs `BotOccupied`; three lanes name the same missing input.
8. **"The rank-1 envelope is a new open problem."** No: it is `[R91].Rank1UndirectedGate`, published open, and `[R96]` already proved the two sufficient regimes `[R136]` restates.
9. **"`c = 1` is optimal, so the port voltage descends in unit steps."** No: the potential is `rightCount − leftCount`, whose unit step *is* the definition; and `pvUpTo` — the port-system quantity — appears **0 times**.
10. **"`[CI91]` closes the remaining family-17 classes."** No: `EXIT=1`, 0 of 71 printed, no `.olean`. It is the round's one failure.
11. **"`CaseI91` has 71 theorems."** No: it has 71 *declarations in a file that does not compile*. Nothing was checked.
12. **"Every `n = 10` block is uncuttable."** No: eight externally-sourced survivor blocks, four cut positions, and the module says so.
13. **"`[A292]`/`[A293]` supply the lemma `S86` lacked."** No — and `[A293]`:92–95 says exactly that, which is the defect. A `List.all` lift is not a composition rule; the append/union lemma is still absent.
14. **"All six gates passed, so the round landed."** Half of them record `wall=0s`, one is off by one in its own docstrings, one's open `Prop` is outside its audit list, and the seventh module was clean and printed **nothing**. `EXIT=0` alone is decoration; the gate is three-part.

---

## 14. Explicit UNVERIFIED list — do not quote these as established

1. **The memory budget in §2.5** (`~0.96 / ~1.22 / ~1.50 GB`, 64-word OOM, storage `~0.22 / ~0.05 GB`). Docstring prose; no gate records a peak. I ran nothing.
2. **Whether the campaign log's `1.40 GB` / `48-word OOM` and the module's `~1.50 GB` / `64-word OOM` describe the same measurement.** They cannot both be exact; I did not adjudicate. §2.5(iii), §11.2 `V9-C7`.
3. **The relation between `[CENS]`'s `P ≥ 27` and V8's `P ≥ 28`.** `[CENS]`:15 says "`P ≥ 27`, i.e. `P ≥ 28` since consistency forces `P` even"; the round-27 log quotes the pre-parity form. **The floor is `P ≥ 28`**, and any quotation of `P ≥ 27` as the floor is a weakening, not a refinement.
4. **That `[S91]`'s `ResidualGapThree` has no inhabitant.** "None known" is measured (census 0 of 134,217,664 for `P ≤ 26`; first certified word at `P = 104`, span 10). Absence of an inhabitant is not proof of emptiness.
5. **That `A232.allEightCutFree10` is the complete `n = 10` cut-free survivor set.** `[A293]`:12–16 attributes it to the records of `a224_n10_survivors.jsonl` with `"cuts": []`. I read the attribution; I did not re-run the census.
6. **That the `[CI91]` repair (round-27 P7) will succeed, or what it changes.** The source moved twice after its only gate (02:49): 02:51 (same length) and 02:55 (**2,803 lines, −80**); no new gate, no `.olean`. **Which declarations were dropped or rewritten is unverified** — I did not diff, because an ungated diff is not evidence. §9.3.
7. **`[CI91]`'s root cause.** The defeq-explosion diagnosis is the **Lead's** (from `[C]`), with a 0.95 s import probe cited there. I ran no `lean`, no bisect.
8. **The provenance of `wall=332s / 5s / 6s / 1s / 0s / 0s`** as measurements of a 2-slot `flock` queue. Nothing here depends on them (§11.2 `V9-C9`).
9. **Which `lean` binary and which host ran any of the six gates.** The summaries carry no command line; `[GATE]` pins `/usr/local/bin/lean`, and the binding is by field format only.
10. **That `[R136]`'s exhaustive/randomised search is reproducible.** `[R136]`:59–61 cites "an exhaustive 3×3 to `N = 150`" and "300,000 random finite patches to `N = 400`"; I read the claim and did not run or find the script.
11. **Any authorship/attribution** beyond "round-26 lanes P1–P7" as recorded in `[C]`'s round-26/27 gate sections.

---

## 15. Delta to V6 §4's open list — nothing closes, three entries sharpen

| V6 §4 item | status after V9 |
| :--- | :--- |
| 1. the midpoint class, `slack = 0`, `EvenMidpointWordOpen` | **still open.** V9 adds: the residual word's layer balance is *pinned* by the census (§3.1), so the seam cannot supply it; `[R91]`'s rank-1 gate is a *different* open class and stays open (§5) |
| 2. span-6 emptiness | **still open, and now known to be unreachable by one whole family of routes.** Three lanes reduce it to `BottomSheetDisplacement` + run monotonicity + `BotOccupied`; §3 proves the structural-comparison route cannot be closed. No discharge, one proved dead end |
| 3. Front A at `n ≥ 194` | unchanged. V9 reaches `n = 10` (§7), still not about the ant |
| 4. Front D, 16th family, family 17 | **narrows negatively**: family 17 stays at **12/72**, the remaining 60 have no compiled module (`[CI91]` **[F]**), `cap86` stays **[E]**, and the `pred86 ↔ pred90` bridge is still absent. Family 16's three open assembly `Prop`s untouched |
| 5. Daytona CaDiCaL version missing; no LRAT/LPR object | **unchanged** — round-27 digest re-confirms, four consecutive zero-new-data rounds |
| 6. disjointness of the `q = 4` / `q = 5` objects | unchanged |
| 7. family 14 is Class-B (`-M1875` only) | unchanged |
| 8. `Structural91/92/94` audit status | unchanged |

**Two new open items this round's reading introduces (to-dos, not results):** (1) **the `wall=0s` discriminator** (`V9-C9`) — the standing rule discards passing modules; replace it with an `.olean`-mtime check, or gate the harness; (2) **the `[CI91]` decision** (`R11`) — repair, split, or drop, and in every case with a *new* gate record and a stated diff, because the current failure is not reproducible from its own md5.

---

*End of delta v9. Delta draft only: nothing submitted, nothing archived, nothing released, no DOI touched, no tag cut.*
