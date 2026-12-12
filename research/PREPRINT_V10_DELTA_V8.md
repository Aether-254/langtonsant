# Preprint v10 — delta v8 (against canonical Audit **v2.4**; builds on delta v7)

**Status: DELTA DRAFT — this is not a release.** No preprint posted, no tag cut, no GitHub Release, no Zenodo deposit, no PDF built, no venue chosen, no priority claim staked. **Nothing here has been submitted or archived anywhere**, in any form, by anyone. No publishing API, no `zenodo`, no `gh`, no `git push` was invoked by this lane.

**Additive to v7, not a replacement.** `research/PREPRINT_V10_DELTA_V7.md` stays operative for `[S85]`/`[B145]`/`[CENS]`. V8 adds six sections (§2–§7, one per round-25 module) plus a readiness checklist (§9) and a corrections list (§10), and **retracts nothing of V7's except the items enumerated in §10**. The canonical aggregate **v2.4 = `343` modules / `224,231` lines / `9,121` theorems / `2,060` axiom-free** is **unchanged, canonical, untouched**: none of the seven modules appears in `scratch-codex/audit-v24/` (`grep -rl` returns nothing for all seven), so none is in the v2.4 count.

**Scope tags — the whole point of this delta.**

| tag | meaning | established by |
| :--- | :--- | :--- |
| **[K]** | kernel theorem | `EXIT=0` + that theorem's `#print axioms` line in a gate record |
| **[K0]** | kernel theorem, **axiom-free** (`does not depend on any axioms`) | same |
| **[KD]** | kernel theorem whose *content* is a finite `decide` (closed numerals / a literal list) | same |
| **[O]** | **open** `def … : Prop`; no proof exists | it is a `def`, never a `theorem` |
| **[E]** | external computation (Python/BFS), **outside the kernel** | a report, not a theorem |
| **[P]** | port-system / abstract-integer tier, **not** a `Nat → Bool` word | a `PortSystem` record |

**No new mathematics of mine.** Every claim restates a named declaration (file + line), a named gate record, or a named report. The only arithmetic is counting: literal-list lengths (§2.2), `#print axioms` commands (§0.2), one `def`'s disjuncts (§7.1) — each reproducible by the command in its footnote.

**Write discipline.** Only two files created: this one and `research/ROUND26_DAYTONA_DIGEST.md`. **No `.lean` file was written, edited, reformatted or compiled**; **no `lean`, `lake`, `lake build`, `pdflatex` was run**; `SingleBlackEarly`/`SingleBlackFull` were not named. Only `ls`, `wc`, `stat`, `md5sum`, `grep`, `sed`, `diff`, `find` and one read-only `python3` counter were used.

---

## 0. Source key — every key resolves to an absolute path

### 0.1 The seven round-25 modules

| key | absolute path | lines / bytes | md5 (measured here) | = round-25 gate? |
| :--- | :--- | ---: | :--- | :-: |
| `[S87]` | `/root/langtonsant/scratch-codex/persist-b/S87PrunedEnvelopeKernelNoWords.lean` | 2,815 / 60,717 | `3e8ba85f7980e20e36e8281907c432f9` | **yes** |
| `[S88]` | `/root/langtonsant/scratch-codex/persist-b/S88SeamUnconditionalAttemptA.lean` | 240 / 11,117 | `f8d5e6bc0e8817182df7c85875e6f399` | **yes** |
| `[S89]` | `/root/langtonsant/scratch-codex/persist-b/S89SeamCountingAttemptB.lean` | 339 / 17,141 | `4611cb2a50cd22ec27c85608695d27e9` | **yes** |
| `[B147]` | `/root/langtonsant/scratch-codex/persist-bprime/B147MidpointRefutationFamily.lean` | 448 / 21,097 | `97d1641f446d508546214f6e4c7f7ffb` | **yes** |
| `[A292]` | `/root/langtonsant/scratch-codex/persist-a-width/A292WidthEightCutClassification.lean` | 245 / 11,473 | `bef20884350d0f1ccee7e27c876b2823` | **yes** |
| `[R135]` | `/root/langtonsant/scratch-codex/persist-c/Round135RankUsedFiniteBound.lean` | 440 / 22,183 | `50b0525af27031c021ed93962e63e553` | **yes** |
| `[CI90]` | `/root/langtonsant/scratch-codex/persist-d/CaseI90SeventeenthFamilyExtend.lean` | 984 / 67,906 | `e784eed1c730c6604c34558ba8ac1fe1` | **yes** |

All seven md5s were recomputed with `md5sum` and equal the `md5_before`/`md5_after` pair of each round-25 `.summary` (stable=yes ×7). This is the only provenance claim here not resting on a docstring. Imports cited below: `[TD]` = `TwoCellDiagonalExtremal.lean` (`:1688`, `:1691`, `:1699`); `[S45]` = `persist-b/S45*.lean` (`sh_botLayer`); `[CENS]` = `research/BP143_CONSISTENCY_CENSUS_ROUND24.md`; `[F8]` = `research/FAM17_CAP_BFS.md`; `[C]` = `research/CAMPAIGN_STATE.md`, cited **by quoted sentence, never by line number** (append-only log).

### 0.2 Gate records and the counting discipline

| key | round-25 record | gate line |
| :--- | :--- | :--- |
| `[G87]` | `S87PrunedEnvelopeKernelNoWords.summary` | `EXIT=0 wall=187s lines=2815 errors=0 memcap=0 forbidden_source=1` |
| `[G88]` | `S88SeamUnconditionalAttemptA.summary` | `EXIT=0 wall=4s lines=240 … forbidden_source=2` |
| `[G89]` | `S89SeamCountingAttemptB.summary` | `EXIT=0 wall=2s lines=339 … forbidden_source=0` |
| `[GB147]` | `B147MidpointRefutationFamily.summary` | `EXIT=0 wall=45s lines=448 … forbidden_source=2` |
| `[GA292]` | `A292WidthEightCutClassification.summary` | `EXIT=0 wall=1s lines=245 … forbidden_source=2` |
| `[GR135]` | `Round135RankUsedFiniteBound.summary` **and `.lean.log`** | `EXIT=0 wall=1s lines=440 … forbidden_source=1` |
| `[GCI90]` | `CaseI90SeventeenthFamilyExtend.summary` | `EXIT=0 wall=10s lines=984 … forbidden_source=2` |
| `[RAWDIR]` | `research/gate-logs-2026-12-09-round26/` | one **0-byte** `S87….lean.log`, mtime `2026-12-10 01:50`. **An empty log is not a gate record**; used nowhere below |
| `[GATE]` | `scripts/gate_md5_stable.sh` | md5-before/after runner (unchanged from V7 §2.5) |

`#print axioms` accounting, measured here. **cmd** = lines matching `^\s*#print axioms`; **text** = every string occurrence (difference = docstring mentions, i.e. V6 §3.3 F1's +1 defect).

| module | cmd | text | diff → docstring line | distinct | **axiom-free distinct** |
| :--- | ---: | ---: | :--- | ---: | ---: |
| `[S87]` | 56 | 57 | +1 → `[S87]`:104 | 56 | **1** (`checkConsistentWord_eq_prunePrefix`) |
| `[S88]` | 3 | 4 | +1 → `[S88]`:71 | 3 | **0** |
| `[S89]` | 7 | 7 | 0 | 7 | **3** = 2 theorems + 1 `def : Prop` |
| `[B147]` | 31 | 32 | +1 → `[B147]`:63 | 31 | **0** |
| `[A292]` | 17 | 17 | 0 | 17 | **3** (all `decide` leaves) |
| `[R135]` | 28 | 28 | 0, but `:392–405` and `:426–439` are **the same 14 commands twice** | **14** | **4** |
| `[CI90]` | 10 | 10 | 0 | 10 | **1** — `pred90`, a **`def`** ⇒ **0 axiom-free theorems** |

Reproduce: `for F in <files>; do grep -cE '^[[:space:]]*#print axioms' $F; grep -c '#print axioms' $F; done`.

**Three counting traps, settled once here.** (a) A `def : Prop` printed by `#print axioms` is **not** an axiom-free theorem — it reports that the *statement* uses no axioms, true of every `Prop` definition (V7 §2.5); this decides `[S89]` (3 → **2** thms) and `[CI90]` (1 → **0**). (b) `[R135]` prints its 14 targets twice, so `grep -c` = 28, distinct = 14, axiom-free = **4**. (c) `forbidden_source` is a text grep on prose, not a trust claim (V7 §2.4(d)): measured hits are `[S87]`:102, `[S88]`:52–53, `[B147]`:52–53, `[A292]`:28–29, `[R135]`:83, `[CI90]`:22–23 — every one a docstring line that **lists what is absent**; `[G89]` reports `0`.

---

## 1. What changed since v7 — seven additions, four status updates, zero retractions

| § | module | addition | grade | why it is new |
| :--- | :--- | :--- | :--- | :--- |
| §2 | `[S87]` | pruner + master reduction, and the **negative** answer to lane P1's brief | **[K]** + 2 **[O]** | V7 §4.2 recorded this lane "in flight"; now shipped, and it did **not** convert the census into a theorem |
| §3 | `[S88]` | seam **elimination rule**; the **honest negative** | **[K]**; **[KD]** | first module naming both seam inputs as hypotheses and concluding `¬ ResidualGapThree`; plus a refutation whose side conditions are **inhabited** |
| §3 | `[S89]` | **counting route**: seam-layer identification, run-law reduction, closed-form census | **[K]** + **[KD]** + **[O]** | independent second route; reduces the seam to a run-length law and names it |
| §4 | `[B147]` | one point → **one-parameter family** `∀ k > 0`, `(m,P) = (2k,104k)` | **[K]** | V7:355/486's "one point" is now dated |
| §5 | `[A292]` | exhaustive `n = 8` cut classification, three rows | **[KD]** + **[K]** | round 24 ruled out only cut location 2; all three now decided, both surviving halves **realized** |
| §6 | `[R135]` | first Front-C bound whose proof **consumes** `hr` | **[K]** | round 24's `Round134` ignored `hr`; that defect is closed, its residue stated |
| §7 | `[CI90]` | 12 more family-17 fine step closures, both halves each | **[K]** | 12/72 fine classes, up from 0/72 |

**Four status updates to V7's text** (§10): V7:355/486 downgraded; V7:402–407 dated; V7:512–514 and V7:514–516 **closed**. V7:105 carries one real error (§10 V7-E1). V7 §4.2/§4.3/§4.4 are untouched and not re-argued.

---

## 2. Front B — `[S87]`: the census stops at the kernel boundary

### 2.1 Commissioned vs delivered

Lane P1's brief (`[C]`, round-25 table): "upgrade the `P ≤ 26` census **from evidence to theorem** via a proved pruning-soundness lemma + `decide` over ~10³ survivors". `[S87]` delivers four kernel lemmas and half of the emptiness proof, then refuses the conclusion — its own headline (`[S87]`:66–77) is "the completeness obligations, stated OPEN".

| step | declaration | line | content | grade |
| :--- | :--- | --: | :--- | :--- |
| pruner | `prunePrefix` | `[S87]`:128 | `candidateGeom` ∧ first `k` colour-law phases | `def` |
| pruner soundness | `pruning_sound` | `[S87]`:138 | `k ≤ P → checkConsistentWord P w = true → prunePrefix P k w = true` | **[K]** `[propext, Quot.sound]` |
| scanners | `checkNoWords` / `checkNoWordsMasks` | `[S87]`:203, `:215` | `List Bool` / mask-indexed scans | `def` |
| scan soundness | `checkNoWordsMasks_sound` | `[S87]`:219 | passing scan ⇒ every listed mask inconsistent | **[K]** |
| **master reduction** | `s87_master` | `[S87]`:265 | `k ≤ P` → `survivorComplete P k survivors` → `checkNoWordsMasks P survivors = true` → **`∀ w, ¬ ConsistentWord P w`** | **[K]** `[propext, Quot.sound]` |

`s87_master` is the load-bearing content: the exact lemma turning "survivor list complete **and** all survivors inconsistent" into emptiness of the period. Its hypotheses are named, not smuggled — `survivorComplete` (`[S87]`:259) is `∀ c, c < 2^P → prunePrefix P k (maskWord c) = true → c ∈ survivors`.

### 2.2 The materialised survivor lists — the numbers a paper may quote

Two literal lists for `prunePrefix P 8`: `survivors18` (`[S87]`:816; chunks `_c0…c9`) and `survivors20` (`[S87]`:2541; chunks `_c0…c31`). **Measured here** by counting each chunk's literal entries with a read-only `python3` regex pass:

| list | chunks | literal masks | `2^P` | proportion |
| :--- | ---: | ---: | ---: | ---: |
| `survivors18` | 10 | **473** | 262,144 | 0.18 % |
| `survivors20` | 32 | **1,504** | 1,048,576 | 0.14 % |

Both agree exactly with the module header (`[S87]`:34–36). The `decide` half is 42 chunk theorems — `s87_s18_c0…c9_inconsistent` (`[S87]`:820–870), `s87_s20_c0…c31_inconsistent` (`[S87]`:2545–2700) — glued into `s87_s18_survivors_inconsistent` (`:870`) and `s87_s20_survivors_inconsistent` (`:2705`), both **[KD]** `[propext]`. So the brief's "~10³ items" is **1,977 decided literals**, kernel-checked.

**Do not count the 42 chunk lemmas as 42 results.** `[G87]`'s 56 printed targets decompose as **42 chunk leaves** + **2 scan-gluing theorems** + **10 structural declarations** (`checkConsistentWord_eq_prunePrefix`, `pruning_sound`, `prunePrefix_congr`, `checkConsistentWord_congr`, the two scan soundnesses, `bitsOf_listWord`, `checkConsistentWord_listWord_bitsOf`, `checkNoWordsMasks_eq`, `s87_master`) + **2 conditional discharges** = 56. The campaign log's "56 `S87`" inside "139 genuine new theorems" is a **print** count, not a theorem count.

### 2.3 The two open halves, and what would close them

| obligation | line | content | why not decided here |
| :--- | --: | :--- | :--- |
| `s87_complete_18` | `[S87]`:2717 | `survivorComplete 18 8 survivors18` | the `2^18` sweep; `[S87]`:60–64 records that a **single 256-word block** OOMs at `-M1536` (measured) |
| `s87_complete_20` | `[S87]`:2722 | `survivorComplete 20 8 survivors20` | the `2^20` sweep; strictly larger |

and the headlines are `def`s: `s87_no_consistent_word_18 : Prop` (`[S87]`:2731) and `…_20 : Prop` (`:2736`), both **[O]**, with kernel conditional discharges `s87_no_consistent_word_18_of_complete` (`:2743`) and `…_20_…` (`:2749`) — the honest form "if completeness then emptiness". Nothing is assumed anywhere.

**Consequence, as a narrowing of V7 §4.2:** `P ≤ 26` has **not** moved from [E] to [K]. What moved: the *reduction* completeness→emptiness is kernel, and two of the twenty-one census periods (`P = 18, 20`) have their **affordable half** kernel-checked. The floor `P ≥ 28` (V7 §4.1) still rests on `[CENS]` = [E].

### 2.4 `[S87]`'s kernel region, its holes, and its non-vacuity note

| `P` | covered by | grade |
| :--- | :--- | :--- |
| all odd `P` | `ConsistentWord.even` (imported) | **[K]** |
| `2, 4, 6, 8, 10, 12` | `PeriodicWordCheck*` / `PeriodicWordSmall.no_consistent_word_small` (imported) | **[K]** |
| `18, 20` | survivor scan **[KD]**, completeness **[O]** | mixed |
| `22, 24, 26` | **no survivor list materialised** (`[S87]`:79–81 says so) | [E] only |
| `≥ 28` | unexamined by module and census alike | — |

**Scope limit, final form:** `[S87]` does **not** prove `s87_no_consistent_word_18`. It proves emptiness follows from a completeness statement it cannot check. A paper sentence covering `P ≤ 26` must still be a computed census (V7 §4.2), at best strengthened to "the reduction is kernel and the two largest census periods have their survivor scan kernel-checked". On non-vacuity the module applies the campaign's rule correctly (`[S87]`:83–92: the headlines are "not vacuously true" because `ConsistentWord 18 w` has no known inhabitant and the first known consistent word is at `P = 104`) — a `¬∃` whose negated hypothesis is uninhabited is not evidence, and `[S87]` declines to present it as such. Contrast §3.2, where the counterexample **is** inhabited.

---

## 3. Front B — `[S88]`/`[S89]`: two routes, one honest negative, no discharge

Both attack `BP138.seam_single_nonwrapping_run m P w u`: only the `B + 1` phases strictly before `s₆ = nextPhase⁸ u` are `s₀, s₂, s₄`. Both fail to discharge it for `m ≥ 3`, and both say so.

### 3.1 `[S88]` — the elimination rule: a composition, not a discharge

`s88_residual_gap_three_false` (`[S88]`:155), **[K]**, axiom base `[propext, Classical.choice, Quot.sound]`:

```
(hm3 : 3 ≤ m) → ConsistentWord P w → wordDrift P w = diagDrift m →
(hs0_white : ∀ u v, Branch3B6Corridor P w u v → w (nextPhase P (nextPhase P u)) = false) →
(hseam    : ∀ u v, Branch3B6Corridor P w u v → seam_single_nonwrapping_run m P w u) →
¬ ResidualGapThree P w
```

Both frontier inputs appear **as hypotheses in the statement**; the proof is the assembled reduction `S75 → BP129 → BP134C → BP138 → BP134P` plus the private helper `lower_en_gate_exists` (`[S88]`:108, extracted from `BP134C.gap_three_gate_coordinates`). The lane's remark (`[S88]`:22–26) that `S84`'s `.olean` is absent and the chain was re-assembled locally is **unverified here** (§11.1).

**Scope limit — the sharpest in this delta.** The conclusion is `¬ ResidualGapThree P w`, and no consistent diagonal **span-6 residual** word is known to exist: `[CENS]` finds 0 consistent words for `P ≤ 26`, the first known one is `P = 104` (span 10, `[S88]`:39–41), and Front B's own difficulty is that the residual class may be empty. By V7 §4.4's rule this is a **conditional** elimination rule whose antecedent set is **not known to be inhabited**. Quote it as "if both seam inputs hold on a span-6 residual word, the residual is false" — never as evidence that the seam input is true, false, or even instantiable.

### 3.2 `[S88]` — the honest negative, and why it must not be inflated

`s88_seam_refuted_stdHighway` (`[S88]`:211), **[KD]**: `¬ seam_single_nonwrapping_run 2 104 stdHighwaySE 82`, decided on the concrete word with `botLayer 104 stdHighwaySE = -1` (`[S45].sh_botLayer`, quoted `[S88]`:215) and the closed numerals `84, 86, 88`; the violating phase is `j = 0` with `s₆ = nextPhase⁸ 82 = 90`. The witness is genuinely consistent (`s88_stdHighway_consistent_witness`, `[S88]`:227 = `[TD]`:1691), so the negated hypothesis **is inhabited** — a non-vacuous refutation, unlike `no_midpoint_P8` (V7 §2.2) and unlike `[S83E]`'s cell (V7 §4.4).

**Two scope limits, both stated by the module (`[S88]`:200–208):** (1) it is `m = 2`, `P = 104`, **span 10** — *not* the `m ≥ 3`, span-6 regime the campaign chases; `BP138.lane_collapse_m_eq_two` already shows `m = 2` loses the `s₂`/`s₆` lane separation, so this counterexample lives **inside the regime the campaign has already excluded**; (2) it refutes the **bare, hypothesis-free** `Prop` — it does not refute the `m ≥ 3` span-6 claim and does not tell the campaign to stop.

`[S88]` prints **3 targets, 0 axiom-free** (`[G88]`: all three `[propext, Classical.choice, Quot.sound]`). Any brief reading "3 genuine axiom-free" off three prints is wrong by 3 (§10, V7-C2).

### 3.3 `[S89]` — route B, and the exact missing input

| declaration | line | content | grade |
| :--- | --: | :--- | :--- |
| `s89_layer_B1_phi_B1` | `[S89]`:112 | on a span-6 residual word, `layer = B + 1 ⇒ Phi = B + 1` — the arithmetic bridge from the `layer`-form seam input to the `Phi`-form `BP130` machinery | **[K]** |
| `s89_layer_B1_subset_bottom_run` | `[S89]`:139 | every `B + 1` phase lies on the single forward run `nextPhase P v → ⋯ → e`: `∃ n ≤ d, k = nextPhase^n (nextPhase P v)` | **[K]**, with the run length `d` (`Nat.repeat (nextPhase P) d (nextPhase P v) = e`) **carried, not discharged** |
| `s89_seam_census_identity` | `[S89]`:175 | `lS − lN = m`, `rE = rW + m`, `rN = rS`, `lE = lW`, `totalLeft = m + 6`, `totalRight = 4N + m − 6`, `P = 4N + 2m` | **[K]** |
| `s89_decide_crosscheck_table` | `[S89]`:283 | 17 closed-numeral conjuncts, `m ∈ {3,4,5,6}`, `N = 5` | **[KD]**, **[K0]** |
| `s89_std_highway_witness` | `[S89]`:309 | `ConsistentWord 104 stdHighwaySE ∧ wordDrift = diagDrift 2` | **[K]** |
| `s89_arithmetic_witnesses` | `[S89]`:317 | 7 closed-numeral conjuncts | **[KD]**, **[K0]** |
| `s89_seam_unconditional_open` | `[S89]`:263 | the unconditional `m ≥ 3` seam statement | **[O]**, a `def : Prop` |

**The reduction, plainly.** `s89_layer_B1_subset_bottom_run` turns the seam input into a *run-order counting* problem: it holds iff the run's `B + 1` arrivals with `stableTime < stableTime s₆` are exactly `{s₀, s₂, s₄}`. The one hypothesis the module does not supply is the run length `d` with `Nat.repeat (nextPhase P) d s₀ = e` — the staircase-length / `BottomSheetDisplacement` law, named verbatim at `[S89]`:44–50 and `:52–59`, not hidden in a generic lemma. That is the shape V6's schema-inflation rule demands.

**Two things `[S89]`'s numbers are not:** (i) the `decide` cross-check is **numeral-only**, no `Nat → Bool` word appears (`[S89]`:270–278); (ii) the witnesses inhabit the *word class* (`stdHighwaySE`, period 104), **not** the `m ≥ 3` span-6 corridor, for which no word is known (`[S89]`:300–305).

### 3.4 The two routes agree, and agreement is not a discharge

`[S89]`'s closed forms are consistent with `[S88]`'s hypotheses: `lE = lW = 2` is exactly what `s89_layer_B1_subset_bottom_run` takes as `hlE`/`hlW` (`[S89]`:145–146), and `lN = 1` appears in both (`[S89]`:267 and `[S88]`'s corridor data). Nothing contradicts anything. But two routes stopping at the same named missing law are **two measurements of one bottleneck, not a proof**. Correct sentence: *"the `m ≥ 3` seam input is now reduced, by two independent routes, to (a) a run-length/staircase law and (b) the `s₀`-white subcase; neither is discharged."*

---

## 4. Front B′ — `[B147]`: one point becomes one ray; the class stays open

### 4.1 The theorem that dates V7's headline

`b147_highway_pow_refuted` (`[B147]`:370), **[K]**:

```
∀ k > 0: ConsistentWord (104 * k) stdHighwaySE
       ∧ wordDrift (104 * k) stdHighwaySE = diagDrift (2 * k)
       ∧ (2 * k) % 2 = 0
       ∧ ¬ EvenMidpointLayerBalance (2 * k) (104 * k) stdHighwaySE
```

V7:355 ("at `(m,P) = (2,104)`, on one word") and V7:486 ("One word, one point") are **dated**: the refuted set is the ray `(m,P) = (2k, 104k)`, i.e. `P = 52m` for every even `m > 0`, at the standard-highway word. **Correct V8 sentence:** *"Every positive period-power of the standard 104-step highway — `(m,P) = (2k, 104k)`, all `k ≥ 1` — is a consistent even-`m` diagonal word off the layer-balance midpoint."*

### 4.2 How it is proved — structure, not enumeration

Five period-scaling lemmas, all **[K]** and all `[propext, Quot.sound]` (i.e. **`Classical.choice`-free**): `b147_inDir_add_period` (`[B147]`:158, `inDir w (n+q) = inDir w n` under `ReadPeriod q w` + restored heading); `b147_outDir_add_period` (`:166`, same for `outDir`); `b147_transCount_add_period` (`:176`, `transCount (q+r) = transCount q + transCount r`); `b147_transCount_mul_period` (`:189`, `transCount (q·k) = k · transCount q`); `b147_leftCount_mul_period` (`:205`, `leftCount (q·k) w a = k · leftCount q w a`).

So each `104`-block repeats its east/north left-turn census, hence `lE = lN = 11k` while `m/2 = k ≥ 1`, for every `k`. Only the base census `lE = lN = 11` is decided (`b147_leftCounts_m2`, `[B147]`:228). Architecture: one decided base case + one structural lift — not `k` decided cases.

### 4.3 The finite inventory — 5 rows, 2 functions, 1 orbit, 1 ray

`certifiedWords` (`[B147]`:317) is a **`def`** (bookkeeping, correctly not a theorem):

| # | `m` | `P` | word | `lE`/`lN` | `m/2` | verdict | line |
| -: | --: | --: | :--- | :--- | --: | :--- | --: |
| 1 | 2 | 104 | `stdHighwaySE` | 11 / 11 | 1 | REFUTED | `[B147]`:260 |
| 2 | 4 | 208 | `stdHighwaySE` (2-period) | 22 / 22 | 2 | REFUTED | `[B147]`:271 |
| 3 | 6 | 312 | `stdHighwaySE` (3-period) | 33 / 33 | 3 | REFUTED | `[B147]`:282 |
| 4 | 8 | 416 | `stdHighwaySE` (4-period) | 44 / 44 | 4 | REFUTED | `[B147]`:293 |
| 5 | 2 | 104 | `stdHighwaySE_phase9` (rotation) | 11 / 11 | 1 | REFUTED | `[B147]`:304 |

Each row is a four-conjunct **[K]** point theorem; `b147_refuted_at` (`[B147]`:358) lifts the `List.all` certificate (`all_refuted_cores`, `:338`) to a pointwise statement.

**Do not call this "5/5 distinct words".** The five rows are **2 distinct `Nat → Bool` functions** (`stdHighwaySE`, and `stdHighwaySE_phase9` = `repeatWord 104 certifiedColor (9 + i)` at `[B147]`:215, a **phase shift of the same cyclic word**), and rows 1–4 are the *same function* read at four periods. Honest counts: **5 points, 2 functions, 1 orbit (the standard highway orbit), 1 ray `P = 52m`.**

### 4.4 Layer separation, and what `[B147]` does and does not close

| tier | `[B147]` content | grade | V7 §3.3 counterpart |
| :--- | :--- | :--- | :--- |
| **word tier (`Nat → Bool`)** | everything proved: 5 points + the family theorem | **[K]** | tier (a) |
| **port-system tier** | **nothing.** `[B147]`:20–23 states `midpointSystem` is "explicitly **not** a `Nat → Bool` witness"; docstring citation only | — | tier (b) |
| **open tier** | `b147_midpoint_word_open` (`[B147]`:409): `∃ m P w, 0 < m ∧ m % 2 = 0 ∧ ConsistentWord P w ∧ wordDrift P w = diagDrift m ∧ EvenMidpointLayerBalance m P w` | **[O]** | tier (c) |

Not a new result, a **strengthening of the discipline**: `[B147]` contains no port-system statement at all, so there is no tier to mix up.

- **Closes V7 §6 item 1.** `lE = lN = 11` is no longer a docstring annotation but a **[KD]** theorem (`b147_leftCounts_m2`, `[B147]`:228), likewise `22/22` (`:234`), `33/33` (`:240`), `44/44` (`:246`), `11/11` for the rotation (`:252`); the `decide` is on `BP70.leftCount`.
- **Does not close the class.** `b147_midpoint_word_open` (`[B147]`:409) stays **[O]**; nothing is said about any word outside the `stdHighwaySE` period multiples.
- **Repeats one decorative conjunct 5×.** Each point theorem carries `2 % 2 = 0` (or `4%2`, `6%2`, `8%2`), `by decide` on the same literal that names `m` — the defect class V7 §2.4(a) flagged for `6 ≤ 104` and V7 §3.2 for `2 % 2 = 0`. Count **three** substantive conjuncts per row, not four. (`[B147]` does not repeat the *naming* defect: no name advertises evenness.)
- **`b147_layer_balanced_at_zero`** (`[B147]`:395) shows the same word balanced at `m = 0`; `[B147]`:390–394 carries the caveat that `m = 0` is **not** the highway's drift. Dropping it turns a true lemma into a false claim (identical to V7 §3.2).

---

## 5. Front A — `[A292]`: `n = 8` is **realized**, and all three rows are decided

### 5.1 The verdict

`[A292]` decides, for every block of `A234.allEightN8` and every half-width cut location `k ∈ {1,2,3}`, whether `A243.CutAtM 4 k B` holds. The list has exactly **8** members (`A234`:252–253; `allEightN8_length : allEightN8.length = 8` at `A234`:270).

| row | statement | line | content |
| :--- | :--- | --: | :--- |
| `k = 1` (`2 + 6`) | `n8_cut_one_classification` | `[A292]`:123 | `CutAtM 4 1 B ↔ B ∈ {n8_5, n8_6, n8_7, n8_8}` — **4 of 8** |
| `k = 3` (`6 + 2`) | `n8_cut_three_classification` | `[A292]`:129 | `CutAtM 4 3 B ↔ B ∈ {n8_1, n8_2, n8_3, n8_4}` — **4 of 8** |
| `k = 2` (`4 + 4`) | `n8_no_cut_two` | `[A292]`:134 | **no** block of `allEightN8` is cut at `2` |

Engine: `allEightN8_cut_verdict_certificate` (`[A292]`:105), a **[K0]** single `decide` over `allEightN8.all n8CutVerdictDec = true`, lifted pointwise by `all_true_of_list_all` (`[A292]`:85). `n8CutVerdict` is an `abbrev : Prop` (`:64`) and `n8CutVerdictDec` a `def : Bool` (`:77`) — reducible accounting definitions, correctly **not** counted as theorems.

**The result goes against the usual hope**: `n = 8` is a **realized** width, not an obstructed one. `n8_realized` (`[A292]`:179) exhibits an explicit `MatchAt 4` member at `k = 1` (`n8_5`, `:167`) and at `k = 3` (`n8_1`, `:173`). The `k = 2` emptiness row is non-vacuous **inside its statement**: `n8_no_cut_two_nonvacuous` (`[A292]`:186) conjoins `∃ B, B ∈ allEightN8` with `∀ B ∈ allEightN8, ¬ CutAtM 4 2 B`.

### 5.2 The composition lemma — and the lemma it is *not*

`all_true_of_list_all` (`[A292]`:85) is a genuine proved induction: `l.all p = true → ∀ x ∈ l, p x = true`.

**It is not the lemma V7:427 says is missing.** V7:427 names `checkBlock lo mid ∧ checkBlock mid hi → checkBlock lo hi` — a **block-concatenation** rule for the `2^18` `[S86]` certificate. `all_true_of_list_all` is a `List.all` **lifting** rule. The `S86` gap is **still open**; `[A292]` does not close it. The campaign log's sentence that `[A292]` "supplied the composition lemma `S86` lacked" is a **category error** and must not reach any draft (§10, V7-C1).

### 5.3 The `n = 10` restatement, and four scope limits

`a292_n10_cut_at_three_matched_not_spinCompatible_family` (`[A292]`:209) restates round 24's `n = 10` cut-at-3 fact with the `MatchAt` conjunct that round 24 omitted, so `¬ SpinCompatible` is substantive on its own; it inherits `[propext, Quot.sound]` from `A287`/`A239`/`A290`. Grade it a **restatement with a strengthened hypothesis-set**, not new coverage: "the `n = 10` fact, now non-vacuous", adding nothing to any "widths closed" tally.

Four scope limits: (1) **not about the ant** — every statement concerns the closed-block combinatorial system (`Width`, `MatchAt`, `SpinCompatible`, `CutAtM`); `[A292]`:31–33 says so, and no trajectory, `run` or drift appears; (2) **`n = 8` only** — nothing touches `n = 6`, `n = 10` beyond the restatement, or `n ≥ 194` (V6 §4 item 3); (3) **the list is 8 elements and I did not re-derive that these are *all* admissible `n = 8` blocks** — `A234` asserts length 8 and `allEightN8_nodup`, but enumeration completeness is an `A234` claim I did not check (§11.3); (4) **`wall=1s` is a measurement, not a property** (V6 §3.3 F2) — round 26's rule discards `wall=0s` gates, `[GA292]` is `wall=1s` and accepted as a record, and its wall time is quoted nowhere as a property.

---

## 6. Front C — `[R135]`: a rank-using bound, and the slice that stays unconditional only at `r = 0`

### 6.1 The system, so the layer is unambiguous

`State` (`LangtonsAnt.lean`:49) = `board : Board`, `pos`, `dir`; `run` (`:62`) is the real ant trajectory. `undMult s N u v` (`[R135]`:108) = `mult (u,v) + mult (v,u)` over the first `N` arcs (`Round62.mult`); `rUsedUpTo` (`r69_rank_defs.lean`:154) = `E_upTo + 1 − V_upTo`, the **cycle rank** of the visited arc multigraph; `revisitCount` (`Round80RankDivergenceBridge.lean`:174) = `N − E_upTo`. So Front C statements are **kernel theorems about the ant's own trajectory** on the infinite board — not a numeric search, not a port system.

### 6.2 The rank-using envelope, and the two slices that are **not** unconditional

| declaration | line | statement | consumes `hr`? | condition |
| :--- | --: | :--- | :-: | :--- |
| `r135_rank_undirected_envelope_dominated` | `[R135]`:135 | `rUsedUpTo ≤ r → revisitCount ≤ rUsedUpTo → undMult ≤ r + 1` | **yes** (Round 86 + `omega`) | dominated branch |
| `r135_rank_undirected_envelope_arithmetic` | `[R135]`:151 | `rUsedUpTo ≤ r → N ≤ 4·rUsedUpTo + 3 → undMult ≤ r + 1` | **yes** (Round 93 + `omega`) | arithmetic branch |
| `r135_rank_undirected_envelope` | `[R135]`:171 | the Round-93 **dichotomy** lifted to `undMult ≤ r + 1` | **yes**, both branches | dichotomy |
| `r135_rank_zero_or_horizon` | `[R135]`:223 | `rUsedUpTo ≤ r → undMult ≤ (if r = 0 then 1 else (N+3)/4)` | **yes** on the `r = 0` branch | none; the `r ≥ 1` branch is Round 87's **rank-blind** bound |
| `r135_rank_zero_envelope` | `[R135]`:185 | `rUsedUpTo ≤ 0 → undMult ≤ 1` | **yes** | **none — unconditional** |
| `r135_rank_one_envelope` | `[R135]`:197 | `rUsedUpTo ≤ 1 → undMult ≤ 2` | **yes** | **dichotomy `revisitCount ≤ rUsedUpTo ∨ N ≤ 4·rUsedUpTo+3`** |
| `r135_rank_two_envelope` | `[R135]`:204 | `rUsedUpTo ≤ 2 → undMult ≤ 3` | **yes** | **same dichotomy** |

All **[K]**, `[propext, Classical.choice, Quot.sound]`. **Rank 1 and rank 2 are conditional.** "The rank-`r` envelope is a theorem for `r ≤ 2`" is **wrong**; the correct form is "rank 0 is unconditional; ranks 1 and 2 hold **under the Round-93 dichotomy**, and the dichotomy is not derivable from any rank bound". This is the easiest overstatement in the delta. `r135_rank_zero_or_horizon` is the only **unconditional** rank-using statement, and its honesty is that the `r ≥ 1` branch falls back to a rank-blind law.

### 6.3 The negative essentiality witness — the load-bearing honest part

`r135_dichotomy_premise_not_from_rank` (`[R135]`:295), re-exported from `Round115`, **[K0]**:

```
rUsedUpTo blank 20 < revisitCount blank 20   ∧   ¬ (20 ≤ 4 * rUsedUpTo blank 20 + 3)
```

At `blank`, `N = 20`: rank `4` but `revisitCount = 6 > 4`, and `20 > 19` — **both** dichotomy branches fail. So the side condition is a real hypothesis no rank cap can supply, and the lane's contribution is correctly *measurement*: it isolates a sufficient criterion and exhibits a witness that it fails. First Front-C module to publish its own bottleneck as a theorem.

### 6.4 The scoped redundancy finding, the witnesses, and two mechanical defects

`r135_cap_three_value_rank_redundant` (`[R135]`:312): `N ≤ 12 → rUsedUpTo ≤ r → undMult ≤ 3`, with the rank hypothesis deliberately bound as **`_hr` because it is unused** — the proof is Round 126's rank-blind `undMult_le_three_of_le_twelve`. Rank buys the parametrised envelope `≤ r + 1` and buys **nothing** for the cap-3 *value* on `N ≤ 12`; the module reproduces the defect it diagnoses, on purpose, with the `_` marker.

| witness | line | fact | reading |
| :--- | --: | :--- | :--- |
| `r135_rank_zero_witness` | `[R135]`:244 | `blank` @ `N = 3`: rank 0, `undMult (0,0) (1,0) = 1` | constant `1` **attained** |
| `r135_rank_one_witness` | `[R135]`:252 | `twoBlack` @ `N = 12`: rank 1, `revisitCount ≤ 1`, `undMult (2,0) (3,0) = 2` | constant `2` **attained**, dominated branch fires |
| `r135_rank_two_witness` | `[R135]`:260 | `blank` @ `N = 9`: rank 2, `revisitCount ≤ 2`, `undMult (0,0) (-1,0) = 2` | hypothesis inhabited; constant `3` **NOT attained** |

So the envelope is **strictly stronger than the rank-blind cap 3 at `r = 0, 1`** (values 1, 2 vs 3) and **equal in value at `r = 2`** (nothing here exhibits `undMult = 3`). `r135_envelope_strictly_stronger_small_rank` (`[R135]`:271) states exactly that; claiming attainment at `r = 2` would add a fact the file lacks.

Two mechanical defects: (1) **the 14 print commands are duplicated** (`[R135]`:392–405, again `:426–439`), so `grep -c` = 28, distinct = 14, axiom-free = **4**, not 8 and not 14 — the campaign log records the lane's "14 axiom-free" self-report as an inflation instance, and the source supports exactly `r135_rank_zero_witness`, `…_one_witness`, `…_two_witness`, `…_dichotomy_premise_not_from_rank`; (2) **`[GR135]`'s `.summary` under-reports**: `.lean.log` has **28** results, `.summary` has **20**, and the four names missing from the summary are **exactly** the four axiom-free ones — the summary drops precisely the rows a reader counts as axiom-free, the one direction a gate summary must never fail. **Quote `[GR135]` from `.lean.log`, never `.summary`.**

---

## 7. Front D — `[CI90]`: 12 of 72 fine classes, and no family theorem

### 7.1 The table, measured

`pred90` (`[CI90]`:138), a `def : Direction → Prop`, counted here by its `(k86 t L = …` disjuncts:

| heading | disjuncts | header's decomposition (`[CI90]`:36–39) | agrees? |
| :--- | ---: | :--- | :-: |
| `.east` | **17** | `b1 r1..r7` (7) + `b2 A, r1..r7` (8) + `b3 A_m2,B` (2) | ✓ |
| `.north` | **19** | `b1 A, eq, r1..r7` (9) + `b2 A, r1..r7` (8) + `b3 A,B` (2) | ✓ |
| `.west` | **17** | `b0 A, r1..r7` (8) + `b1 A, r1..r7` (8) + `b2` (1) | ✓ |
| `.south` | **19** | `b0` (8) + `b1` (8) + `b2 A, eq, r1` (3) | ✓ |
| **total** | **72** | "72 atomic classes" | ✓ |

### 7.2 The 12 closures, all "both halves"

`[CI90]`:223–850: `case90_E_b1_r4` (`:223`), `E_r5` (`:280`), `E_r6` (`:337`), `E_r7` (`:394`), `W_r4` (`:451`), `W_r5` (`:508`), `W_r6` (`:565`), `W_r7` (`:622`), `N_r5` (`:679`), `N_r6` (`:736`), `S_r5` (`:793`), `S_r6` (`:850`). Each concludes the **conjunction**

```
pred90 t (succ …).1 (succ …).2  ∧  phi86 t (succ …).1 = addPoint (phi86 t L) (u34 (turn c .dir))
```

i.e. **reachability membership AND the potential advance** — the CaseI88/CaseI89 shape, never a `phi`-only fact. All **[K]** (`[propext, Classical.choice, Quot.sound]`). Nine fine run lemmas (`X90_r4…r7`, `c90_r4…r7`, `[CI90]`:76–131) supply the bracket reductions.

**`hleg` is carried and cleared.** Every closure takes `hleg : 0 ≤ (succ …).1 ∧ (succ …).1 ≤ cap86 t` and then does `clear hleg` (`[CI90]`:245 and the same line in each sibling): for these 12 interior band-1 classes the successor always lies inside `[0, cap86 t]`. So legality is **shape-parity with the earlier lanes, not a used hypothesis**, and the module says so (`[CI90]`:46–50). Count it as decoration, exactly like §4.4's `2 % 2 = 0`.

### 7.3 What "class closure" is **not**

| not claimed | why |
| :--- | :--- |
| **the family-17 theorem** | the master assembly and the drift bound (`no_drift_of_depth_cap86`, `caseI86_q7_full_linear_excess`) are **OPEN** (`[CI90]`:52–56) |
| **coverage of family 17** | **12 of 72** fine classes; the remaining **60** — bands 0, 2, 3; band-1 runs 1..3 and 7; the low/`eq` classes — are not closed (`[CI90]`:52–53) |
| **`cap86` is the true cap** | `cap86 t = 25t − 3 + m86 t` is **BFS-derived, not proved** (`[CI90]`:56–57). Confirmed **outside the kernel** for `t = 4…20` by `[F8]` ("COEFFICIENT CONFIRMED") = **[E]**. At `t = 1,2`, outside the module's `4 ≤ t` domain, the formula is off by one (claim 20/45 vs true 21/46): a domain boundary, not a defect |
| **`pred90` bridged to `pred86`** | no `pred86_of_pred90`, no `pred90_of_pred86`, no inclusion lemma; `grep pred86 [CI90]` returns exactly one hit, `[CI90]`:16, a docstring. The coarse/fine relation is asserted in prose only |

### 7.4 The fraction discipline and the axiom count

Family 17 now has **two fractions over two different tables**: **12 / 12** over the parent's coarse `pred86` (12 clauses), and **12 / 72** over the fine `pred90` this module defines. The campaign's earlier `12 / 64` is **not** a measurement of either table. Until a `pred86 ↔ pred90` bridge exists, **no single fraction over "the family" is quotable**, and `12/72` is at most a fraction of a table whose own completeness as the reachable set is BFS-evidenced (`[CI90]`:29–31, cross-checked at `t = 4,5,6,7` only).

`[GCI90]` prints 10 results; the single `does not depend on any axioms` line is `pred90`, a **`def`**. So `[CI90]` has **0 axiom-free theorems**, 9 baseline-axiom theorems, 1 definition. The header's "`decide` only on closed numerals" is consistent, and the module claims no axiom-free theorem.

---

## 8. What this delta does NOT claim

1. **Not: the `P ≤ 26` census is now a theorem.** §2 — `[S87]`:2731/`:2736` are `def : Prop`; the census stays **[E]**, kernel are the *reduction* and the `P = 18, 20` survivor scans.
2. **Not: the floor `P ≥ 28` is kernel.** It rests on `[CENS]` ([E]) + `ConsistentWord.even` ([K]), as in V7 §4.1.
3. **Not: the seam input is discharged or refuted for `m ≥ 3`.** §3 — **[O]** in both modules.
4. **Not: `ResidualGapThree` is refuted.** `[S88]`'s rule concludes `¬ ResidualGapThree` *from two open hypotheses* whose joint inhabitance is unknown (§3.1).
5. **Not: `[S88]`'s negative touches span 6.** It is `m = 2`, `P = 104`, span **10** — the regime `BP138.lane_collapse_m_eq_two` already excludes (§3.2).
6. **Not: the even-midpoint class is refuted.** §4 — one ray `P = 52m`, one orbit; `b147_midpoint_word_open` (`[B147]`:409) is **[O]**.
7. **Not: `[B147]`'s 5 rows are 5 words.** 2 functions, 1 orbit, 5 points, 1 ray (§4.3).
8. **Not: the port system is on the word axis.** `[B147]` has no port-system statement; `BP140.midpointSystem`'s `P := 24` is a record field, not a `ConsistentWord` period (V7 §3.3 (b)).
9. **Not: `n = 8` is obstructed.** It is **realized** (`[A292]`:179) — and §5 is about the closed-block system, not the ant.
10. **Not: `[A292]`'s `List.all` lift closes the `S86` block-composition gap.** V7:427's missing lemma is a different lemma and remains missing (§5.2).
11. **Not: the rank-1/rank-2 envelope is unconditional.** §6.2 — both carry the Round-93 dichotomy; only rank 0 is unconditional.
12. **Not: attainment at `r = 2`.** §6.4 — no witness has `undMult = 3`.
13. **Not: family 17 is proved, assembled, or bridged.** §7.3 — 12/72, master and drift bound **[O]**, no `pred86 ↔ pred90` bridge, `cap86` BFS-evidenced only.
14. **Not: any `decide`-derived content is stronger than a finite check.** Every **[KD]** row (§2.2, §3.2–3.3, §4.3–4.4, §5.1, §6.4) is a kernel-checked *finite* statement; none generalises in `m`, `P`, `N`, `t` beyond its own statement.
15. **Not: any external computation is a theorem.** `[CENS]` and `[F8]`'s `cap86` BFS stay **[E]**.
16. **Not: anything here joins v2.4.** All seven modules are outside `scratch-codex/audit-v24/`.
17. **Not: wall time, `forbidden_source`, or mtimes are module properties.** §0.2; `[RAWDIR]`'s 0-byte log is emphatically not a gate record.
18. **Not published, tagged, deposited, or priority-claimed.** Nothing was run against GitHub or Zenodo.

---

## 9. Zenodo / GitHub Release readiness — checklist only, nothing executed

Target: concept DOI **`10.5281/zenodo.24973140`** (auto-tracks the latest release; the v0.1.1 sibling `10.5281/zenodo.24973141` is recorded in `[C]`). **Verdict: not reachable on this round's artifacts.**

### 9.1 The campaign's own bar, and where rounds 25–26 sit

`[C]`'s standing bar (quoted, not line-cited): a release needs **a family *assembly* theorem**, **or a closed word-level Front B′ statement**, **or family 17 at its full fine total plus master**.

| bar item | status after §2–§7 | met? |
| :--- | :--- | :-: |
| a family assembly theorem | family 17: 12/72 fine; master + drift bound **[O]** | **no** |
| a closed word-level Front B′ statement | `b147_midpoint_word_open` **[O]**; only one ray refuted | **no** |
| family 17 at full fine total plus master | 12/72, no `pred86 ↔ pred90` bridge | **no** |
| the seam input discharged | **[O]** in `[S88]` and `[S89]` | **no** |
| the `P ≤ 26` census promoted to `[K]` | `[S87]` refuses; completeness **[O]** | **no** |

**Nothing in this delta clears the bar.** Every round-25 module is a partial, a reduction, a family extension, or an honest negative — which is what a *delta draft* is for.

### 9.2 What a v-next deposit would additionally require (unordered checklist)

| # | requirement | present? | evidence / gap |
| :-: | :--- | :-: | :--- |
| R1 | **LRAT/LPR objects** for the six box-relative Daytona UNSAT verdicts (`P = 50, 62, 64, 70, 74, 80`) | **absent** | V7 §7 item 5; restated in the round-26 digest — no `*lrat*`/`*lpr*`/`*.proof` anywhere in the archive |
| R2 | an **identified CaDiCaL build** for the two 16-byte `P64`/`P74` verdicts | **absent** | `grep -ic version` = 0 on both; solver known by name only |
| R3 | promotion of the seven modules into a canonical audit (`v2.4`+1) at 100 % `#print axioms` coverage | **absent** | `grep -rl` over `scratch-codex/audit-v24/` returns nothing for all seven |
| R4 | a **Lead-gated reproduction manifest** for the whole round set (round-21 precedent: `scripts/reproduce_round21.sh` + `ROUND21_MANIFEST.md`) | **absent** | `[C]` records the manifest as a prerequisite and as not yet built |
| R5 | a fix to the `[GR135]` summary generator so it stops dropping axiom-free rows | **absent** | §6.4 — `.lean.log` correct, `.summary` not |
| R6 | a `pred86 ↔ pred90` bridge before any family-17 fraction is quoted | **absent** | §7.3 |
| R7 | **independent cross-model review** of the seven modules (a second model re-deriving the load-bearing lemmas, not re-reading docstrings) | **absent** | this delta is a one-model restatement pass: md5s, line numbers, counts and gate fields re-verified; **no proof re-derived** |
| R8 | the Daytona D-list (D3, D4, D5, D7, D13) either fixed or explicit in whatever is deposited | **partly** | `SUMMARY.md` carries the D-list + a patch record; the round-26 digest re-verifies the two surviving prose defects |
| R9 | a decision on whether the preprint quotes `[CENS]` ([E]) at all, and with what label | **absent** | V7 §4.2 supplies the wording; no draft assembles it |
| R10 | Zenodo metadata, version bump, DOI chain (`24973140` → next sibling) | **not started** | and **must not** be started by a lane; release is a Lead action |

### 9.3 The two nearest-to-ready items, named so the checklist is not vacuous

- **`[B147]`'s family theorem** is self-contained, non-vacuous, structurally proved for all `k > 0`, with a decided base case and no open hypothesis. Add a class-level statement (prove or refute `b147_midpoint_word_open`) and Front B′ is release-grade alone.
- **`[A292]`'s `n = 8` classification** is a complete three-row, both-directions verdict over a finite inhabited list — release-grade *as a finite classification*, and label it as not about the trajectory.

Neither suffices alone, and this file does not attempt the deposit.

---

## 10. Corrections to V7 — seven items, with V7 line numbers

**V7-E1 (a real error): V7:105 over-generalises its own table.** V7:105 reads "Three theorems follow, **all over the same arithmetic core** `s85_bound_ge_four_m_twelve`". The third row, `s85_period_six_no_words` (`[S85]`:205), is `checkNoWords 6 = true` — a pure `decide +kernel` enumeration of all `2^6 = 64` words with axiom base `[propext]` (verified in `[GS85]`) that **does not use** `s85_bound_ge_four_m_twelve` (`[S85]`:107). **Correction: only the first two rows are instances of the `4m + 12` chain**; the third is the enumeration route, which V7 then correctly separates in §2.2 and §5(b). One sentence; no result affected.

**V7-S1 (dated, not wrong): V7:402–407.** V7 says the census-upgrade lane commissions `persist-b/S87….lean` and that "no such module exists at the time of writing". It exists now (2,815 lines, md5 `3e8ba85f…`, `[G87]` `EXIT=0`) — **and it answers the brief negatively**: the headlines stay `def : Prop`. V7's grading of the census at [E] is therefore **unchanged and now better supported**.

**V7-S2 (downgraded): V7:355 and V7:486.** Both frame the Front B′ refutation as "one `(m,P) = (2,104)` point". Superseded by `b147_highway_pow_refuted` (`[B147]`:370): the refuted set is the ray `(2k, 104k)`, `k ≥ 1` — **correct wording in §4.1**. V7:486's class-level negative ("do not read §3 as the class being refuted") is **unchanged and still correct**.

**V7-U1 (closed): V7:512–514.** `lE = lN = 11` was UNVERIFIED ("the numbers are the author's annotation"); now **[KD]** via `b147_leftCounts_m2` (`[B147]`:228) and siblings `:234`, `:240`, `:246`, `:252`. Remove from the unverified list.

**V7-U2 (closed): V7:514–516.** `diagDrift m = (m, −m)` was unread. Read: `DiagonalMultipleLanes.lean`:37, `def diagDrift (m : Nat) : Point := ((m : Int), -(m : Int))`. Remove.

**V7-C1 (scope guard, not a retraction): V7:427.** V7:427 says `[S86]` lacks a block-concatenation lemma. **Still true; not retracted.** The hazard is the opposite claim: the campaign log's sentence that `[A292]` "supplied the composition lemma `S86` lacked" invites a reader to treat the gap as closed. `all_true_of_list_all` (`[A292]`:85) is a `List.all` **lifting** lemma, not `checkBlock lo mid ∧ checkBlock mid hi → checkBlock lo hi`. Any draft citing `[A292]` for that gap must cite V7:427 instead and say the gap is open.

**V7-C2 (counting guard): V7:362–366.** V7 §3.3's tier table is correct but does not warn that some tier members print as `does not depend on any axioms` while being `def`s. Two round-25 modules hit exactly this: `[S89]`'s third axiom-free row is `s89_seam_unconditional_open` (`def : Prop`) and `[CI90]`'s only axiom-free row is `pred90` (`def`). **Extended rule: count `theorem`s only** (§0.2).

---

## 11. Explicit UNVERIFIED list — do not quote these as established

1. **That `[S88]`'s chain was "re-assembled locally because `S84`'s `.olean` is absent"** (`[S88]`:22–26). I did not check for a `S84` `.olean` and ran no build; the statements are unaffected (`[G88]` `EXIT=0`), the provenance remark is the lane's.
2. **That `[S88]`'s chain is "identical to `S84.s84_obstruction_three_up`"** (`[S88]`:24 asserts it). I did not compare the proof terms.
3. **That `A234.allEightN8` is the complete list of admissible `n = 8` half-width-4 blocks.** Verified `allEightN8.length = 8` (`A234`:270) and read the eight definitions (`A234`:139–244); did **not** verify that no ninth block is admissible.
4. **That `cap86 t = 25t − 3 + m86 t` holds for `t ≥ 21`.** `[F8]` confirms `t = 4…20` exhaustively **outside the kernel**; `[CI90]`'s closures are stated for all `4 ≤ t` and inherit the gap.
5. **That `pred90` is the complete reachable-state set for family 17.** `[CI90]`:29–31 says "derived from the `q = 7` analogue of `pred88`, cross-checked by BFS at `t = 4,5,6,7`" — a four-point BFS check ([E]), not a proof for all `t ≥ 4`.
6. **Which `lean` binary and which host ran any of the seven gates.** The summaries carry no command line (V7 §6 item 3); `[GATE]` pins `/usr/local/bin/lean`, and the binding is by field format only.
7. **The provenance of `wall=187s / 45s / 10s / 4s / 2s / 1s / 1s`** as single measurements of a 2-slot `flock` queue (V6 §3.3 F2). Nothing here depends on them.
8. **Whether `[RAWDIR]`'s 0-byte `S87….lean.log` (mtime `2026-12-10 01:50`) is a started-and-killed re-gate or a copy artefact.** Its existence is measured; its cause is not. Treated as "no gate record".
9. **That `survivors18`/`survivors20` are *the census's* lists.** Their **lengths** (473 / 1,504) and that they pass the scan are verified; I did **not** re-derive them from `prunePrefix P 8` over `2^P` (`[S87]`:34–36 attributes them to the round-24 census code = [E]).
10. **Any authorship/attribution** beyond "round-25 lanes P1–P7" as recorded in `[C]`'s round-25 gate sections.

---

## 12. Delta to V6 §4's open list — nothing closes, two entries narrow

| V6 §4 item | status after V8 |
| :--- | :--- |
| 1. the midpoint class, `slack = 0`, `EvenMidpointWordOpen` | **still open.** V8 adds a one-parameter **refutation family** on `P = 52m` and a 5-point inventory with decided `leftCount`s. No existence result: `b147_midpoint_word_open` (`[B147]`:409) is **[O]** |
| 2. span-6 emptiness | **still open; its only kernel cell stays vacuous** (V7 §4.4, untouched). V8 adds: the seam input is *reduced* by two independent routes (§3) and neither discharges it |
| 3. Front A at `n ≥ 194` | unchanged; V8 touches only `n = 8` (§5) |
| 4. Front D, 16th family, family 17 | **narrows**: family 17 goes 0/72 → **12/72** fine classes, each both halves (§7.3). Master assembly and drift bound still **[O]**; **no `pred86 ↔ pred90` bridge**. Family 16's three open assembly `Prop`s untouched |
| 5. Daytona CaDiCaL version missing; no LRAT/LPR object | **unchanged**, re-confirmed by this round's digest — the archive holds no proof object (§9.2 R1, R2) |
| 6. disjointness of the `q = 4` / `q = 5` objects | unchanged |
| 7. family 14 is Class-B (`-M1875` only) | unchanged |
| 8. `Structural91/92/94` audit status | unchanged |

**Two new open items this round's reading introduces (to-dos, not results):** (1) **the `[GR135]` summary defect** (§6.4) — a gate summary that drops exactly the axiom-free rows is a systematic hazard for every future axiom count, so until the generator is fixed take axiom-free counts from `.lean.log` only; (2) **the `pred86 ↔ pred90` bridge** (§7.3) — until it exists, family 17 has no quotable fraction over "the family", only two fractions over two tables.

---

*End of delta v8. Delta draft only: nothing submitted, nothing archived, nothing released, no DOI touched, no tag cut.*
