# ROUND 27 — P3 (Front B, species B3): exact phase-count law on the seam layer

**Lane:** P3 / Front B / Best-of-N species B3
**Deliverable:** `scratch-codex/persist-b/S95SeamLayerPhaseCountExact.lean`
**Isolation:** independent of `S94SeamDisplacementMonotone.lean` (not read, not imported, not modified). Built on `S92SeamCountingLawSharp` (`visitCountOnLayer` / `upDepartures` / white-south seam law) with its own `seamPhases` vocabulary and an explicit bridge lemma.

## Gate (only accepted test), from the file's directory

| Field | Value |
| :--- | :--- |
| file | `S95SeamLayerPhaseCountExact.lean` |
| md5 before | `6e2b6452070cd3e093a65ee57253708d` |
| md5 after | `6e2b6452070cd3e093a65ee57253708d` (equal) |
| lines | 309 |
| wall s | 171 s (`/usr/bin/time` real; lock-dominated — user CPU 6.8 s, sys 0.9 s; global 2-slot flock) |
| EXIT | 0 |
| error lines | 0 (`grep -c error` on the log = 0; no warning lines under `-DwarningAsError=true`) |
| olean | produced (99 792 bytes) |
| prints | **15/15** (14 `theorem`s + 1 `def : Prop` obligation), mechanically |

## Decisive answer to the lane's question

**YES — the seam-layer phase count is determined by the drift/crossing data alone, and it is unconditional.**

`s95_seam_count_exact` proves, with *only* `wordDrift P w = diagDrift m` (no `ConsistentWord`, no `ResidualGapThree`, no `BotOccupied`, no displacement/staircase hypothesis):

```
seamPhaseCount P w = upDepartures(B) + upDepartures(B+1)
```

The RHS is pure flux across the two cuts `B ↔ B+1` and `B+1 ↔ B+2`, so the counting corridor for the seam-layer **count** is complete and displacement-free.

The **limit** of that YES is the sharp `↔` `s95_whiteS_seam_eq_m_iff_botOccupied`: under `ResidualGapThree`, the white `S → W` sub-count on the seam layer equals `m` **iff** `S42.BotOccupied m P w` holds. So the drift/crossing data fixes the *total* seam count, but the *white-south* sub-count (the quantity the non-wrapping run needs pinned to `m`) is exactly the bottom-layer lane saturation — the same named gap `S89`/`S92` reduced the corridor to. The counting corridor cannot eliminate it.

## Per-theorem axiom table (all ⊆ {propext, Classical.choice, Quot.sound})

| # | Theorem | Axioms |
| :-: | :--- | :--- |
| 1 | `seamPhaseCount_eq_visit` | (none) |
| 2 | `seamPhaseCount_eq_layerPhases_length` | (none) |
| 3 | `mem_seamPhases` | propext, Quot.sound |
| 4 | `seamPhases_nodup` | propext, Classical.choice, Quot.sound |
| 5 | `s95_seam_count_additive_over_partition` | propext |
| 6 | `s95_seam_additive_split` | propext, Quot.sound |
| 7 | `s95_seam_count_exact` | propext, Quot.sound |
| 8 | `s95_whiteS_seam_eq_bot_up` | propext, Classical.choice, Quot.sound |
| 9 | `s95_seam_count_eq_whiteS_add_upB1` | propext, Classical.choice, Quot.sound |
| 10 | `s95_whiteS_seam_le_m` | propext, Classical.choice, Quot.sound |
| 11 | `s95_whiteS_seam_eq_m_iff_botOccupied` | propext, Classical.choice, Quot.sound |
| 12 | `s95_seam_std_highway_witness` | propext, Classical.choice, Quot.sound |
| 13 | `s95_seam_std_highway_attainment` | propext, Classical.choice, Quot.sound |
| 14 | `s95_arithmetic_witnesses` | (none) |
| — | `s95_seam_unconditional_open` (**def : Prop**, not a theorem) | propext, Quot.sound |

**Trust:** zero `sorry`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `opaque`. The only `sorry`/`axiom`/`native_decide`/`Lean.ofReduceBool` tokens in the file are docstring prose (lines 33–34) listing the banned tokens; zero real occurrences. `decide +kernel` is used only on closed numerals.

## Obligation accounting (rule 6)

- `def seamPhases : Nat → (Nat → Bool) → List Nat` — vocabulary (data), not an obligation.
- `def seamPhaseCount : Nat → (Nat → Bool) → Nat` — vocabulary (data), not an obligation.
- `def s95_seam_unconditional_open : Prop` — **open obligation, counted and printed, NOT a theorem** (see below).

## Unconditional vs conditional split

**Unconditional (10 of 14 theorems):** `seamPhaseCount_eq_visit`, `seamPhaseCount_eq_layerPhases_length`, `mem_seamPhases`, `seamPhases_nodup`, `s95_seam_count_additive_over_partition`, `s95_seam_additive_split`, `s95_seam_count_exact` (the headline), `s95_seam_std_highway_witness`, `s95_seam_std_highway_attainment`, `s95_arithmetic_witnesses`.

**Conditional on `ResidualGapThree` (4 of 14, each labelled in its docstring):** `s95_whiteS_seam_eq_bot_up`, `s95_seam_count_eq_whiteS_add_upB1`, `s95_whiteS_seam_le_m`, `s95_whiteS_seam_eq_m_iff_botOccupied`. `ResidualGapThree` is known uninhabited for `P ≤ 26`, so these are statements about a clause, not inhabited instances.

**Open (1 `def : Prop`):** `s95_seam_unconditional_open` — the unconditional `m ≥ 3` span-6 seam statement; needs `BotOccupied` + the run-length/displacement law (`BP130.BottomSheetDisplacement`) + stable-time monotonicity. Not proved, not assumed.

## Non-vacuity witnesses (rule 7)

- `s95_seam_std_highway_witness` — the standard 104-step highway is a real `ConsistentWord` with `wordDrift = diagDrift 2`; the surrounding word class is inhabited (m = 2, *not* the open m ≥ 3 corridor).
- `s95_seam_std_highway_attainment` — **inhabited attainment of the formula**: `botLayer = -1`, seam layer `= 0`, and the closed form evaluates to the specific positive integer `seamPhaseCount = 7 = 2 + 5 = upDepartures(-1) + upDepartures(0)`.
- `s95_arithmetic_witnesses` — closed-numeral cross-check (`-1 + 1 = 0`, `7 = 2 + 5`, `3 ≤ 3`), axiom-free.

## What was done (mission checklist)

- **(a)** Defined the seam-layer phase set precisely (`seamPhases` = phases `i < P` with `layer (wordPos w i) = botLayer + 1`), proved the closed form `seamPhaseCount = upDepartures(B) + upDepartures(B+1)` as an equality, and proved additivity over a run decomposition (`s95_seam_count_additive_over_partition` for any split `A ++ B = List.range P`) plus the departure-direction split (`s95_seam_additive_split`).
- **(b)** Answered YES and proved it unconditionally; then proved the limit (`s95_whiteS_seam_eq_m_iff_botOccupied`) showing exactly what the YES does *not* pin.
- **(c)** Gave an inhabited attainment: `seamPhaseCount 104 stdHighwaySE = 7`, with `upDepartures(-1) = 2` and `upDepartures(0) = 5`.
- **(d)** All four conditional theorems are labelled `ResidualGapThree`; the open `m ≥ 3` statement is a bare `def : Prop`, never a theorem.

## Quotable sentence

> The seam-layer phase count is the pure crossing identity `seamPhaseCount = upDepartures(B) + upDepartures(B+1)` — fixed by flux conservation with no displacement hypothesis — but the white `S→W` sub-count that the non-wrapping run needs is pinned to `m` exactly when `BotOccupied` holds, so the counting corridor is displacement-free yet cannot eliminate the lane-saturation gap.
