LANE=P2 FILE=S97RankParityBPlusTwoFour.lean

# ROUND 28 — Lane P2 — Rank-parity obstruction in gate layers B+2 / B+4

## 0. Deliverable summary

**Commission outcome: (b) sharp TRUE sub-case + (c) proved dead end, both delivered.**

The rank-parity route inside the two gate layers is now fully pinned in the kernel:

* **B+2 (lower gate layer):** the first `.east` arrival after the bottom-sheet
  descent is **forced white (even rank)** in *every* surviving branch — `s₅` if
  `s₀` is white, `s₁` if `s₀` is black.  The lower `E→N` gate `e` needs black
  (odd rank), so the staircase always descends past it and never terminates.
* **B+4 (upper gate layer):** already settled — the unique upper gate `i₀` is
  black (odd rank), its `C₀` is white (even rank), and the white-`v` case (the
  `v''` on B+4) was killed in BP126 by the rank-parity identity
  `stableRank v₄ = stableRank i₀ + 2`.  B+4 contributes no residual obstruction.
* **Arithmetic identity (dead end):** `SeventhSuccRankOdd ⟺ nextPhase⁷ u = e`,
  and the obligation `ResidualGapThree → ¬ Branch3B6BlackVCase ⟺ ¬ ResidualGapThree`.
  So the parity route's one remaining input is `¬ ResidualGapThree` in disguise —
  the parity route cannot reduce anything (this is commission item (c)).

## 1. Gate (the only acceptance test)

```
cd /root/langtonsant/scratch-codex/persist-b
export LEAN_PATH="/root/langtonsant/.lake/build/lib/lean:/root/langtonsant/scratch-codex/audit-v21/build:/root/langtonsant/scratch-codex/persist-a-width:/root/langtonsant/scratch-codex/persist-b:/root/langtonsant/scratch-codex/persist-bprime:/root/langtonsant/scratch-codex/persist-c:/root/langtonsant/scratch-codex/persist-d"
/usr/local/bin/lean -M1536 -DwarningAsError=true -o S97RankParityBPlusTwoFour.olean S97RankParityBPlusTwoFour.lean
```

| quantity | value |
| :-- | :-- |
| md5 (before = after) | `8c376cb80b16b3b68c4ec1919ff483e4` |
| lines | 402 |
| wall | ~0.9 s |
| EXIT | 0 |
| error lines | 0 |
| `sorryAx` in `.lean.log` | 0 |
| `#print axioms` printed | 12 (= every public decl) |
| custom `axiom` | 0 |
| `native_decide` / `Lean.ofReduceBool` | 0 |
| `unsafe` / `implemented_by` | 0 |
| `def … : Prop` counted separately | 1 (`s97_rankParity_kill_open`) |
| inhabited witness | yes (`s97_stdHighway_witness` + `s97_arithmetic_witnesses`) |

## 2. Exact statements proved

All hypotheses are explicit; no negated hypothesis is restated, no `exfalso`
on an unproved antecedent.

* `s97_s5_rank_even_of_white_s0` — white-`s₀` black-`v` corridor
  ⇒ `Drift.stableRank P w (nextPhase⁷ u) % 2 = 0` (s₅ white).
* `s97_white_s0_rankParity_kill` — the same corridor + `SeventhSuccRankOdd P w u` ⇒ `False`.
* `s97_residual_s5_rank_even` — `ResidualGapThree P w` ⇒ for every corridor
  `(u,v)` with black `v` (`W→S`) and white `s₀`,
  `Drift.stableRank P w (nextPhase⁷ u) % 2 = 0`.  (span=6 and lN=1 are extracted
  from `S84.s84_residual_forces_black_v`, not assumed.)
* `s97_s1_white_of_black_s0` — black-`s₀` corridor ⇒ `w (nextPhase³ u) = false`.
* `s97_s1_rank_even_of_black_s0` — black-`s₀` corridor ⇒ `Drift.stableRank P w (nextPhase³ u) % 2 = 0`.
* `s97_upper_gate_rank_odd` — E→N gate `i₀` ⇒ `Drift.stableRank P w i₀ % 2 = 1`.
* `s97_upper_C0_rank_even` — white `C₀ = nextPhase³ i₀` ⇒ `Drift.stableRank P w (nextPhase³ i₀) % 2 = 0`.
* `s97_rankParity_iff_lower_gate` — `SeventhSuccRankOdd P w u ↔ nextPhase⁷ u = e`.
* `s97_blackV_obligation_iff_not_residual` — `(ResidualGapThree P w → ¬ Branch3B6BlackVCase P w) ↔ ¬ ResidualGapThree P w`.

## 3. Axiom profile (mechanically printed)

Every public theorem's axiom set ⊆ `{propext, Classical.choice, Quot.sound}`.

| declaration | axioms |
| :-- | :-- |
| `s97_s5_rank_even_of_white_s0` | propext, Classical.choice, Quot.sound |
| `s97_white_s0_rankParity_kill` | propext, Classical.choice, Quot.sound |
| `s97_residual_s5_rank_even` | propext, Classical.choice, Quot.sound |
| `s97_s1_white_of_black_s0` | propext, Classical.choice, Quot.sound |
| `s97_s1_rank_even_of_black_s0` | propext, Classical.choice, Quot.sound |
| `s97_upper_gate_rank_odd` | propext |
| `s97_upper_C0_rank_even` | propext, Quot.sound |
| `s97_rankParity_iff_lower_gate` | propext, Classical.choice, Quot.sound |
| `s97_blackV_obligation_iff_not_residual` | propext, Classical.choice, Quot.sound |
| `s97_rankParity_kill_open` | **none** (`def … : Prop`) |
| `s97_stdHighway_witness` | propext, Classical.choice, Quot.sound |
| `s97_arithmetic_witnesses` | **none** |

## 4. The witness

* `s97_stdHighway_witness` — `TwoCellDiagonal.stdHighwaySE` is a real
  `ConsistentWord 104` with `wordDrift = diagDrift 2`, `span = 10 ≠ 6`, and
  `¬ ResidualGapThree`.  (Witnesses the word class and the non-residual branch;
  NOT a witness of the `m ≥ 3` residual corridor, which is open.)
* `s97_arithmetic_witnesses` — closed-numeral `decide`: rank parity
  `0%2=0, 1%2=1`, layer offsets `-1+2=1`, `-1+4=3`, successor counts `3+4=7`,
  `2+2+2+2=8`, span `6≠10`, threshold `3≤3`.

## 5. What the two layers give, precisely

**B+2.** In the black-`v` corridor the bottom-sheet descent produces a first
`.east` arrival on B+2.  Section 1/2 proves its rank is **even** in both cases:

| `s₀` colour | critical B+2 arrival | rank parity | consequence |
| :-- | :-- | :-- | :-- |
| white | `s₅ = nextPhase⁷ u` | even (white `E→S`) | 12-step descent continues |
| black | `s₁ = nextPhase³ u` | even (white `E→S`) | descent continues |

The lower gate `e` is black = odd rank, so the staircase never lands on it in
one descent.  This is the *complete* rank-parity obstruction on B+2 — and it is
a **necessary condition that is automatically true**, i.e. it is exactly the
reason the parity route alone cannot kill the residual.

**B+4.** The upper gate layer carries exactly one black `E→N` gate `i₀` (odd
rank) and one white `C₀` (even rank); this is consistent and was the input
BP126 used to kill the white-`v` case.  There is no remaining obstruction on
B+4: `ResidualGapThree → Branch3B6BlackVCase` (white-`v` dead) is re-used
through `S84.s84_residual_forces_black_v`.

## 6. Why the parity route cannot work (the arithmetic identity)

* `s97_rankParity_iff_lower_gate`: `stableRank (nextPhase⁷ u) % 2 = 1`
  ⟺ `nextPhase⁷ u = e` (the geometric lower-gate identification, i.e.
  `BP130.BottomSheetDisplacement`).  The parity fact is not an independent
  parity invariant; it is the displacement law.
* `s97_blackV_obligation_iff_not_residual`: `(ResidualGapThree → ¬ Branch3B6BlackVCase)`
  ⟺ `¬ ResidualGapThree`.
* Combining: the rank-parity kill needs `ResidualGapThree → SeventhSuccRankOdd`
  (`nextPhase⁷ u = e`), which is `¬ ResidualGapThree`.  Meanwhile §5 proves
  `ResidualGapThree → ¬ SeventhSuccRankOdd`.  So the parity route pins the
  *opposite* parity to what the kill requires — a proved dead end.

## 7. What remains open (honest)

* `s97_rankParity_kill_open` (named `def … : Prop`) — the residual → black-`v`
  impossible obligation, pointwise equivalent to `¬ ResidualGapThree`.  NOT
  proved, NOT assumed.
* The 12-step descent closure still needs the lane-freshness input
  (`LaneFreshWhite` / `seam_single_nonwrapping_run` / `BottomSheetDisplacement`),
  and `m ≤ 2` loses lane freshness (`BP138.lane_collapse_m_eq_one/_two`), so no
  `m`-residue shortcut exists.
* `ResidualGapThree` remains not known inhabited (no consistent word for
  `P ≤ 26`; the span-6 search is empty to `P ≤ 82` (m=1) / `P ≤ 76` (m=2)).

## 8. Quotable sentence

> In the span-6 black-`v` residual the first `.east` arrival on B+2 is forced
> white (even rank) whether `s₀` is white (`s₅`) or black (`s₁`), while the
> lower `E→N` gate needs black (odd rank); and `stableRank s₅ % 2 = 1` is
> equivalent to `s₅ = e` (`BottomSheetDisplacement`), which is equivalent to
> `¬ ResidualGapThree`.  So B+4 is settled and the parity route on B+2 is the
> whole open problem in disguise — it cannot reduce anything.
