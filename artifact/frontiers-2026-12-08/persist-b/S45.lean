import S44
import PersistA.TwoGateDecomposition

/-!
# S45 — Round 125 (track B): the turn/rank law, and why the `TwoGate` route to `c = 2` dies

Round 124 (§127.7 of `research/persist-B-diagonal-m3-2026-11-22.md`) proposed to
finish `m = 2` by proving

    (*)  outDir w i = .south  ->  stableRank P w i = 0  ->  layer i = topLayer P w

and then deducing `c >= 2` from the two "south gates" `b0, b1` of the
`PersistA.TwoGateDecomposition` core.  **This round refutes (*)**, and refutes the
stronger reading "the core's gates are top phases": inside the kernel-certified
standard 104-step highway both fail, with explicit phases (§6).

The positive content is the *turn/rank law*, which is what the pointwise law
`(N_i)` does to the geometry.  For drift `(2, -2)` a phase's turn
(left / straight / right) is a function of the parities of `stableRank` and
`layer` alone:

* `corner_iff_rank_layer` / `corner_iff_rank_index` — the ant **turns** at `i`
  iff `rank_i + i` is odd;
* `peak_iff_rank` / `valley_iff_rank` — which of the two turns it is;
* `up_iff_rank_in` — whether the layer goes up is `rank_i` parity vs. `inDir`.

Everything is kernel-checked (no `sorry`, no `axiom`, no `native_decide`; all the
concrete `stdHighwaySE` facts are `by decide`, i.e. kernel reduction).  Axiom
audits at the end of the file.
-/

namespace LangtonsAnt
namespace S45

open DiagonalMultipleLanes

/-! ## 1. Peaks, valleys, straights: pure direction vocabulary -/

/-- A **peak**: the layer went up into `i` and down out of `i`. -/
def Peak (w : Nat → Bool) (i : Nat) : Prop :=
  layerDelta (inDir w i) = 1 ∧ layerDelta (outDir w i) = -1

/-- A **valley**: the layer went down into `i` and up out of `i`. -/
def Valley (w : Nat → Bool) (i : Nat) : Prop :=
  layerDelta (inDir w i) = -1 ∧ layerDelta (outDir w i) = 1

/-- **Straight in layer**: the layer keeps its direction across `i`. -/
def StraightMode (w : Nat → Bool) (i : Nat) : Prop :=
  layerDelta (inDir w i) = layerDelta (outDir w i)

theorem peak_cases (w : Nat → Bool) (i : Nat) :
    Peak w i ↔ (inDir w i = .north ∧ w i = true) ∨ (inDir w i = .east ∧ w i = false) := by
  unfold Peak outDir
  cases inDir w i <;> cases w i <;>
    simp [turn, Direction.left, Direction.right, layerDelta]

theorem valley_cases (w : Nat → Bool) (i : Nat) :
    Valley w i ↔ (inDir w i = .south ∧ w i = true) ∨ (inDir w i = .west ∧ w i = false) := by
  unfold Valley outDir
  cases inDir w i <;> cases w i <;>
    simp [turn, Direction.left, Direction.right, layerDelta]

theorem peak_or_valley_iff (w : Nat → Bool) (i : Nat) :
    (Peak w i ∨ Valley w i) ↔ layerDelta (inDir w i) ≠ layerDelta (outDir w i) := by
  rcases layerDelta_unit (inDir w i) with h1 | h1 <;>
    rcases layerDelta_unit (outDir w i) with h2 | h2 <;>
    simp [Peak, Valley, h1, h2]

/-- Exactly one of peak / valley / straight holds. -/
theorem peak_valley_straight_exclusive (w : Nat → Bool) (i : Nat) :
    (Peak w i ∨ Valley w i ∨ StraightMode w i) ∧
      (Peak w i → ¬ Valley w i) ∧ (Peak w i → ¬ StraightMode w i) ∧
      (Valley w i → ¬ StraightMode w i) := by
  rcases layerDelta_unit (inDir w i) with h1 | h1 <;>
    rcases layerDelta_unit (outDir w i) with h2 | h2 <;>
    simp [Peak, Valley, StraightMode, h1, h2]

/-! ## 2. The parity of the layer decides the axis, so `(N_i)` decides the turn -/

/-- `Int` reduced mod `2` is `0` or `1`. -/
theorem int_emod_two_cases (a : Int) : a % 2 = 0 ∨ a % 2 = 1 := by
  have h0 : 0 ≤ a % 2 := Int.emod_nonneg _ (by decide)
  have h1 : a % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  omega

/-- A vertical arrival (`inDir` north/south) sits on an even layer. -/
theorem layer_parity_of_vertical {w : Nat → Bool} {i : Nat}
    (hv : (inDir w i).horizontal = false) : layer (wordPos w i) % 2 = 0 := by
  rw [inDir_horizontal_eq] at hv
  rcases int_emod_two_cases (layer (wordPos w i)) with h | h
  · exact h
  · rw [h] at hv; simp at hv

/-- A horizontal arrival (`inDir` east/west) sits on an odd layer. -/
theorem layer_parity_of_horizontal {w : Nat → Bool} {i : Nat}
    (hv : (inDir w i).horizontal = true) : layer (wordPos w i) % 2 = 1 := by
  rw [inDir_horizontal_eq] at hv
  simpa using hv

/-- **Peak in rank form.**  Using `(N_i)` (`w i = (rank_i % 2 = 1)`), a peak is
`north`-side black on an even layer, or `east`-side white on an odd layer. -/
theorem peak_iff_rank {P i : Nat} {w : Nat → Bool} (h : ConsistentWord P w) (hi : i < P) :
    Peak w i ↔
      (layer (wordPos w i) % 2 = 0 ∧ Drift.stableRank P w i % 2 = 1 ∧ inDir w i = .north) ∨
      (layer (wordPos w i) % 2 = 1 ∧ Drift.stableRank P w i % 2 = 0 ∧ inDir w i = .east) := by
  rw [peak_cases]
  have hc := Drift.consistentWord_stableRank_color h hi
  constructor
  · rintro (⟨hin, hw⟩ | ⟨hin, hw⟩)
    · left
      have hv : (inDir w i).horizontal = false := by rw [hin]; rfl
      refine ⟨layer_parity_of_vertical hv, ?_, hin⟩
      rw [hc] at hw
      simpa using hw
    · right
      have hv : (inDir w i).horizontal = true := by rw [hin]; rfl
      refine ⟨layer_parity_of_horizontal hv, ?_, hin⟩
      rw [hc] at hw
      simpa using hw
  · rintro (⟨hl, hr, hin⟩ | ⟨hl, hr, hin⟩)
    · left
      refine ⟨hin, ?_⟩
      rw [hc]
      simp [hr]
    · right
      refine ⟨hin, ?_⟩
      rw [hc]
      simp [hr]

/-- **Valley in rank form.** -/
theorem valley_iff_rank {P i : Nat} {w : Nat → Bool} (h : ConsistentWord P w) (hi : i < P) :
    Valley w i ↔
      (layer (wordPos w i) % 2 = 0 ∧ Drift.stableRank P w i % 2 = 1 ∧ inDir w i = .south) ∨
      (layer (wordPos w i) % 2 = 1 ∧ Drift.stableRank P w i % 2 = 0 ∧ inDir w i = .west) := by
  rw [valley_cases]
  have hc := Drift.consistentWord_stableRank_color h hi
  constructor
  · rintro (⟨hin, hw⟩ | ⟨hin, hw⟩)
    · left
      have hv : (inDir w i).horizontal = false := by rw [hin]; rfl
      refine ⟨layer_parity_of_vertical hv, ?_, hin⟩
      rw [hc] at hw
      simpa using hw
    · right
      have hv : (inDir w i).horizontal = true := by rw [hin]; rfl
      refine ⟨layer_parity_of_horizontal hv, ?_, hin⟩
      rw [hc] at hw
      simpa using hw
  · rintro (⟨hl, hr, hin⟩ | ⟨hl, hr, hin⟩)
    · left
      refine ⟨hin, ?_⟩
      rw [hc]
      simp [hr]
    · right
      refine ⟨hin, ?_⟩
      rw [hc]
      simp [hr]

/-! ## 3. The corner law: the ant turns exactly when `rank` and `layer` parities differ -/

/-- **The corner law.**  For drift `(2,-2)` (where `w i` is `(N_i)`), the layer
changes direction across phase `i` (peak or valley) **iff** the parities of
`stableRank` and of the layer differ. -/
theorem corner_iff_rank_layer {P i : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hi : i < P) :
    layerDelta (inDir w i) ≠ layerDelta (outDir w i) ↔
      (Drift.stableRank P w i % 2 = 1 ∧ layer (wordPos w i) % 2 = 0) ∨
      (Drift.stableRank P w i % 2 = 0 ∧ layer (wordPos w i) % 2 = 1) := by
  rw [← peak_or_valley_iff, peak_iff_rank h hi, valley_iff_rank h hi]
  cases hin : inDir w i
  · have hz : layer (wordPos w i) % 2 = 0 := layer_parity_of_vertical (by rw [hin]; rfl)
    rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
      simp [hz, hr]
  · have ho : layer (wordPos w i) % 2 = 1 := layer_parity_of_horizontal (by rw [hin]; rfl)
    rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
      simp [ho, hr]
  · have hz : layer (wordPos w i) % 2 = 0 := layer_parity_of_vertical (by rw [hin]; rfl)
    rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
      simp [hz, hr]
  · have ho : layer (wordPos w i) % 2 = 1 := layer_parity_of_horizontal (by rw [hin]; rfl)
    rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
      simp [ho, hr]

/-- The corner law in phase-index form: **turn iff `rank_i + i` is odd**. -/
theorem corner_iff_rank_index {P i : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hi : i < P) :
    layerDelta (inDir w i) ≠ layerDelta (outDir w i) ↔
      (Drift.stableRank P w i % 2) + (i % 2) = 1 := by
  have hp := layer_wordPos_parity w i
  have h3 : layer (wordPos w i) % 2 = 0 ↔ i % 2 = 0 := by omega
  have h4 : layer (wordPos w i) % 2 = 1 ↔ i % 2 = 1 := by omega
  rw [corner_iff_rank_layer h hi, h3, h4]
  rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one i with hi' | hi' <;>
    simp [hr, hi']

/-- **Straight-in-layer is the complementary parity class**: the ant keeps its
layer direction exactly when `rank` and `layer` parities agree. -/
theorem straight_iff_rank_layer {P i : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hi : i < P) :
    StraightMode w i ↔
      (Drift.stableRank P w i % 2 = 1 ∧ layer (wordPos w i) % 2 = 1) ∨
      (Drift.stableRank P w i % 2 = 0 ∧ layer (wordPos w i) % 2 = 0) := by
  have hc := corner_iff_rank_layer h hi
  rcases layerDelta_unit (inDir w i) with h1 | h1 <;>
    rcases layerDelta_unit (outDir w i) with h2 | h2 <;>
    rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
    rcases int_emod_two_cases (layer (wordPos w i)) with hl | hl <;>
    simp [StraightMode, h1, h2, hr, hl] at hc ⊢

/-! ## 4. Up / down in rank form -/

/-- **The up law.**  Whether the layer goes up out of phase `i` is decided by
`rank_i` parity together with `inDir`: a `south`/`east` arrival goes up iff
`rank` is odd, a `north`/`west` arrival iff `rank` is even. -/
theorem up_iff_rank_in {P i : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hi : i < P) :
    layerDelta (outDir w i) = 1 ↔
      (Drift.stableRank P w i % 2 = 1 ∧ (inDir w i = .south ∨ inDir w i = .east)) ∨
      (Drift.stableRank P w i % 2 = 0 ∧ (inDir w i = .north ∨ inDir w i = .west)) := by
  have hc := Drift.consistentWord_stableRank_color h hi
  cases hin : inDir w i <;>
    rcases Nat.mod_two_eq_zero_or_one (Drift.stableRank P w i) with hr | hr <;>
    simp [hin, hc, hr, outDir, turn, Direction.left, Direction.right, layerDelta]

/-! ## 5. Extreme layers are peaks / valleys -/

/-- Every top-layer phase is a peak. -/
theorem top_phase_peak {P i : Nat} {w : Nat → Bool} (h : ConsistentWord P w)
    (hlv : layer (wordDrift P w) = 0) (hi : i < P) (htop : layer (wordPos w i) = topLayer P w) :
    Peak w i := by
  have hrig := TwoCellDiagonal.topLayer_phase_rigid_of_layer_zero h hlv hi htop
  unfold Peak
  rw [hrig.2.2.1, hrig.2.2.2.1]
  exact ⟨rfl, rfl⟩

/-- Every bottom-layer phase is a valley. -/
theorem bot_phase_valley {P i : Nat} {w : Nat → Bool} (h : ConsistentWord P w)
    (hlv : layer (wordDrift P w) = 0) (hi : i < P) (hbot : layer (wordPos w i) = botLayer P w) :
    Valley w i := by
  have hrig := TwoCellDiagonal.botLayer_phase_rigid_of_layer_zero h hlv hi hbot
  unfold Valley
  rw [hrig.2.2.1, hrig.2.2.2.1]
  exact ⟨rfl, rfl⟩

/-! ## 6. The `TwoGate` route of §127.7 is refuted by the standard 104-step highway

Round 124 proposed

    (*)  outDir w i = .south  ->  stableRank P w i = 0  ->  layer i = topLayer P w

in order to conclude `c >= 2` from the two "south gates" `b0, b1` of the
`PersistA.TwoGateDecomposition` core.  Both `(*)` and the stronger reading "the
core's gates are top phases" are **false** inside
`TwoCellDiagonal.stdHighwaySE` (the kernel-certified `P = 104`,
`drift = (2,-2)`, `b = c = 2` highway).  Everything below is `by decide`, i.e.
plain kernel reduction -- no `native_decide`. -/

/-- The top layer of the standard highway is `9`. -/
theorem sh_topLayer : topLayer 104 TwoCellDiagonal.stdHighwaySE = 9 := by
  set_option maxRecDepth 400000 in
  decide

/-- The bottom layer of the standard highway is `-1`. -/
theorem sh_botLayer : botLayer 104 TwoCellDiagonal.stdHighwaySE = -1 := by
  set_option maxRecDepth 400000 in
  decide

/-- `b = c = 2` in the standard highway (in `S42`'s `layerPhases` count). -/
theorem sh_counts :
    (S42.layerPhases 104 TwoCellDiagonal.stdHighwaySE
        (topLayer 104 TwoCellDiagonal.stdHighwaySE)).length = 2 ∧
      (S42.layerPhases 104 TwoCellDiagonal.stdHighwaySE
        (botLayer 104 TwoCellDiagonal.stdHighwaySE)).length = 2 := by
  constructor
  · rw [sh_topLayer]
    set_option maxRecDepth 400000 in
    decide
  · rw [sh_botLayer]
    set_option maxRecDepth 400000 in
    decide

/-- **Where `(*)` fails.**  Five rank-zero peaks of the standard highway sit on
layers `1, 1, 5, 5, 7` -- all strictly below `topLayer = 9`.  All five are
`east -> south` white peaks, i.e. exactly the shape `outDir = .south` that
`(*)` was supposed to send to the top layer. -/
theorem sh_rank_zero_peaks_interior :
    Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE 15 = 0 ∧
      Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE 25 = 0 ∧
      Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE 31 = 0 ∧
      Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE 87 = 0 ∧
      Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE 101 = 0 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE 15) = 5 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE 25) = 5 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE 31) = 7 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE 87) = 1 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE 101) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    set_option maxRecDepth 400000 in decide

/-- **`(*)` is false.**  In the standard highway a rank-zero phase leaving
`south` can sit strictly below the top layer. -/
theorem not_rank_zero_south_forces_top :
    ¬ (∀ i, i < 104 →
        Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE i = 0 →
        outDir TwoCellDiagonal.stdHighwaySE i = .south →
        layer (wordPos TwoCellDiagonal.stdHighwaySE i) =
          topLayer 104 TwoCellDiagonal.stdHighwaySE) := by
  intro hall
  have hlt : (15 : Nat) < 104 := by decide
  have hrk : Drift.stableRank 104 TwoCellDiagonal.stdHighwaySE 15 = 0 := by
    set_option maxRecDepth 400000 in decide
  have hod : outDir TwoCellDiagonal.stdHighwaySE 15 = .south := by decide
  have h15 : layer (wordPos TwoCellDiagonal.stdHighwaySE 15) =
      topLayer 104 TwoCellDiagonal.stdHighwaySE := hall 15 hlt hrk hod
  have h5 : layer (wordPos TwoCellDiagonal.stdHighwaySE 15) = 5 := by
    set_option maxRecDepth 400000 in decide
  rw [sh_topLayer] at h15
  omega

/-- A concrete `TwoGateDecomposition.Core` inside the standard highway:
`a0 = 26`, `b1 = 25`, `a1 = 16`, `b0 = 15` (two `south` gates at layer `5`,
two `west` gates at layer `4`). -/
def shCore : PersistA.FirstVisitCycle.Core 104 TwoCellDiagonal.stdHighwaySE where
  a0 := 26
  b1 := 25
  a1 := 16
  b0 := 15
  a0_lt := by decide
  b1_lt := by decide
  a1_lt := by decide
  b0_lt := by decide
  a0_rank := by
    set_option maxRecDepth 400000 in decide
  b1_rank := by
    set_option maxRecDepth 400000 in decide
  a1_rank := by
    set_option maxRecDepth 400000 in decide
  b0_rank := by
    set_option maxRecDepth 400000 in decide
  edge0 := by
    set_option maxRecDepth 800000 in decide
  edge1 := by
    set_option maxRecDepth 800000 in decide
  edge2 := by
    set_option maxRecDepth 800000 in decide
  edge3 := by
    set_option maxRecDepth 800000 in decide
  dir0 := by decide
  dir1 := by decide
  dir2 := by decide
  dir3 := by decide

/-- `core_outgoing` for `shCore` (kernel): both gates leave `south`. -/
theorem shCore_outgoing :
    outDir TwoCellDiagonal.stdHighwaySE shCore.b0 = .south ∧
      outDir TwoCellDiagonal.stdHighwaySE shCore.b1 = .south := by
  have h := PersistA.TwoGateDecomposition.core_outgoing
    TwoCellDiagonal.stdHighwaySE_consistent shCore
  exact ⟨h.2.2.2, h.2.1⟩

/-- **The core route dies.**  The `TwoGateDecomposition` core of the standard
highway has both `south` gates on layer `5`, i.e. **not** on the top layer `9`.
So `c >= 2` cannot be obtained from `exists_two_gate_decomposition` plus
extreme-layer rigidity: the two gates are interior peaks, not top phases. -/
theorem shCore_gates_interior :
    layer (wordPos TwoCellDiagonal.stdHighwaySE shCore.b0) = 5 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE shCore.b1) = 5 ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE shCore.b0) ≠
        topLayer 104 TwoCellDiagonal.stdHighwaySE ∧
      layer (wordPos TwoCellDiagonal.stdHighwaySE shCore.b1) ≠
        topLayer 104 TwoCellDiagonal.stdHighwaySE := by
  have h0 : layer (wordPos TwoCellDiagonal.stdHighwaySE shCore.b0) = 5 := by
    set_option maxRecDepth 400000 in decide
  have h1 : layer (wordPos TwoCellDiagonal.stdHighwaySE shCore.b1) = 5 := by
    set_option maxRecDepth 400000 in decide
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [h0, sh_topLayer]; decide
  · rw [h1, sh_topLayer]; decide

end S45
end LangtonsAnt

#print axioms LangtonsAnt.S45.int_emod_two_cases
#print axioms LangtonsAnt.S45.peak_cases
#print axioms LangtonsAnt.S45.valley_cases
#print axioms LangtonsAnt.S45.peak_or_valley_iff
#print axioms LangtonsAnt.S45.peak_valley_straight_exclusive
#print axioms LangtonsAnt.S45.peak_iff_rank
#print axioms LangtonsAnt.S45.valley_iff_rank
#print axioms LangtonsAnt.S45.corner_iff_rank_layer
#print axioms LangtonsAnt.S45.corner_iff_rank_index
#print axioms LangtonsAnt.S45.straight_iff_rank_layer
#print axioms LangtonsAnt.S45.up_iff_rank_in
#print axioms LangtonsAnt.S45.top_phase_peak
#print axioms LangtonsAnt.S45.bot_phase_valley
#print axioms LangtonsAnt.S45.sh_topLayer
#print axioms LangtonsAnt.S45.sh_botLayer
#print axioms LangtonsAnt.S45.sh_counts
#print axioms LangtonsAnt.S45.sh_rank_zero_peaks_interior
#print axioms LangtonsAnt.S45.not_rank_zero_south_forces_top
#print axioms LangtonsAnt.S45.shCore
#print axioms LangtonsAnt.S45.shCore_outgoing
#print axioms LangtonsAnt.S45.shCore_gates_interior
