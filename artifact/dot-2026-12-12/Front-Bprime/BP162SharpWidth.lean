import BP161WhiteBarrierEight
import BarrierOdd

/-!
The minimum eventual diagonal-strip span for finite-support Langton ants
is exactly ten (eleven consecutive levels). No periodicity hypothesis
is required for the lower bound. No uniqueness statement is made.
-/

namespace LangtonsAnt.WhiteBarrier

/-- Every time tail of a finite-support trajectory exits each proposed
strip of ten consecutive levels. It need not stay outside permanently. -/
theorem escapes_ten_levels (s : State) (hf : FiniteSupport s.board)
    (B : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ (weight (run s t).pos < B ∨ B + 9 < weight (run s t).pos) := by
  obtain ⟨j,hj⟩ := escapes_odd_strip Eight.barrier (by decide) _
    (finiteSupport_run s hf T) B
  refine ⟨T+j, by omega, ?_⟩
  rw [run_add]
  omega

/-- Nonzero drift with zero coordinate sum, either sign, no primitivity. -/
theorem ten_le_width {P : Nat} {w : Nat → Bool} (hc : ConsistentWord P w)
    (hd : layer (wordDrift P w) = 0) : 10 ≤ layerWidth P w := by
  have h8 := consistent_strip_width Eight.barrier hc hd
  have he := TwoCellDiagonal.layerWidth_even_of_layer_zero hc hd
  omega

theorem ten_le_width_diag {P : Nat} {w : Nat → Bool} {m : Int}
    (hc : ConsistentWord P w) (hd : wordDrift P w = (m,-m)) :
    10 ≤ topLayer P w - botLayer P w := by
  apply ten_le_width hc
  rw [hd]; change m + -m = 0; omega

/-- The bound is attained by the 104-phase standard highway. -/
theorem diagonal_width_threshold (q : Int) :
    (∃ (P : Nat) (w : Nat → Bool), ConsistentWord P w ∧
      layer (wordDrift P w) = 0 ∧ layerWidth P w ≤ q) ↔ 10 ≤ q := by
  constructor
  · rintro ⟨_, _, hc, hd, hw⟩
    have := ten_le_width hc hd
    omega
  · intro hq
    refine ⟨104, TwoCellDiagonal.stdHighwaySE, TwoCellDiagonal.stdHighwaySE_consistent, ?_, ?_⟩
    · rw [TwoCellDiagonal.stdHighwaySE_drift]; decide
    · rw [TwoCellDiagonal.stdHighwaySE_layerWidth]; exact hq

theorem standard_strip :
    ∃ s : State, FiniteSupport s.board ∧ ∀ t,
      -1 ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ 9 := by
  let w := TwoCellDiagonal.stdHighwaySE
  have hc : ConsistentWord 104 w := TwoCellDiagonal.stdHighwaySE_consistent
  refine ⟨wordRealization 104 w, wordRealization_finite _ _, ?_⟩
  intro t
  rw [hc.realization_run (by decide)]
  let j := 104 * (2 * 104) + t
  change -1 ≤ weight (wordPos (repeatWord 104 w) j) ∧
    weight (wordPos (repeatWord 104 w) j) ≤ 9
  have hlt : j % 104 < 104 := Nat.mod_lt _ (by decide)
  have hhi := layer_le_topLayer (w := w) hlt
  have hlo := botLayer_le_layer (w := w) hlt
  have hp : wordPos (repeatWord 104 w) (j % 104) = wordPos w (j % 104) :=
    congrArg Prod.fst (repeatWord_trace w (Nat.le_of_lt hlt))
  have hu : topLayer 104 w = 9 := TwoCellDiagonal.stdHighwaySE_topLayer
  have hl : botLayer 104 w = -1 := TwoCellDiagonal.stdHighwaySE_botLayer
  have hd : wordDrift 104 w = (2,-2) := TwoCellDiagonal.stdHighwaySE_drift
  rw [repeatWord_position hc.1, hp, hd]
  rw [hu] at hhi
  rw [hl] at hlo
  simp only [layer, weight, addPoint, scalePoint] at hhi hlo ⊢
  omega

/-- Exact threshold for containment of an entire time tail, among arbitrary
finite-support initial boards. The lower bound does not assume a highway. -/
theorem finite_support_strip_threshold (q : Int) :
    (∃ (s : State) (B : Int) (T : Nat), FiniteSupport s.board ∧
      ∀ t, T ≤ t → B ≤ weight (run s t).pos ∧ weight (run s t).pos ≤ B+q) ↔ 10 ≤ q := by
  constructor
  · rintro ⟨s,B,T,hf,h⟩
    obtain ⟨t,ht,he⟩ := escapes_ten_levels s hf B T
    have := h t ht
    omega
  · intro hq
    obtain ⟨s,hf,hs⟩ := standard_strip
    refine ⟨s,-1,0,hf,?_⟩
    intro t _
    have := hs t
    omega

#print axioms escapes_ten_levels
#print axioms ten_le_width
#print axioms ten_le_width_diag
#print axioms diagonal_width_threshold
#print axioms standard_strip
#print axioms finite_support_strip_threshold

end LangtonsAnt.WhiteBarrier
