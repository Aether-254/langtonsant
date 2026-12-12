import TrailClock
import RecordThirtyFive
import TwoCellDiagonal

/-!
# Growth and drift at period 104

The unconditional short-drift theorem leaves two possible kinds of
translation. Checkerboard balance rules out the axial one whenever
growth is 4 modulo 8, in particular for growth 12.
-/

namespace LangtonsAnt

theorem ConsistentWord.axial_four_clock {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (ha : FourCellAxialDrift (wordDrift P w)) :
    trailCharge P w = 0 ∧ (P + wordGrowth P w) % 8 = 0 := by
  unfold FourCellAxialDrift at ha
  have hs := h.short_axial_charge (by omega) (by unfold driftL1; omega)
  have h8 := h.trail_clock_mod_eight
  unfold weight at h8
  exact ⟨hs, by omega⟩

theorem ConsistentWord.diagonal_at_104_of_growth {w : Nat → Bool}
    (h : ConsistentWord 104 w) (hg : wordGrowth 104 w % 8 ≠ 0) :
    DiagonalDrift (wordDrift 104 w) := by
  rcases h.drift_at_104 with hd | ha
  · exact hd
  · have := (h.axial_four_clock ha).2
    omega

theorem HighwayFrom.diagonal_at_104_of_growth {s : State} {T : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hf : FiniteSupport s.board)
    (hg : wordGrowth 104 (fun i => readColor s (T+i)) % 8 ≠ 0) : DiagonalDrift v := by
  have hc := periodic_tail_consistent_at_start hf (by decide) h
  have hd := hc.diagonal_at_104_of_growth hg
  rw [UnitDiagonal.wordDrift_of_highway h] at hd
  change TwoCellDiagonalDrift (rotatePoint (inverseRotation (run s T).dir) v) at hd
  rw [TwoCellDiagonal.twoCellDiagonalDrift_rotatePoint] at hd
  exact hd

/-- A criterion directly on black-cell counts; no word needs to be
supplied, and either endpoint of a later period is allowed. -/
theorem HighwayFrom.diagonal_at_104_of_net_growth {s : State} {T t : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hf : FiniteSupport s.board) (ht : T ≤ t)
    {B C : List Point} (hnB : B.Nodup) (hnC : C.Nodup)
    (hb : ∀ p, p ∈ B ↔ (run s t).board p = true)
    (hc : ∀ p, p ∈ C ↔ (run s (t+104)).board p = true)
    (hg : ((C.length : Int) - B.length) % 8 ≠ 0) : DiagonalDrift v := by
  have he := HighwayFrom.net_black_growth hf (by decide) h ht hnB hnC hb hc
  apply h.diagonal_at_104_of_growth hf
  omega

/-- Both checkerboard counts are positive multiples of four, even
without assuming a direction or growth. -/
theorem ConsistentWord.trail_counts_at_104 {w : Nat → Bool}
    (h : ConsistentWord 104 w) :
    4 ≤ trailCount 104 w 1 ∧ 4 ≤ trailCount 104 w (-1) ∧
    trailCount 104 w 1 % 4 = 0 ∧ trailCount 104 w (-1) % 4 = 0 := by
  have hc := h.trail_count_mod_four
  have hs := trailCount_sum 104 w
  have hd := trailCount_diff 104 w
  unfold weight at hc
  rcases h.drift_at_104 with hh | ha
  · have hm : 2 ≤ trailCount 104 w 1 ∧ 2 ≤ trailCount 104 w (-1) :=
      h.twoCellDiagonal_checker_mixed hh
    unfold DiagonalDrift at hh
    omega
  · have hz := (h.axial_four_clock ha).1
    have hg := h.growth_pos
    unfold FourCellAxialDrift at ha
    omega

theorem ConsistentWord.growth_twelve_at_104 {w : Nat → Bool}
    (h : ConsistentWord 104 w) (hg : wordGrowth 104 w = 12) :
    DiagonalDrift (wordDrift 104 w) ∧
      ((trailCount 104 w 1 = 4 ∧ trailCount 104 w (-1) = 8) ∨
       (trailCount 104 w 1 = 8 ∧ trailCount 104 w (-1) = 4)) := by
  have hc := h.trail_counts_at_104
  have hs := trailCount_sum 104 w
  exact ⟨h.diagonal_at_104_of_growth (by omega), by omega⟩

end LangtonsAnt

