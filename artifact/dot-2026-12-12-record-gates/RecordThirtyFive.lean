import RecordGateRate
import RecordGateTree
import UnitDiagonal
import TwoCellAxial

/-!
# A speed limit and the short-period drift list

The search gives a restriction for all time, not just for periodic runs.
It leaves one non-diagonal possibility at period 104: a four-cell axial
translation. Neither its existence nor uniqueness of the standard read
word follows from these necessary conditions.
-/
namespace LangtonsAnt

open RecordFront.Gated

theorem RecordFront.white_half_plane_bound35 {s : State} {B : Int}
    (hp : weight s.pos ≤ B) (hw : ∀ p, B < weight p → s.board p = false) (n : Nat) :
    35 * (weight (run s n).pos - B - 10) ≤ 2 * (n : Int) :=
  Gated.half_plane_speed thirtyFive hp hw n

theorem RecordFront.finite_support_speed_limit35 {s : State} (hf : FiniteSupport s.board) :
    ∃ C : Int, ∀ n : Nat, 35 * (driftL1 (run s n).pos : Int) ≤ 2*(n:Int) + C :=
  Gated.finite_support_cone thirtyFive hf

theorem HighwayFrom.thirtyFive_mul_driftL1_le {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) :
    35 * driftL1 v ≤ 2 * P :=
  highway_speed thirtyFive hf h

theorem ConsistentWord.thirtyFive_mul_driftL1_le {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) :
    35 * driftL1 (wordDrift P w) ≤ 2 * P :=
  (h.realization_highway h.pos_period).thirtyFive_mul_driftL1_le (wordRealization_finite P w)

theorem ConsistentWord.thirtyFive_mul_diagonal_le {P m : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w)
    (hx : (wordDrift P w).1.natAbs = m) (hy : (wordDrift P w).2.natAbs = m) :
    35 * m ≤ P := by
  have := h.thirtyFive_mul_driftL1_le
  unfold driftL1 at this
  omega

theorem HighwayFrom.y_clock {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) : (2*v.2 - (P:Int)) % 4 = 0 :=
  (h.rotate .east).x_clock

/-- An arbitrary direction, including oblique and axial translations. -/
theorem HighwayFrom.short_drift {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hP : P ≤ 105) :
    driftL1 v ≤ 4 := by
  have hu := h.thirtyFive_mul_driftL1_le hf
  have hx := h.x_clock
  have hy := h.y_clock
  unfold driftL1 at hu ⊢
  omega

theorem HighwayFrom.three_period_lower {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hx : v.1.natAbs = 3) (hy : v.2.natAbs = 3) :
    106 ≤ P := by
  have hclock := h.x_clock
  have hu := h.thirtyFive_mul_driftL1_le hf
  unfold driftL1 at hu
  omega

theorem HighwayFrom.short_diagonal {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hp : 0 < P) (hP : P ≤ 105) (hd : v.1.natAbs = v.2.natAbs) :
    DiagonalDrift v := by
  have hu := h.short_drift hf hP
  have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_cases hx : v.1 = 0
    · exact .inr (fun hy => h.drift_ne_zero hp (Prod.ext hx hy))
    · exact .inl hx
  have hunit : ¬ UnitDiagonal.UnitDiagonalDrift v :=
    fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hp hv h
  unfold driftL1 at hu
  unfold UnitDiagonal.UnitDiagonalDrift at hunit
  unfold DiagonalDrift
  omega

/-- Below the diagonal threshold, even oblique drifts are impossible. -/
theorem HighwayFrom.below_seventy {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0 < P) (hP : P < 70) :
    TwoCellAxialDrift v ∧ P % 8 = 4 ∧ 36 ≤ P := by
  have hdiag : v.1.natAbs ≠ v.2.natAbs := by
    intro hd
    have hu := h.thirtyFive_mul_driftL1_le hf
    have ht := h.short_diagonal hf hp (by omega) hd
    unfold driftL1 at hu
    unfold DiagonalDrift at ht
    omega
  have hu := h.thirtyFive_mul_driftL1_le hf
  have hx := h.x_clock
  have hy := h.y_clock
  unfold driftL1 at hu
  have hv : TwoCellAxialDrift v := by
    have hl : v.1.natAbs + v.2.natAbs ≤ 3 := by omega
    have hm : (v.1.natAbs + v.2.natAbs) % 2 = 0 := by omega
    have ht : v.1.natAbs + v.2.natAbs = 2 := by omega
    clear hu hx hy
    unfold TwoCellAxialDrift
    omega
  have h8 := (periodic_tail_twoCellAxial_mod_eight hf hp hv h).1
  exact ⟨hv, h8, by omega⟩

def FourCellAxialDrift (v : Point) : Prop :=
  (v.1.natAbs = 4 ∧ v.2 = 0) ∨ (v.1 = 0 ∧ v.2.natAbs = 4)

theorem HighwayFrom.drift_at_104 {s : State} {T : Nat} {v : Point}
    (h : HighwayFrom s T 104 v) (hf : FiniteSupport s.board) :
    DiagonalDrift v ∨ FourCellAxialDrift v := by
  have hu := h.short_drift hf (by decide)
  have hx := h.x_clock
  have hy := h.y_clock
  have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_cases hv : v.1 = 0
    · exact .inr (fun hw => h.drift_ne_zero (by decide) (Prod.ext hv hw))
    · exact .inl hv
  have htwo : ¬ TwoCellAxialDrift v := by
    intro hv
    have := (periodic_tail_twoCellAxial_mod_eight hf (by decide) hv h).1
    omega
  unfold driftL1 at hu
  unfold TwoCellAxialDrift at htwo
  unfold DiagonalDrift FourCellAxialDrift
  omega

theorem ConsistentWord.drift_at_104 {w : Nat → Bool} (h : ConsistentWord 104 w) :
    DiagonalDrift (wordDrift 104 w) ∨ FourCellAxialDrift (wordDrift 104 w) :=
  (h.realization_highway (by decide)).drift_at_104 (wordRealization_finite 104 w)

theorem ConsistentWord.odd_diagonal_period_lower {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : (wordDrift P w).1.natAbs = (wordDrift P w).2.natAbs)
    (ho : (wordDrift P w).1.natAbs % 2 = 1) : 106 ≤ P := by
  apply Nat.le_of_not_gt
  intro hsmall
  have hu := (h.realization_highway h.pos_period).short_diagonal (wordRealization_finite P w)
    h.pos_period (by omega) hd
  unfold DiagonalDrift at hu
  omega

end LangtonsAnt

