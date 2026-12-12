import NineSpeed
import UnitDiagonal
import BoundedMemory

/-! The new L-infinity speed estimate and the previously established
unit-diagonal exclusion give an unconditional minimum translating period. -/
namespace LangtonsAnt

theorem HighwayFrom.seventy_six_le_period {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) : 76 ≤ P := by
  have hn : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    have hne := h.drift_ne_zero hp
    by_cases he : v.1=0
    · exact .inr (fun he' => hne (Prod.ext he he'))
    · exact .inl he
  have hu : ¬ UnitDiagonal.UnitDiagonalDrift v :=
    fun hv => UnitDiagonal.no_unit_diagonal_periodic_tail' hf hp hv h
  unfold UnitDiagonal.UnitDiagonalDrift at hu
  obtain ⟨he,hd⟩ := h T (Nat.le_refl _)
  have ha := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
  unfold axisParity weight at ha
  rw [he,hd] at ha
  simp only at ha
  have := h.thirty_eight_mul_linf hf
  omega

theorem ConsistentWord.seventy_six_le_period {P : Nat} {w : Nat → Bool} (h : ConsistentWord P w) :
    76 ≤ P := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  exact hh.seventy_six_le_period hf h.period_pos

#print axioms HighwayFrom.seventy_six_le_period
#print axioms ConsistentWord.seventy_six_le_period

end LangtonsAnt
