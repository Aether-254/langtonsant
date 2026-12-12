import TwoAxialSaturation
import NinePeriod

namespace LangtonsAnt

theorem HighwayFrom.axial_period_ge_148 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 148≤P := by
  by_cases ht : TwoCellAxialDrift v
  · exact periodic_tail_twoCellAxial_period_ge_148 hf hp ht h
  · obtain ⟨hpos,hdir⟩ := h T (Nat.le_refl _)
    have hpar := (axisParity_run s (T+P)).trans (axisParity_run s T).symm
    unfold axisParity weight at hpar
    rw [hpos,hdir] at hpar
    simp only at hpar
    have hs := h.thirty_eight_mul_linf hf
    have hz := h.drift_ne_zero hp
    have hn : v.1≠0 ∨ v.2≠0 := by
      by_cases hh : v.1=0
      · exact .inr (fun he => hz (Prod.ext hh he))
      · exact .inl hh
    unfold TwoCellAxialDrift at ht
    omega

theorem ConsistentWord.axial_period_ge_148 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) : 148≤P :=
  (h.realization_highway h.period_pos).axial_period_ge_148 (wordRealization_finite P w) h.period_pos hv

#print axioms HighwayFrom.axial_period_ge_148
#print axioms ConsistentWord.axial_period_ge_148

end LangtonsAnt
