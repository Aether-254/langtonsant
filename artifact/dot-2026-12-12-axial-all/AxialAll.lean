import Oblique102
import TwoAxialObstruction

namespace LangtonsAnt

/-- The 108-step minimum now covers every axial displacement size, not
only the two-cell case checked by the timed rails. -/
theorem HighwayFrom.axial_period_ge_108 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 108≤P := by
  by_cases htwo : TwoCellAxialDrift v
  · exact periodic_tail_twoCellAxial_period_ge_108 hf hp htwo h
  · have hx := h.x_clock
    have hy := h.y_clock
    have hspeed := h.thirty_four_mul_linf hf
    have hzero := h.drift_ne_zero hp
    have hn : v.1≠0 ∨ v.2≠0 := by
      by_cases h0 : v.1=0
      · exact .inr (fun h1 => hzero (Prod.ext h0 h1))
      · exact .inl h0
    unfold TwoCellAxialDrift at htwo
    omega

theorem ConsistentWord.axial_period_ge_108 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) :
    108≤P :=
  (h.realization_highway h.period_pos).axial_period_ge_108 (wordRealization_finite P w) h.period_pos hv

/-- The only surviving short non-diagonal direction has period 102 and
three-one drift. Both sizes of axial candidate have been removed. -/
theorem HighwayFrom.short_diagonal_or_oblique102 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board)
    (hp : 0<P) (hu : P≤105) : DiagonalDrift v ∨ (ThreeOneDrift v ∧ P=102) := by
  rcases h.short_drift_trichotomy_34 hf hp hu with hd | ⟨ha,_,_⟩ | ho
  · exact .inl hd
  · have ha' := periodic_tail_twoCellAxial_period_ge_108 hf hp ha h
    omega
  · exact .inr ho

theorem ConsistentWord.short_diagonal_or_oblique102 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hu : P≤105) :
    DiagonalDrift (wordDrift P w) ∨ (ThreeOneDrift (wordDrift P w) ∧ P=102) :=
  (h.realization_highway h.period_pos).short_diagonal_or_oblique102 (wordRealization_finite P w) h.period_pos hu

#print axioms HighwayFrom.axial_period_ge_108
#print axioms HighwayFrom.short_diagonal_or_oblique102

end LangtonsAnt
