import ObliqueNext
import Delay134

namespace LangtonsAnt.MidPeriod

theorem checked_oblique134 : ObliqueExclusionThrough 134 :=
  fun {_ _} hp hc q hd => RankPorts.Delay.no_three_one hp hc q hd

/-- A genuinely oblique drift of magnitudes 3 and 1 needs period 138
or higher in any orientation on a finite-support board. -/
theorem three_one_period_at_least_138 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hd : ThreeOneDrift v) : 138≤P := by
  have hp : 6<P := by
    have hbound := h.forty_two_mul_linf hf
    unfold ThreeOneDrift at hd
    omega
  obtain ⟨w,hw,q,hq⟩ := word_of_three_one hf hp hd h
  exact RankPorts.Delay.three_one_min hw q hq

theorem translation_roster_below_138 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<138)
    (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
    (DiagonalDrift v ∧ (P=128 ∨ P=132 ∨ P=136)) ∨
    (ThreeDiagonal v ∧ (P=126 ∨ P=130 ∨ P=134)) :=
  translation_roster_below_138_of_oblique checked_oblique134 hf hp hP h

theorem consistent_roster_below_138 {P : Nat} {w : Nat→Bool}
    (hc : ConsistentWord P w) (hP : P<138) :
    P=104 ∨
    (DiagonalDrift (wordDrift P w) ∧ (P=128 ∨ P=132 ∨ P=136)) ∨
    (ThreeDiagonal (wordDrift P w) ∧ (P=126 ∨ P=130 ∨ P=134)) := by
  obtain ⟨s,hf,h,_⟩ := hc.realizable hc.period_pos
  rcases translation_roster_below_138 hf hc.period_pos hP h with h₀|h₁
  · exact .inl h₀.1
  · exact .inr h₁

#print axioms checked_oblique134
#print axioms three_one_period_at_least_138
#print axioms translation_roster_below_138
#print axioms consistent_roster_below_138

end LangtonsAnt.MidPeriod
