import HaloCertified
import Exact132Verified
import NextBand

/-! Combine the independent global three-axis exclusion with the
checked sub-136 certificates. The remaining two-cell cases are explicit. -/
namespace LangtonsAnt.MidPeriod

theorem halo_roster_below_148 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<148) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨
      (DiagonalDrift v ∧ (P=136 ∨ P=140 ∨ P=144)) := by
  by_cases hs : EventuallyStandard s
  · left
    obtain ⟨U,z,hz,hu⟩ := hs
    have hd := hu.1.period_dvd_of_diagonal104 hz h
    exact ⟨by omega,⟨U,z,hz,hu⟩⟩
  have hlo : 136≤P := by
    apply Classical.byContradiction
    intro hn
    exact hs (physical_period_below_136 hf hp (by omega) h).2
  obtain ⟨hd,hp'⟩ | ⟨hd,_⟩ := nonstandard_cases_below_148 hf hp hP h hs
  · exact .inr ⟨hd,by omega⟩
  · have haxis : v.1.natAbs=3 ∨ v.2.natAbs=3 := by
      rcases hd with hs'|hs'
      · unfold ThreeOneDrift at hs'
        omega
      · unfold ThreeDiagonal at hs'
        omega
    have hmin := h.three_axis_lower_150 hf haxis
    omega

theorem halo_word_roster_below_148 {P : Nat} {w : Nat→Bool}
    (h : ConsistentWord P w) (hP : P<148) :
    P=104 ∨ (DiagonalDrift (wordDrift P w) ∧ (P=136 ∨ P=140 ∨ P=144)) := by
  obtain ⟨s,hf,hh,_⟩ := h.realizable h.period_pos
  rcases halo_roster_below_148 hf h.period_pos hP hh with h₀|h₁
  · exact .inl h₀.1
  · exact .inr h₁

theorem halo_roster_below_140 {s : State} {T P : Nat} {v : Point}
    (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<140) (h : HighwayFrom s T P v) :
    (P=104 ∧ EventuallyStandard s) ∨ (DiagonalDrift v ∧ P=136) := by
  rcases halo_roster_below_148 hf hp (by omega) h with h₀|⟨hd,h₁⟩
  · exact .inl h₀
  · exact .inr ⟨hd,by omega⟩

#print axioms halo_roster_below_148
#print axioms halo_word_roster_below_148
#print axioms halo_roster_below_140
end LangtonsAnt.MidPeriod
