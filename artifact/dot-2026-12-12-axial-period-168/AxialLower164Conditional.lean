import AxialCapPair

namespace LangtonsAnt
open AxialRails AxialRails.Search

private theorem from_even_phase {P : Nat} (h : 168 ≤ P) (hm : P % 8 = 4) : 172 ≤ P := by omega

theorem HighwayFrom.axial_period_ge_168_of_top26 {s : State} {T P : Nat} {v : Point}
    (hB : Stream.Closed (Stream.start true root 4 14))
    (hU : Stream.Closed (Stream.start false root 3 26))
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 168≤P := by
  by_cases he : P<168
  · have ht := Period104Certified.axial_drift_below_168
      Period104Certified.clock42_checked hf hp he h hv
    have hc := periodic_tail_twoCellAxial_period_of_cap_pair hB hU (by decide) hf hp ht h
    exact hc
  · exact Nat.le_of_not_gt he

theorem ConsistentWord.twoCellAxial_period_ge_172_of_top26 {P : Nat} {w : Nat → Bool}
    (hB : Stream.Closed (Stream.start true root 4 14))
    (hU : Stream.Closed (Stream.start false root 3 26))
    (h : ConsistentWord P w) (hv : TwoCellAxialDrift (wordDrift P w)) : 172≤P := by
  have hL := h.twoCellAxial_period_of_cap_pair hB hU (by decide) hv
  have hm := (periodic_tail_twoCellAxial_mod_eight (wordRealization_finite P w) h.period_pos hv
    (h.realization_highway h.period_pos)).1
  exact from_even_phase hL hm

#print axioms HighwayFrom.axial_period_ge_168_of_top26
#print axioms ConsistentWord.twoCellAxial_period_ge_172_of_top26
end LangtonsAnt
