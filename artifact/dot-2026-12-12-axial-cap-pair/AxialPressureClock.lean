import AxialPressure
import Clock42Verified

namespace LangtonsAnt
open AxialRails.Search

/-- Once the two small wall budgets are checked, the already-proven
42-clock also excludes a larger displacement before 168. -/
theorem HighwayFrom.axial_period_ge_156_of_caps {s : State} {T P : Nat} {v : Point}
    (h14 : Stream.Closed (Stream.start true root 4 14))
    (h21 : Stream.Closed (Stream.start false root 2 21))
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 156≤P := by
  by_cases hbig : 156 ≤ P
  · exact hbig
  · have ht := Period104Certified.axial_drift_below_168
      Period104Certified.clock42_checked hf hp (by omega) h hv
    exact periodic_tail_twoCellAxial_period_ge_156_of_caps h14 h21 hf hp ht h

theorem ConsistentWord.axial_period_ge_156_of_caps {P : Nat} {w : Nat → Bool}
    (h14 : Stream.Closed (Stream.start true root 4 14))
    (h21 : Stream.Closed (Stream.start false root 2 21))
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) :
    156≤P :=
  (h.realization_highway h.period_pos).axial_period_ge_156_of_caps
    h14 h21 (wordRealization_finite P w) h.period_pos hv

#print axioms HighwayFrom.axial_period_ge_156_of_caps
#print axioms ConsistentWord.axial_period_ge_156_of_caps
end LangtonsAnt
