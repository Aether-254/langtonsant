import AxialPressureClock
import AxialRailBottomFourteen
import AxialRailTopTwentyOne

namespace LangtonsAnt
open AxialRails.Search

theorem HighwayFrom.axial_period_ge_156 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 156≤P :=
  h.axial_period_ge_156_of_caps Stream.bottomFourteen Stream.topTwentyOne hf hp hv

theorem ConsistentWord.axial_period_ge_156 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) :
    156≤P := h.axial_period_ge_156_of_caps Stream.bottomFourteen Stream.topTwentyOne hv

theorem HighwayFrom.axial_candidates_below_168 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P) (hP : P<168)
    (hv : v.1=0 ∨ v.2=0) : TwoCellAxialDrift v ∧ (P=156 ∨ P=164) := by
  obtain ⟨hv',hcases⟩ := Period104Certified.axial_candidates_below_168 hf hp hP h hv
  have hmin := h.axial_period_ge_156 hf hp hv
  exact ⟨hv',by omega⟩

#print axioms HighwayFrom.axial_period_ge_156
#print axioms ConsistentWord.axial_period_ge_156
#print axioms HighwayFrom.axial_candidates_below_168
end LangtonsAnt
