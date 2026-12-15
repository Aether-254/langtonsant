import AxialLower164Conditional
import AxialRailBottomFourteen
import AxialRailTopTwentySix

namespace LangtonsAnt
open AxialRails.Search

theorem HighwayFrom.axial_period_ge_168 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : v.1=0 ∨ v.2=0) : 168≤P :=
  h.axial_period_ge_168_of_top26 Stream.bottomFourteen Stream.topTwentySix hf hp hv

theorem ConsistentWord.axial_period_ge_168 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hv : (wordDrift P w).1=0 ∨ (wordDrift P w).2=0) :
    168≤P :=
  (h.realization_highway h.period_pos).axial_period_ge_168
    (wordRealization_finite P w) h.period_pos hv

theorem ConsistentWord.twoCellAxial_period_ge_172 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hv : TwoCellAxialDrift (wordDrift P w)) : 172≤P :=
  h.twoCellAxial_period_ge_172_of_top26 Stream.bottomFourteen Stream.topTwentySix hv

theorem HighwayFrom.twoCellAxial_period_ge_172 {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom s T P v) (hf : FiniteSupport s.board) (hp : 0<P)
    (hv : TwoCellAxialDrift v) : 172≤P := by
  apply (periodic_tail_consistent_at_start hf hp h).twoCellAxial_period_ge_172
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact TwoCellAxial.twoCellAxial_rotatePoint _ hv

#print axioms HighwayFrom.axial_period_ge_168
#print axioms ConsistentWord.axial_period_ge_168
#print axioms ConsistentWord.twoCellAxial_period_ge_172
#print axioms HighwayFrom.twoCellAxial_period_ge_172
end LangtonsAnt
