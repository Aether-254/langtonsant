import TwoAxialObstruction
import AxialRailTopTwenty

/-!
# Higher traffic at the leading three rows

The streaming certificate closes the top three cuts even with a total
budget of twenty northbound crossings. Together with thirteen crossings
at the other end, the required odd number of northbound crossings is
at least 35. No assumption is made on the growth or the period.
-/

namespace LangtonsAnt

open AxialRails.Search

theorem ConsistentWord.twoCellAxial_period_ge_140 {P : Nat} {w : Nat → Bool}
    (h : ConsistentWord P w) (hd : TwoCellAxialDrift (wordDrift P w)) : 140 ≤ P := by
  have := h.twoCellAxial_cut_bound hd bottom (Stream.close_start Stream.topTwenty)
  have := (h.twoCellAxial_period_and_growth_mod_eight hd).1
  omega

theorem periodic_tail_twoCellAxial_period_ge_140 {s : State} {T P : Nat} {v : Point}
    (hs : FiniteSupport s.board) (hP : 0 < P) (hv : TwoCellAxialDrift v)
    (h : HighwayFrom s T P v) : 140 ≤ P := by
  apply (periodic_tail_consistent_at_start hs hP h).twoCellAxial_period_ge_140
  rw [UnitDiagonal.wordDrift_of_highway h]
  exact TwoCellAxial.twoCellAxial_rotatePoint _ hv

end LangtonsAnt
