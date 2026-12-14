import TideRevenue
import RayWall

/-!
# Reusing the wall pair estimate

The new and old charges use the same selected roster. A pointwise
comparison avoids any additional enumeration near the two walls.
-/
namespace LangtonsAnt.OddTransit.Tide
open TwoCellDiagonal Wall

theorem compare_fee (e m : Nat) (z : Bool) : 5*fee e m z ≤ 3*Ray.fee e m z + 3 := by
  unfold fee Ray.fee
  split <;> grind

theorem compare_ticket (P : Nat) (r : Nat → Bool) (t : Int) (b : Bool) :
    5*ticket P r t b ≤ 3*Ray.ticket P r t b + 3 := by
  by_cases h : Ray.Low P r t
  · rw [low_ticket h,Ray.low_ticket h]
    exact compare_fee _ _ _
  · rw [high_ticket h,Ray.high_ticket h]
    decide

theorem inward_price {P : Nat} {r : Nat → Bool} (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hw : 4 ≤ layerWidth P r) (b : Bool) :
    10 + ticket P r (row P r b 2) (!b) ≤
      3*(visits P r (row P r b 0)+visits P r (row P r b 2)) := by
  have := Ray.inward_price h hz hw b
  have := compare_ticket P r (row P r b 2) (!b)
  omega

end LangtonsAnt.OddTransit.Tide
