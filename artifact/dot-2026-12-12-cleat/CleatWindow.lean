import CleatFee
import CleatModel

/-!
# The all-time quantitative diagonal inequality

For a positive odd level difference the first unaligned visit
forces an east step into the next level. Counts on this side
are measured through v+1; otherwise the cutoff is exactly v.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem Covers.without (c : Covers cost) (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    let e := v+y.toNat%2
    count f r t 10 e=0 → count f r t 18 e=0 →
       13*y ≤ (v:Int)-t+(if y%2=0 then 6 else -6) := by
  intro y e a b
  have h := c.window z l
  change 13*y ≤ (v:Int)-t+cost f r t e-(if y%2=0 then 0 else 12) at h
  rw [empty a b] at h
  split at h <;> split <;> omega


#print axioms Covers.without
end LangtonsAnt.Pigment.Cleat
