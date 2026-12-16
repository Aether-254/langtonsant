import CleatPadded
import CleatLimit

/-!
# Verified quantitative speed, receiver and edit statements

The displayed cost is the actual count-based function.
No auxiliary rate hypothesis remains in the conclusions.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem verified : Covers cost := by
  intro f r o t u v z n h l
  exact aligned z n h l

theorem window (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    13*y ≤ (v:Int)-t+cost f r t (v+y.toNat%2)-(if y%2=0 then 0 else 12) :=
  verified.window z l

theorem without (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    let e := v+y.toNat%2
    count f r t 10 e=0 → count f r t 18 e=0 →
       13*y ≤ (v:Int)-t+(if y%2=0 then 6 else -6) :=
  verified.without z l

theorem excess (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    let e := v+y.toNat%2
    (v:Int)-t+(if y%2=0 then 6 else -6)<13*y →
      ∃ j p, t+10≤j ∧ j≤e ∧ (Ends f r t 10 j ∨ Ends f r t 18 j) ∧ Bight.level r o+2≤Bight.level r p ∧
        Record f.toState j r p ∧ Sill.Vacant f.toState j r p :=
  verified.excess z l

theorem install {N R : Nat} (z : High f t r o) (l : t≤v)
    (fast : (v:Int)-t+6<13*(Bight.level r (run f.toState v).pos-Bight.level r o))
    (n : N≤t+8) (b : 2*(R:Int)≤Bight.level r o) :
    ∃ j p, t+10≤j ∧ j≤v+1 ∧ Record f.toState j r p ∧
      Dock.Extension f (Bight.add f r (Sill.pivot r p)) N R 2 :=
  verified.install z l fast n b

theorem conditional (e : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ r t o v, (K:Int)<Bight.level r o → Record f.toState t r o → t≤v →
      let y := Bight.level r (run f.toState v).pos-Bight.level r o
      13*y ≤ (v:Int)-t+(if y%2=0 then 6 else -6) :=
  verified.conditional e

#print axioms verified
#print axioms window
#print axioms without
#print axioms excess
#print axioms install
#print axioms conditional
end LangtonsAnt.Pigment.Cleat
