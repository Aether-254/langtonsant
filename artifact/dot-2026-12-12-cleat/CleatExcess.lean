import CleatWindow
import CleatWitness

/-!
# Excess speed gives an actual charged endpoint

The observation cutoff is v for an even level difference and
at most v+1 in every case. Each charged endpoint is itself a
SILL vacancy, not merely a defect in an auxiliary estimate.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

theorem Covers.excess (c : Covers cost) (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    let e := v+y.toNat%2
    (v:Int)-t+(if y%2=0 then 6 else -6)<13*y →
      ∃ j p, t+10≤j ∧ j≤e ∧ (Ends f r t 10 j ∨ Ends f r t 18 j) ∧ Bight.level r o+2≤Bight.level r p ∧
        Record f.toState j r p ∧ Sill.Vacant f.toState j r p := by
  intro y e h
  by_cases a : 0<count f r t 10 e
  · obtain ⟨j,u,x⟩ := positive.mp a
    obtain ⟨p,b,y⟩ := x.receiver z (.inl rfl)
    exact ⟨j,p,b,u,.inl x,y⟩
  by_cases b : 0<count f r t 18 e
  · obtain ⟨j,u,x⟩ := positive.mp b
    obtain ⟨p,d,y⟩ := x.receiver z (.inr rfl)
    exact ⟨j,p,d,u,.inr x,y⟩
  have x := c.without z l (Nat.eq_zero_of_not_pos a) (Nat.eq_zero_of_not_pos b)
  exact False.elim ((Int.not_lt_of_ge x) h)

theorem Covers.install {N R : Nat} (c : Covers cost) (z : High f t r o) (l : t≤v)
    (fast : (v:Int)-t+6<13*(Bight.level r (run f.toState v).pos-Bight.level r o))
    (n : N≤t+8) (b : 2*(R:Int)≤Bight.level r o) :
    ∃ j p, t+10≤j ∧ j≤v+1 ∧ Record f.toState j r p ∧
      Dock.Extension f (Bight.add f r (Sill.pivot r p)) N R 2 := by
  obtain ⟨j,p,x,y,_,h,w,d⟩ := c.excess z l (by split <;> omega)
  have m := z.high
  exact ⟨j,p,x,by omega,w,Sill.immediate w (by omega) d (by omega) (by omega)⟩

#print axioms Covers.excess
#print axioms Covers.install
end LangtonsAnt.Pigment.Cleat
