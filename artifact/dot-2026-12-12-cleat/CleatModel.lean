import CleatDebit
import FinNorth

/-!
# Lifting any monotone-inspection cost to all times

The cost may depend on the inspection endpoint. The aligned
hypothesis already permits lifting to a later inspection time;
monotonicity of the cost function itself is not required.
-/
namespace LangtonsAnt.Pigment.Cleat
open Palette Inlet Tack
open scoped Classical
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v w : Nat}

def Covers (fee : FiniteState → Direction → Nat → Nat → Nat) : Prop :=
  ∀ {f : FiniteState} {r : Direction} {o : Point} {t u v : Nat}, High f t r o →
    ∀ n : Nat, Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState u).pos →
      u≤v → t+26*n≤v+fee f r t v

theorem Covers.window {fee : FiniteState → Direction → Nat → Nat → Nat}
    (a : Covers fee) (z : High f t r o) (l : t≤v) :
    let y := Bight.level r (run f.toState v).pos-Bight.level r o
    13*y ≤ (v:Int)-t+fee f r t (v+y.toNat%2)-(if y%2=0 then 0 else 12) := by
  let H := Bight.level r (run f.toState v).pos
  let y := H-Bight.level r o
  change 13*y ≤ (v:Int)-t+fee f r t (v+y.toNat%2)-(if y%2=0 then 0 else 12)
  by_cases w : y≤0
  · split <;> omega
  let n := (y/2).toNat
  have jump : H=Bight.level r o+y := by unfold y;omega
  split
  next he =>
    have b := a (u:=v) (v:=v+y.toNat%2) z n (by change _ ≤ H;unfold n;omega) (by omega)
    unfold n at b
    omega
  next he =>
    have high := z.high
    have h := FinReach.aligned z
    obtain ⟨k,u,g⟩ := FinReach.forward (f:=f) (r:=r) (v:=v) (H:=H)
      (by omega) (by omega) (Int.le_refl _)
    have b := a (u:=k) (v:=v+y.toNat%2) z (n+1) (by unfold n;omega) (by omega)
    unfold n at b
    omega

#print axioms Covers.window
end LangtonsAnt.Pigment.Cleat
