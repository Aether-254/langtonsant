import TopsailBound
import FinNorth

/-!
# A bound from one high record to any later update

No endpoint-alignment or further-record hypothesis is needed.
Overshooting by at most one update to an aligned level costs
two on the doubled time scale, but gains at least c on the left.

This is BOOM's endpoint argument lifted to the more general
train envelope Cap; it does not require a two-edge charge rule.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open FinReach (through aligned forward)
set_option maxHeartbeats 870000
variable {f : FiniteState} {r : Direction} {o : Point}
  {K c d t v : Nat}

theorem Cap.even (a : Cap f K c d) (z : Record f.toState t r o)
    (b : (K:Int)<Bight.level r o) (n : Nat)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState v).pos) :
    (c:Int)*(2*(n:Int)) ≤ 2*((v:Int)-t)+2*(d:Int) := by
  have x := a.high
  obtain ⟨u,p,k,l,g,m⟩ := through ⟨z,by omega⟩ n h
  have w := a.bound g b
  rw [show Bight.level r p-Bight.level r o=2*(n:Int) by omega] at w
  omega

theorem Cap.window (a : Cap f K c d)
    (z : Record f.toState t r o) (b : (K:Int)<Bight.level r o) (l : t≤v) :
    (c:Int)*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤
      2*((v:Int)-t)+2*(d:Int) -
        (if (Bight.level r (run f.toState v).pos-Bight.level r o)%2=0 then 0 else (c:Int)-2) := by
  let H := Bight.level r (run f.toState v).pos
  let y := H-Bight.level r o
  change (c:Int)*y ≤ _ + _ - (if y%2=0 then 0 else (c:Int)-2)
  by_cases w : y≤0
  · split
    · have g := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) w
      omega
    · have g := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (show y+1≤0 by omega)
      rw [Int.mul_add,Int.mul_one] at g;omega
  let n := (y/2).toNat
  have jump : H=Bight.level r o+y := by unfold y;omega
  split
  next he =>
    have e : y=2*(n:Int) := by unfold n;omega
    have a := a.even (v:=v) z b n (by change _ ≤ H;omega)
    rw [←e] at a;omega
  next he =>
    have e : y+1=2*((n+1:Nat):Int) := by unfold n;omega
    have high := a.high
    have h := aligned (show High f t r o from ⟨z,by omega⟩)
    obtain ⟨k,u,g⟩ := forward (f:=f) (r:=r) (v:=v) (H:=H) (by omega) (by omega) (Int.le_refl _)
    have q := a.even (v:=k) z b (n+1) (by omega)
    rw [←e,Int.mul_add,Int.mul_one] at q
    omega

theorem Cap.any (a : Cap f K c d) (x : 2≤c)
    (z : Record f.toState t r o) (b : (K:Int)<Bight.level r o) (l : t≤v) :
    (c:Int)*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤
      2*((v:Int)-t)+2*(d:Int) := by
  have w := a.window z b l
  split at w <;> omega

#print axioms Cap.even
#print axioms Cap.window
#print axioms Cap.any
end LangtonsAnt.Pigment.Topsail
