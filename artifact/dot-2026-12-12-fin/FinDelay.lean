import FinNorth

/-!
# A bound from one high record to any later update

No endpoint-alignment or further-record hypothesis is needed.
Overshooting by at most one update to an aligned level costs
two on the doubled time scale, but gains at least c on the left.
-/
namespace LangtonsAnt.Pigment.FinReach
open Palette Inlet Tack
open Skate (Rule)
set_option maxHeartbeats 870000
variable {f : FiniteState} {r : Direction} {o : Point}
  {K c d t v : Nat}

theorem even (a : Rule f K c d) (z : Record f.toState t r o)
    (b : (K:Int)<Bight.level r o) (n : Nat)
    (h : Bight.level r o+2*(n:Int)≤Bight.level r (run f.toState v).pos) :
    (c:Int)*(2*(n:Int)) ≤ 2*((v:Int)-t)+2*(d:Int) := by
  have x := a.high
  obtain ⟨u,p,k,l,g,m⟩ := through ⟨z,by omega⟩ n h
  have w := a.bound g b
  rw [show Bight.level r p-Bight.level r o=2*(n:Int) by omega] at w
  omega

theorem window (a : Rule f K c d) (x : 2≤c)
    (z : Record f.toState t r o) (b : (K:Int)<Bight.level r o) (l : t≤v) :
    (c:Int)*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤
      2*((v:Int)-t)+2*(d:Int) := by
  let H := Bight.level r (run f.toState v).pos
  let y := H-Bight.level r o
  change (c:Int)*y ≤ _
  by_cases w : y≤0
  · have g := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) w
    omega
  let n := (y/2).toNat
  have m : y=2*(n:Int) ∨ y+1=2*((n+1:Nat):Int) := by unfold n;omega
  rcases m with e|e
  · rw [e]
    apply even (v:=v) a z b
    change _ ≤ H
    unfold y at e
    omega
  have high := a.high
  have h := aligned (show High f t r o from ⟨z,by omega⟩)
  have jump : H=Bight.level r o+y := by unfold y;omega
  obtain ⟨k,u,g⟩ := forward (f:=f) (r:=r) (v:=v) (H:=H) (by omega) (by omega) (Int.le_refl _)
  have q := even (v:=k) a z b (n+1) (by omega)
  rw [←e,Int.mul_add,Int.mul_one] at q
  omega

theorem bound (z : High f t r o) (l : t≤v) :
    19*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ 2*((v:Int)-t)+18 :=
  window (Skate.uniform f) (by decide) z.site (by have y := z.high;omega) l

theorem conditional (e : ¬Quay.Direct f 2) :
    ∃ K : Nat, ∀ r t o v, (K:Int)<Bight.level r o → Record f.toState t r o → t≤v →
      22*(Bight.level r (run f.toState v).pos-Bight.level r o) ≤ 2*((v:Int)-t)+4 := by
  obtain ⟨k,h⟩ := Skate.obstruction e
  exact ⟨k,fun _ _ _ _ b z l => window h (by decide) z b l⟩

#print axioms even
#print axioms window
#print axioms bound
#print axioms conditional
end LangtonsAnt.Pigment.FinReach
