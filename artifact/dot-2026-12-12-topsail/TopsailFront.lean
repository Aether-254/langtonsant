import TopsailWindow
import FinFront

/-!
# A signed diagonal window with a previously untouched frontier

The level H here is the first *allowed* level in the observation
window: earlier visits are strictly below it. No axis-box
condition is imposed. An unaligned frontier costs c−2 extra on
the doubled scale only for odd increments: for even changes,
the endpoint and startup shifts cancel one another.

This is BOOM's endpoint argument lifted to the more general
train envelope Cap; it does not require a two-edge charge rule.
-/
namespace LangtonsAnt.Pigment.Topsail
open Palette Inlet Tack
open FinReach (pick later)
open Cairn (chart)
set_option maxHeartbeats 840000
variable {f : FiniteState} {r : Direction} {H : Int}
  {K c d t u v : Nat}

theorem Cap.frontier (a : Cap f K c d) (x : 2≤c) (b : (K:Int)<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    (c:Int)*(Bight.level r (run f.toState v).pos-H) ≤ 2*((v:Int)-t)+2*(d:Int) +
      (if (Bight.level r (run f.toState v).pos-H)%2=0 then 0
       else if (H+1)%2=axisParity (chart f.toState r) then 2-(c:Int) else (c:Int)-2) := by
  have y := a.high
  by_cases h : Bight.level r (run f.toState v).pos≤H
  · split
    · have w := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c)
        (show Bight.level r (run f.toState v).pos-H≤0 by omega)
      omega
    · have w := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c)
        (show Bight.level r (run f.toState v).pos-H+1≤0 by omega)
      rw [Int.mul_add,Int.mul_one] at w
      split <;> omega
  by_cases e : (H+1)%2=axisParity (chart f.toState r)
  · obtain ⟨j,p,w,z,m⟩ := pick (f:=f) (v:=v) (r:=r) (H:=H) (by omega) e (by omega)
    have s : t≤j := Nat.le_of_not_lt fun k => by
      have q := g j k
      rw [z.endAt,m] at q;omega
    have v := a.window z (by omega) w
    rw [m] at v
    simp only [e, ↓reduceIte]
    split at v <;> split <;> omega
  · have phase := Cairn.phase f.toState r
    unfold Cairn.bit at phase
    obtain ⟨j,p,w,z,m⟩ := pick (f:=f) (v:=v) (r:=r) (H:=H+1)
      (by omega) (by omega) (by omega)
    have s : t<j := later (by omega) g (by rw [z.endAt,m];omega)
    have u := a.window z (by omega) w
    rw [m,show Bight.level r (run f.toState v).pos-(H+1)=
      Bight.level r (run f.toState v).pos-H-1 by omega,Int.mul_sub,Int.mul_one] at u
    simp only [e, ↓reduceIte]
    split at u <;> split <;> omega

#print axioms Cap.frontier
end LangtonsAnt.Pigment.Topsail
