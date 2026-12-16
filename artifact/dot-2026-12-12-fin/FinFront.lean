import FinDelay

/-!
# A signed diagonal window with a previously untouched frontier

The level H here is the first *allowed* level in the observation
window: earlier visits are strictly below it. No axis-box
condition is imposed. An unaligned frontier costs c−2 extra on
the doubled scale because it turns east one update later.
-/
namespace LangtonsAnt.Pigment.FinReach
open Palette Inlet Tack
open Skate (Rule)
open Cairn (chart chart_pos)
set_option maxHeartbeats 840000
variable {f : FiniteState} {r : Direction} {H : Int}
  {K c d t u v : Nat}

theorem later (b : 2*(radius f:Int)<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H)
    (h : H+1≤Bight.level r (run f.toState u).pos) : t<u := by
  cases u with
  | zero =>
    rw [←chart_pos,run_zero] at h
    have a := floor f r;omega
  | succ j =>
    apply Nat.lt_of_not_ge
    intro v
    have x := g j (by omega)
    have y := Cairn.climb f.toState r (t:=j) (u:=j+1) (by omega)
    omega

theorem frontier (a : Rule f K c d) (x : 2≤c) (b : (K:Int)<H)
    (g : ∀ i<t, Bight.level r (run f.toState i).pos<H) (l : t≤v) :
    (c:Int)*(Bight.level r (run f.toState v).pos-H) ≤ 2*((v:Int)-t)+2*(d:Int) +
      (if (H+1)%2=axisParity (chart f.toState r) then 0 else (c:Int)-2) := by
  have y := a.high
  by_cases h : Bight.level r (run f.toState v).pos≤H
  · have w := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg c) (show Bight.level r (run f.toState v).pos-H≤0 by omega)
    split <;> omega
  split
  next e =>
    obtain ⟨j,p,w,z,m⟩ := pick (f:=f) (v:=v) (r:=r) (H:=H) (by omega) e (by omega)
    have s : t≤j := Nat.le_of_not_lt fun k => by
      have q := g j k
      rw [z.endAt,m] at q;omega
    have v := window a x z (by omega) w
    rw [m] at v
    omega
  next e =>
    have phase := Cairn.phase f.toState r
    unfold Cairn.bit at phase
    obtain ⟨j,p,w,z,m⟩ := pick (f:=f) (v:=v) (r:=r) (H:=H+1)
      (by omega) (by omega) (by omega)
    have s : t<j := later (by omega) g (by rw [z.endAt,m];omega)
    have u := window a x z (by omega) w
    rw [m,show Bight.level r (run f.toState v).pos-(H+1)=
      Bight.level r (run f.toState v).pos-H-1 by omega,Int.mul_sub,Int.mul_one] at u
    omega

#print axioms later
#print axioms frontier
end LangtonsAnt.Pigment.FinReach
