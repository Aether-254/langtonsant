import GaffLow

/-!
# Four cells that survive the step-40 pivot

Except at index 37, every approach through 41 lies too low
or too far east. The only exceptional cell is (−4,3).
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem Moor.outside (z : Moor s) (l : 37≤i) (m : i<42) (x : p.1≤ -4)
    (e : p≠(-4,3)) : (run s i).pos≠p := by
  intro h
  subst p
  rcases (show i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact e z.c.atP
  · rw [z.d.atP] at x;exact absurd x (by decide)
  · rw [z.e.atP] at x;exact absurd x (by decide)
  · rw [z.endAt.atP] at x;exact absurd x (by decide)
  rw [z.east41] at x;exact absurd x (by decide)

theorem Moor.bank (z : Moor s) (a : Panel s) (x : p.1≤ -4) (y : 3≤p.2)
    (e : p≠(-4,3)) : (run s 42).board p=(run s 20).board p := by
  rw [show 42=20+22 by rfl,run_add,board_unchanged_of_avoids]
  intro i l h
  rw [←run_add] at h
  by_cases b : 37≤20+i
  · exact z.outside b (by omega) x e h
  have m := z.low36 a (i:=20+i) (by omega) (by omega)
  rw [h] at m;omega

theorem Moor.tide (z : Moor s) : (run s 42).board (-5,2)=true := by
  have v : (run s 36).board (-5,2)=true := z.out.toggle z.fresh
  refine Eq.trans ?_ v
  rw [show 42=36+6 by rfl,run_add,board_unchanged_of_avoids]
  intro i l h
  rw [←run_add] at h
  by_cases b : 37≤36+i
  · exact z.outside b (by omega) (by decide) (by decide) h
  rw [show 36+i=36 by omega,z.b.atP] at h;exact absurd h (by decide)

#print axioms Moor.outside
#print axioms Moor.bank
#print axioms Moor.tide
end LangtonsAnt.Pigment.Gaff
