import BrailEarly

/-!
# Location and colors of the late contact

A contact at (−2,2) at 16 cannot follow the deep return.
Both remaining alternatives keep index 13 west of column −3.
The two approach colors have not changed since index eight.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Spur (s : State) : Prop where
  away : (run s 13).pos.1≤ -4
  visit : Pin s 16 (-2,2) .east
  drop : Pin s 17 (-2,1) .south
  here : Pin s 18 (-3,1) .west

theorem away (a : Launch s) (h : (run s 16).pos=(-2,2)) :
    (run s 13).pos.1≤ -4 := by
  cases a.turn with
  | west b m _ =>
    have v := west (i:=13) b (by decide)
    omega
  | side b _ =>
    have v := west (i:=13) b (by decide)
    simp only at v;omega
  | deep b _ _ =>
    rw [b.atP] at h;exact False.elim (absurd h (by decide))

theorem spur (a : Bow s 0) (h : (run s 16).pos=(-2,2)) : Spur s := by
  have x := away a.toLaunch h
  have z := a.toLaunch.fifteen
  have v : Pin s 16 (-2,2) .east :=
    ⟨h,Mast.from_left (move_into s 15) (by rw [show 15+1=16 by rfl,h];simp only;omega)⟩
  have y : (run s 16).board (-2,2)=false := by
    refine (Spar.carry (k:=12) (by decide) h ?_).trans (Mast.first12 a.lamps a.pale.y)
    intro i l m b
    rw [show i=12 by omega] at b
    exact early a (ridge a.toLaunch (by rw [b];rfl))
  have p : Pin s 17 (-2,1) .south := v.next y
  have c : (run s 17).board (-2,1)=false := by
    refine (Spar.carry (k:=12) (by decide) p.atP ?_).trans (Mast.below12 a.lamps a.pale.z)
    intro i l m b
    have u := Mast.equal (b.trans p.atP.symm)
    rw [show i=13 by omega] at b
    rw [b] at x;exact absurd x (by decide)
  exact ⟨x,v,p,p.next c⟩

#print axioms away
#print axioms spur
end LangtonsAnt.Pigment.Brail
