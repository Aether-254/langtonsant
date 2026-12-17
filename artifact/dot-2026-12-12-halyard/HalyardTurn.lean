import HalyardReturn

/-!
# The intervening turn is incompatible with the earlier crossing

At the only possible earlier crossing, the ant cannot have
read (−1,−2) on step 31. That cell is still black at 35, so
the path at 36 is too far from the required predecessor at 37.
-/
namespace LangtonsAnt.Pigment.Halyard
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)


theorem noJump (u : (run s i).pos=(x,y)) (w : (run s (i+1)).pos=(x-1,y+2)) : False := by
  have h := move_into s i
  rw [u,w] at h
  cases d : (run s (i+1)).dir <;> rw [d] at h <;> simp only [move,Prod.mk.injEq] at h <;> omega

theorem noTurn (a : Panel s) (p : Pin s 38 (-1,-1) .east)
    (c : (run s 38).board (-1,-1)=true) : False := by
  obtain ⟨u,w⟩ := second a p c
  have b := returned p u w
  have m : (run s 31).pos≠(-1,-2) := by
    intro h
    exact noJump h (by rw [show (-2:Int)+2=0 by decide];exact b)
  have v : Pin s 35 (-1,-2) .south := u.next w
  have g : (run s 35).board (-1,-2)=true :=
    (Boom.keep v.atP m).trans (dark28 a)
  have y : Pin s 36 (0,-2) .east := v.next g
  have h := move_into s 36
  rw [y.atP,Spar.prior (i:=37) p] at h
  cases d : (run s 37).dir <;> rw [d] at h <;> exact absurd h (by decide)

theorem noCenter (a : Panel s) (c : Quiet s) (p : Pin s 40 (0,0) .east)
    (w : (run s 39).board (-1,0)=false) : False := by
  obtain ⟨u,b⟩ := Boom.under (i:=37) p w (plain37 a c)
  exact noTurn a u b

#print axioms noJump
#print axioms noTurn
#print axioms noCenter
end LangtonsAnt.Pigment.Halyard
