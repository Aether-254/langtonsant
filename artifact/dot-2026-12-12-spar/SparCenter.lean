import SparBounds
import SparBlack

/-!
# No center perch at step 34

A black corner leaves the obligatory white approach black.
A white corner leaves two forbidden whites, and its late western
position forces the previous horizontal heading to be east.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem center (g : Guard s) (b : Far s) (h : Pin s 34 (-1,1) .east)
    (w : (run s 33).board (-2,1)=false) : False := by
  have x : (run s 33).pos=(-2,1) := prior (i:=33) h
  have z : (run s 33).board (-2,1)=(run s 28).board (-2,1) :=
    carry (by decide) x (fun _ i j => b.mid i (by omega))
  rcases g.side with n|⟨_,y,p⟩
  · exact Bool.noConfusion (w.symm.trans (z.trans n))
  have u : (run s 32).pos=(-2,0) := (lower (i:=32) h w).1
  have v : (run s 32).board (-2,0)=false := by
    refine (carry (k:=28) (by decide) u ?_).trans y
    intro i l f
    rw [show i=28 by omega,p.atP]
    decide
  have a := Wake.travel (run s 28) 3
  rw [←run_add,show 28+3=31 by rfl,p.atP,p.face,show tax .west=1 by rfl] at a
  have m : tax (run s 31).dir≤1 := by unfold tax;split <;> omega
  simp only at a
  exact noWhite (i:=31) h (by omega) w v

#print axioms center
end LangtonsAnt.Pigment.Spar
