import SpritForty
import ReeveTen

/-!
# An eighteen-update span forces at least 42 updates next

The corner was proved black at index 28 without assuming its
original color. The remaining obstruction only depends on
whether (−2,1) has been consumed or not.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem close (a : Frame s) (e : Boom.Extent s) (x : Pin s 38 (-1,1) .east)
    (w : (run s 37).board (-2,1)=false) : False := by
  rcases (loop a).1.side with b|⟨_,c,h⟩
  · exact Reeve.black e b x w
  exact Reeve.white ⟨h,drop a,c⟩ e x w

theorem forty_two (z : Span f r t u o p) (l : u=t+18) (w : Span f r u v p q) :
    u+42≤v := by
  have b := forty z l w
  have c := Mast.parity w
  apply Nat.le_of_not_gt
  intro m
  have h : v=u+38+2 := by omega
  have a := extent z l
  have x := (Spar.anchor w h).1.center (Reeve.trace a) (by decide) (by decide)
  exact close (receipt z l) a x
    (Spar.middle (i:=36) w h (by decide) a.chart.early x.atP)


#print axioms close
#print axioms forty_two
end LangtonsAnt.Pigment.Sprit
