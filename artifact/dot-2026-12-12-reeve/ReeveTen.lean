import ReeveShoulder
import BoomPair

/-!
# Ten updates force at least forty-two on the next span

An alleged next gap of 40 needs the central pivot at 38.
Both colors at the western corner rule it out. The argument
uses its own ten-gap receipt and not the 34-update estimate.
-/
namespace LangtonsAnt.Pigment.Reeve
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem white (a : Chord s) (e : Boom.Extent s) (x : Pin s 38 (-1,1) .east)
    (w : (run s 37).board (-2,1)=false) : False := by
  obtain ⟨p,c⟩ := Boom.under (i:=35) x w (a.shoulder e)
  have b : (run s 29).board (-2,0)=false := a.west.keep a.clear (by decide)
  exact Boom.forbid (i:=30) p c (by decide) (by decide) b (Boom.even e.chart (by decide))
    e.down31 a.low

theorem close (a : Tern.Frame s) (e : Boom.Extent s) (x : Pin s 38 (-1,1) .east)
    (w : (run s 37).board (-2,1)=false) : False := by
  rcases chord a with b|b
  · exact black e b x w
  exact white b e x w

theorem gap (z : Span f r t u o p) (l : u=t+10) (w : Span f r u v p q) :
    u+42≤v := by
  have b := Boom.gap z l w
  have c := Mast.parity w
  apply Nat.le_of_not_gt
  intro m
  have h : v=u+38+2 := by omega
  have a := Boom.extent z l
  have x := (Spar.anchor w h).1.center (trace a) (by decide) (by decide)
  exact close (Tern.receipt z l) a x
    (Spar.middle (i:=36) w h (by decide) a.chart.early x.atP)

#print axioms white
#print axioms close
#print axioms gap
end LangtonsAnt.Pigment.Reeve
