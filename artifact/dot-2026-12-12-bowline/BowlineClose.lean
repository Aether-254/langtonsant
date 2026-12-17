import BowlineRise
import BowlinePale
import BowlinePivot
import BoomPair

/-!
# A ten-update gap cannot be followed by forty-four

The argument uses the first-hit condition for the entire
quiet prefix, and the exact early (−2,2) contact for the
closing approach. No assumption excludes the 42 case.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem close (a : Panel s) (c : Quiet s) (z : Latch s) : False := by
  cases x : (run s 20).board (-4,0) with
  | true => exact dark a c x z
  | false => exact pale a x z

theorem exclusion (z : Span f r t u o p) (l : u=t+10)
    (w : Span f r u v p q) : v≠u+44 := by
  intro d
  have a := Gaff.panel z l
  have c : Quiet (viewed f.toState u r p) := fun _ g => Boom.underLevel w (by omega)
  have k := only a (Gaff.shore z l).2.2.1 c (Spar.anchor (j:=42) w (by omega)).1
  have m := Spar.middle (i:=40) w (by omega) (by decide) a.reach.chart.early k.atP
  exact close a c (latch a c k m)

#print axioms close
#print axioms exclusion
end LangtonsAnt.Pigment.Bowline
