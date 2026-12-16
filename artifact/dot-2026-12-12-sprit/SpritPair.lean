import SpritBlack
import SpritJump
import PennonPair

/-!
# A 38-update successor after an eighteen-update span

Both branches return to the same western cell. The guard
and the return supply the two hypotheses for the final
SPAR obstructions, without a TERN two-white premise.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem away (a : Frame s) (b : Spar.Chart s) : Spar.Far s := by
  obtain ⟨g,w,_⟩ := loop a
  have h : Tern.Trace s 26 := fun i l => g.trace b i (by omega)
  exact Spar.remote (Tern.found h w (by decide) (by decide) (by decide))

theorem gap (z : Span f r t u o p) (l : u=t+18) (w : Span f r u v p q) : u+38≤v := by
  have a := receipt z l
  have b := Spar.receipt z (by omega)
  exact Pennon.guard_gap w (Brail.next z (by omega) w) b (loop a).1 (away a b)

#print axioms away
#print axioms gap
end LangtonsAnt.Pigment.Sprit
