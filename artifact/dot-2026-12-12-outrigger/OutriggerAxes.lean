import OutriggerSkew

/-!
# Coordinate implications of the skew square

These are inherited necessary bounds only.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

theorem Box.axis {P : Nat} (h : Box p P) :
    226*p.1.natAbs≤15*P ∧ 226*p.2.natAbs≤15*P := by
  unfold Box at h;omega

theorem Law.box (a : Law f K) {T P : Nat} (h : Cairn.Shift f.toState T P p) :
    Box p P := box_iff.mpr (a.shift h)


#print axioms Box.axis
#print axioms Law.box
end LangtonsAnt.Pigment.Ballast
