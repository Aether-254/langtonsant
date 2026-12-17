import GaffLoop

/-!
# A second retreat keeps the ant below its starting level

The terminal west pin at index 24 has weight −6. It can
only return to the starting height at index 30 or later.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem sweep (a : Loop s) : Pin s 24 (-6,0) .west ∧ Wake.Below s 30 := by
  have p := a.entry
  have b := a.fuel
  have h : Pin s 19 (-5,2) .north := p.next b.e
  have i : Pin s 20 (-4,2) .east := h.next (p.keep b.g (by decide))
  have j : Pin s 21 (-4,1) .south := i.next (h.keep (p.keep b.h (by decide)) (by decide))
  have k : Pin s 22 (-5,1) .west :=
    j.next (i.keep (h.keep (p.keep a.clear (by decide)) (by decide)) (by decide))
  have l : Pin s 23 (-5,0) .south :=
    k.next (j.keep (i.keep (h.keep (p.toggle b.e) (by decide)) (by decide)) (by decide))
  have f := k.keep (j.keep (i.keep (h.keep (p.keep b.d (by decide)) (by decide))
    (by decide)) (by decide)) (by decide)
  have m : Pin s 24 (-6,0) .west := l.next f
  have t : Wake.Below s 22 := a.lower.walk i.atP (by decide)
  have u : Wake.Below s 24 := t.walk k.atP (by decide)
  exact ⟨m,u.walk m.atP (by decide)⟩

#print axioms sweep
end LangtonsAnt.Pigment.Gaff
