import TernWhite

/-!
# The black corner followed by a black lower neighbor

Heading east into the two old-loop cells forces the excursion to
(−4,−2), where the remaining unknown bit has two safe outcomes.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
set_option maxHeartbeats 780000
variable {s : State}

theorem Frame.inside (a : Frame s) (t : Trace s 26)
    (h : Pin s 21 (-4,-1) .south) (y : (run s 21).board (-4,-1)=true) : Retreat s := by
  have p := a.p
  have i : Pin s 22 (-3,-1) .east := h.next y
  have e := h.keep (p.keep a.e (by decide)) (by decide)
  have j : Pin s 23 (-3,-2) .south := i.next e
  have k : Pin s 24 (-4,-2) .west :=
    j.next (i.keep (h.keep (p.keep a.g (by decide)) (by decide)) (by decide))
  cases x : (run s 24).board (-4,-2) with
  | true =>
    have n : Pin s 25 (-4,-3) .south := k.next x
    exact found t n (by decide) (by decide) (by decide)
  | false =>
    have n : Pin s 25 (-4,-1) .north := k.next x
    have m : Pin s 26 (-3,-1) .east :=
      n.next (k.keep (j.keep (i.keep (h.toggle y) (by decide)) (by decide)) (by decide))
    have u : Pin s 27 (-3,0) .north :=
      m.next (n.keep (k.keep (j.keep (i.toggle e) (by decide)) (by decide)) (by decide))
    have b := m.keep (n.keep (k.keep (j.keep (i.keep (h.keep (p.keep a.b (by decide))
      (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
    have v : Pin s 28 (-4,0) .west := u.next b
    exact found t v (by decide) (by decide) (by decide)

#print axioms Frame.inside
end LangtonsAnt.Pigment.Tern
