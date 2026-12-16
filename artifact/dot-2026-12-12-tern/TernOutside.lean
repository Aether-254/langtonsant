import TernInside

/-!
# The black corner followed by a white lower neighbor

The intermediate western cells have no prescribed initial
colors. Both possible departures from (−5,−1) are checked.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
set_option maxHeartbeats 790000
variable {s : State}

theorem Frame.outside (a : Frame s) (t : Trace s 26)
    (x : (run s 20).board (-4,0)=true) (h : Pin s 21 (-4,-1) .south)
    (y : (run s 21).board (-4,-1)=false) : Retreat s := by
  have p := a.p
  have i : Pin s 22 (-5,-1) .west := h.next y
  cases b : (run s 22).board (-5,-1) with
  | false =>
    have j : Pin s 23 (-5,0) .north := i.next b
    cases c : (run s 23).board (-5,0) with
    | true =>
      have k : Pin s 24 (-6,0) .west := j.next c
      exact found t k (by decide) (by decide) (by decide)
    | false =>
      have k : Pin s 24 (-4,0) .east := j.next c
      have n : Pin s 25 (-4,-1) .south :=
        k.next (j.keep (i.keep (h.keep (p.toggle x) (by decide)) (by decide)) (by decide))
      have m : Pin s 26 (-3,-1) .east :=
        n.next (k.keep (j.keep (i.keep (h.toggle y) (by decide)) (by decide)) (by decide))
      have e := n.keep (k.keep (j.keep (i.keep (h.keep (p.keep a.e (by decide))
        (by decide)) (by decide)) (by decide)) (by decide)) (by decide)
      have u : Pin s 27 (-3,-2) .south := m.next e
      exact found t u (by decide) (by decide) (by decide)
  | true =>
    have j : Pin s 23 (-5,-2) .south := i.next b
    cases c : (run s 23).board (-5,-2) with
    | false =>
      have k : Pin s 24 (-6,-2) .west := j.next c
      exact found t k (by decide) (by decide) (by decide)
    | true =>
      have k : Pin s 24 (-4,-2) .east := j.next c
      cases f : (run s 24).board (-4,-2) with
      | false =>
        have n : Pin s 25 (-4,-3) .south := k.next f
        exact found t n (by decide) (by decide) (by decide)
      | true =>
        have n : Pin s 25 (-4,-1) .north := k.next f
        have m : Pin s 26 (-5,-1) .west :=
          n.next (k.keep (j.keep (i.keep (h.toggle y) (by decide)) (by decide)) (by decide))
        exact found t m (by decide) (by decide) (by decide)

theorem Frame.pass (a : Frame s) : Retreat s := by
  cases x : (run s 20).board (-4,0) with
  | false => exact a.white x
  | true =>
    have h : Pin s 21 (-4,-1) .south := a.p.next x
    have b : Trace s 21 := a.tr.walk a.p.atP (by decide)
    have t : Trace s 26 := b.walk h.atP (by decide)
    cases y : (run s 21).board (-4,-1) with
    | true => exact a.inside t h y
    | false => exact a.outside t x h y

#print axioms Frame.outside
#print axioms Frame.pass
end LangtonsAnt.Pigment.Tern
