import SparWhite

/-!
# Black first corner: the retreat keeps x≤−3

Only the two old-loop colors guaranteed by the preceding 10-gap
are used away from the basic high-record receipt. The estimates
start on the first update of the certified small cone.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem black (a : Tern.Frame s) (x : (run s 20).board (-4,0)=true) :
    Pass s (-3) 28 := by
  have p := a.p
  have h : Pin s 21 (-4,-1) .south := a.p.next x
  have t := ((beginPass s (-3)).step p (by decide)).step h (by decide)
  cases y : (run s 21).board (-4,-1) with
  | true =>
    have i : Pin s 22 (-3,-1) .east := h.next y
    have e := h.keep (p.keep a.e (by decide)) (by decide)
    have j : Pin s 23 (-3,-2) .south := i.next e
    have k : Pin s 24 (-4,-2) .west :=
      j.next (i.keep (h.keep (p.keep a.g (by decide)) (by decide)) (by decide))
    exact ((t.step i (by decide)).step j (by decide)).close k (by decide)
  | false =>
    have i : Pin s 22 (-5,-1) .west := h.next y
    have v := t.step i (by decide)
    cases b : (run s 22).board (-5,-1) with
    | false =>
      have j : Pin s 23 (-5,0) .north := i.next b
      have w := v.step j (by decide)
      cases c : (run s 23).board (-5,0) with
      | true =>
        have k : Pin s 24 (-6,0) .west := j.next c
        exact w.close k (by decide)
      | false =>
        have k : Pin s 24 (-4,0) .east := j.next c
        have n : Pin s 25 (-4,-1) .south :=
          k.next (j.keep (i.keep (h.keep (p.toggle x) (by decide)) (by decide)) (by decide))
        exact (w.step k (by decide)).close n (by decide)
    | true =>
      have j : Pin s 23 (-5,-2) .south := i.next b
      have w := v.step j (by decide)
      cases c : (run s 23).board (-5,-2) with
      | false =>
        have k : Pin s 24 (-6,-2) .west := j.next c
        exact w.close k (by decide)
      | true =>
        have k : Pin s 24 (-4,-2) .east := j.next c
        exact w.close k (by decide)

theorem guard (a : Tern.Frame s) : Guard s := by
  cases x : (run s 20).board (-4,0) with
  | false => exact white a x
  | true =>
    have b := black a x
    refine ⟨?_,.inl ((b.protect (p:=(-2,1)) (by decide)).trans a.d)⟩
    intro i h l
    obtain ⟨y,u⟩ := b i h l
    exact ⟨by omega,u⟩

#print axioms black
#print axioms guard
end LangtonsAnt.Pigment.Spar
