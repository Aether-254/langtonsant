import SpritWhite

/-!
# Black corner: the two dark cells force a second return

The same corner and heading recur at indices 20, 24 and 28.
The final read is black. The two other receipt cells on the
right stay clear of the ant throughout indices 20 to 27.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Spar (Guard beginPass)

theorem black (a : Frame s) (x : (run s 20).board (-4,0)=true) :
    Guard s ∧ Pin s 28 (-4,0) .west ∧ (run s 28).board (-4,0)=true := by
  have p := a.p
  have h : Pin s 21 (-4,-1) .south := p.next x
  have i : Pin s 22 (-3,-1) .east := h.next (p.keep a.g (by decide))
  have j : Pin s 23 (-3,0) .north := i.next (h.keep (p.keep a.e (by decide)) (by decide))
  have b := i.keep (h.keep (p.keep a.b (by decide)) (by decide)) (by decide)
  have k : Pin s 24 (-4,0) .west := j.next b
  have c := j.keep (i.keep (h.keep (p.toggle x) (by decide)) (by decide)) (by decide)
  have l : Pin s 25 (-4,1) .north := k.next c
  have y := j.keep (i.keep (h.keep (p.keep a.up (by decide)) (by decide)) (by decide)) (by decide)
  have m : Pin s 26 (-3,1) .east := l.next (k.keep y (by decide))
  have z := j.keep (i.keep (h.keep (p.keep a.a (by decide)) (by decide)) (by decide)) (by decide)
  have n : Pin s 27 (-3,0) .south := m.next (l.keep (k.keep z (by decide)) (by decide))
  have w : Pin s 28 (-4,0) .west :=
    n.next (m.keep (l.keep (k.keep (j.toggle b) (by decide)) (by decide)) (by decide))
  have u := n.keep (m.keep (l.keep (k.toggle c) (by decide)) (by decide)) (by decide)
  have t₁ := ((beginPass s (-3)).step p (by decide)).step h (by decide)
  have t₂ := (t₁.step i (by decide)).step j (by decide)
  have t₃ := (t₂.step k (by decide)).step l (by decide)
  have t := (t₃.step m (by decide)).step n (by decide)
  refine ⟨⟨?_,.inl ((t.protect (p:=(-2,1)) (by decide)).trans a.d)⟩,w,u⟩
  intro i h l
  obtain ⟨y,u⟩ := t i h l
  exact ⟨by omega,u⟩

theorem loop (a : Frame s) :
    Guard s ∧ Pin s 28 (-4,0) .west ∧ (run s 28).board (-4,0)=true := by
  cases x : (run s 20).board (-4,0) with
  | false => exact white a x
  | true => exact black a x

#print axioms black
#print axioms loop
end LangtonsAnt.Pigment.Sprit
