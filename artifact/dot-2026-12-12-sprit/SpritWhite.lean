import SpritFrame
import SparWhite

/-!
# White corner: exact return on the eighth update

The upper five receipt bits are sufficient. At index 28 both
upper outputs have been consumed, and the corner is black.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Spar (Guard beginPass)

theorem white (a : Frame s) (x : (run s 20).board (-4,0)=false) :
    Guard s ∧ Pin s 28 (-4,0) .west ∧ (run s 28).board (-4,0)=true := by
  have p := a.p
  have v : Pin s 21 (-4,1) .north := p.next x
  have w : Pin s 22 (-3,1) .east := v.next (p.keep a.up (by decide))
  have h := v.keep (p.keep a.a (by decide)) (by decide)
  have j : Pin s 23 (-3,0) .south := w.next h
  have b := w.keep (v.keep (p.keep a.b (by decide)) (by decide)) (by decide)
  have k : Pin s 24 (-2,0) .east := j.next b
  have c := j.keep (w.keep (v.keep (p.keep a.c (by decide)) (by decide))
    (by decide)) (by decide)
  have n : Pin s 25 (-2,1) .north := k.next c
  have d := k.keep (j.keep (w.keep (v.keep (p.keep a.d (by decide))
    (by decide)) (by decide)) (by decide)) (by decide)
  have m : Pin s 26 (-3,1) .west := n.next d
  have f : Pin s 27 (-3,0) .south :=
    m.next (n.keep (k.keep (j.keep (w.toggle h) (by decide)) (by decide)) (by decide))
  have r : Pin s 28 (-4,0) .west :=
    f.next (m.keep (n.keep (k.keep (j.toggle b) (by decide)) (by decide)) (by decide))
  have e₁ := m.keep (n.toggle d) (by decide)
  have e₂ := m.keep (n.keep (k.toggle c) (by decide)) (by decide)
  have c₁ := j.keep (w.keep (v.keep (p.toggle x) (by decide)) (by decide)) (by decide)
  have c₂ := f.keep (m.keep (n.keep (k.keep c₁ (by decide)) (by decide)) (by decide)) (by decide)
  refine ⟨?_,r,c₂⟩
  refine ⟨?_,.inr ⟨f.keep e₁ (by decide),f.keep e₂ (by decide),r⟩⟩
  have t₁ := ((beginPass s (-2)).step p (by decide)).step v (by decide)
  have t₂ := (t₁.step w (by decide)).step j (by decide)
  have t₃ := (t₂.step k (by decide)).step n (by decide)
  exact (t₃.step m (by decide)).step f (by decide)


#print axioms white
end LangtonsAnt.Pigment.Sprit
