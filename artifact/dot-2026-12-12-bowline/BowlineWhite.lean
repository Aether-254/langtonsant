import GaffProw
import ReeveShoulder

/-!
# Two extra white-corner observations

Replaying the eight turns of SPAR yields the two side
outputs and the still-white low cell if visited at 30.
-/
namespace LangtonsAnt.Pigment.Bowline
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}
open Gaff (Panel Quiet)

theorem white (a : Tern.Frame s) (x : (run s 20).board (-4,0)=false) :
    Reeve.Chord s ∧ ((run s 30).pos=(-3,-1) → (run s 30).board (-3,-1)=false) := by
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
  have e₂ := m.keep (n.keep (k.toggle c) (by decide)) (by decide)
  have r₁ : (run s 28).board (-4,0)=true := by
    refine (Spar.carry (k:=21) (by decide) r.atP ?_).trans (p.toggle x)
    intro i l g y
    have t := Mast.equal (y.trans r.atP.symm)
    rw [show i=24 by omega,k.atP] at y;exact absurd y (by decide)
  refine ⟨⟨r,r.next r₁,f.keep e₂ (by decide)⟩,?_⟩
  intro t
  refine (Spar.carry (k:=20) (by decide) t ?_).trans a.e
  intro i l g y
  have u := Mast.equal (y.trans t.symm)
  rcases (show i=22 ∨ i=26 by omega) with rfl|rfl
  · rw [w.atP] at y;exact absurd y (by decide)
  rw [m.atP] at y;exact absurd y (by decide)

#print axioms white
end LangtonsAnt.Pigment.Bowline
