import TernFrame

/-!
# White western corner

This branch returns to (−4,0) by index 28. Its incoming
west heading permits only one horizontal update through index
31, so even the closest of the three pivots is then too far.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
set_option maxHeartbeats 780000
variable {s : State}

theorem Frame.white (a : Frame s) (x : (run s 20).board (-4,0)=false) : Retreat s := by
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
  have t : Trace s 23 := a.tr.walk p.atP (by decide)
  exact found (t.walk j.atP (by decide)) r (by decide) (by decide) (by decide)

#print axioms Frame.white
end LangtonsAnt.Pigment.Tern
