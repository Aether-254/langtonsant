import BoomBack
import SparBlack

/-!
# The (−3,1) bit after the white bend

This site is touched twice, at 22 and 26. To certify its
value at 30 it suffices to carry it from step 27, since any
earlier hit of the same site differs by a multiple of four.
-/
namespace LangtonsAnt.Pigment.Boom
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem white (a : Tern.Frame s) (x : (run s 20).board (-4,0)=false)
    (z : (run s 30).pos=(-3,1)) : (run s 30).board (-3,1)=false := by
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
  have b' : (run s 26).board (-3,1)=true :=
    n.keep (k.keep (j.keep (w.toggle h) (by decide)) (by decide)) (by decide)
  exact (Spar.carry (k:=27) (by decide) z (by intro i l d;omega)).trans (m.toggle b')

theorem duck (a : Tern.Frame s) (x : (run s 20).board (-4,0)=true) :
    (run s 23).pos≠(-3,0) := by
  have h : Pin s 21 (-4,-1) .south := a.p.next x
  cases y : (run s 21).board (-4,-1) with
  | true =>
    have i : Pin s 22 (-3,-1) .east := h.next y
    have e := h.keep (a.p.keep a.e (by decide)) (by decide)
    have j : Pin s 23 (-3,-2) .south := i.next e
    rw [j.atP];decide
  | false =>
    have i : Pin s 22 (-5,-1) .west := h.next y
    have j := Wake.travel (run s 22) 1
    rw [←run_add,show 22+1=23 by rfl,i.atP,i.face,show tax .west=1 by rfl] at j
    intro e
    have b : tax (run s 23).dir≤1 := by unfold tax;split <;> omega
    rw [e] at j;simp only at j;omega

#print axioms white
#print axioms duck
end LangtonsAnt.Pigment.Boom
