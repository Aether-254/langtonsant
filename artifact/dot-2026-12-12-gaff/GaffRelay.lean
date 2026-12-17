import GaffShore
import GaffRows
import GaffBank
import PennonWhite

/-!
# Recenter the observed bend at the second endpoint

The target displacement is (−1,3). Eight pre-read colors
are transported across all 42 updates by the protected bank
and the final north departure.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Eight (s : State) : Prop where
  a : s.board (-3,1)=false
  b : s.board (-4,0)=false
  c : s.board (-4,-1)=true
  d : s.board (-5,0)=false
  e : s.board (-5,1)=false
  f : s.board (-4,1)=false
  g : s.board (-5,2)=false
  h : s.board (-4,2)=false

theorem transfer (z : Span f r t u o p) (l : u=t+10) (v₁ : v=u+42)
    (d : q=place r p (-1,3)) (m : Moor (viewed f.toState u r p)) :
    Eight (viewed f.toState v r q) := by
  have a := panel z l
  obtain ⟨x,y,h,k,n,j⟩ := shore z l
  rw [v₁,d]
  constructor
  · rw [Pennon.recenter (a:=(-4,4)) _ _ _ _ _ rfl]
    exact (m.bank a (by decide) (by decide) (by decide)).trans x
  · rw [Pennon.recenter (a:=(-5,3)) _ _ _ _ _ rfl]
    exact (m.bank a (by decide) (by decide) (by decide)).trans a.up
  · rw [Pennon.recenter (a:=(-5,2)) _ _ _ _ _ rfl]
    exact m.tide
  · rw [Pennon.recenter (a:=(-6,3)) _ _ _ _ _ rfl]
    exact (m.bank a (by decide) (by decide) (by decide)).trans y
  · rw [Pennon.recenter (a:=(-6,4)) _ _ _ _ _ rfl]
    exact (m.bank a (by decide) (by decide) (by decide)).trans h
  · rw [Pennon.recenter (a:=(-5,4)) _ _ _ _ _ rfl]
    exact (m.bank a (by decide) (by decide) (by decide)).trans k
  · rw [Pennon.recenter (a:=(-6,5)) _ _ _ _ _ rfl]
    exact (m.bank a (by decide) (by decide) (by decide)).trans n
  rw [Pennon.recenter (a:=(-5,5)) _ _ _ _ _ rfl]
  exact (m.bank a (by decide) (by decide) (by decide)).trans j

#print axioms transfer
end LangtonsAnt.Pigment.Gaff
