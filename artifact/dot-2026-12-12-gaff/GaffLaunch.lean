import GaffRelay
import GaffPale

/-!
# A launch from the eight-bit receipt

At index twelve the ant returns to the west-facing cell.
The reused black and white bits below are post-retreat values,
not the original colors.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Launch (s : State) : Prop where
  pale : Pale s 12
  turn : Pin s 12 (-4,0) .west
  lower : Wake.Below s 16
  b : (run s 12).board (-4,0)=true
  c : (run s 12).board (-4,-1)=true
  d : (run s 12).board (-3,-1)=true
  e : (run s 12).board (-3,0)=true
  f : (run s 12).board (-4,1)=true

theorem launch (a : Wake.Lamps s) (v : Eight s) : Launch s := by
  obtain ⟨p8,b,d⟩ := a.retreat
  have u : (run s 8).board (-4,0)=false := by rw [b];exact v.b
  have w : (run s 8).board (-4,1)=false := by rw [b];exact v.f
  have j : (run s 8).board (-3,1)=false := by rw [b];exact v.a
  have y : (run s 8).board (-4,-1)=true := by rw [b];exact v.c
  have p9 : Pin s 9 (-4,1) .north := p8.next u
  have k := p8.keep w (by decide)
  have p10 : Pin s 10 (-3,1) .east := p9.next k
  have p11 : Pin s 11 (-3,0) .south := p10.next (p9.keep (p8.keep j (by decide)) (by decide))
  have t := p10.keep (p9.keep (p8.keep a.corners.2.1 (by decide)) (by decide)) (by decide)
  have p12 : Pin s 12 (-4,0) .west := p11.next t
  have l : Wake.Below s 12 := d.walk p10.atP (by decide)
  have a₈ : Pale s 8 := by
    refine ⟨?_,?_,?_,?_⟩ <;> rw [b]
    · exact v.d
    · exact v.e
    · exact v.g
    exact v.h
  have a₁₀ := (a₈.keep p8 (by decide) (by decide)).keep p9 (by decide) (by decide)
  have a₁₂ := (a₁₀.keep p10 (by decide) (by decide)).keep p11 (by decide) (by decide)
  refine ⟨a₁₂,p12,l.walk p12.atP (by decide),?_,?_,?_,p11.toggle t,?_⟩
  · exact p11.keep (p10.keep (p9.keep (p8.toggle u) (by decide)) (by decide)) (by decide)
  · exact p11.keep (p10.keep (p9.keep (p8.keep y (by decide)) (by decide))
      (by decide)) (by decide)
  · exact p11.keep (p10.keep (p9.keep (p8.keep a.corners.1 (by decide)) (by decide))
      (by decide)) (by decide)
  exact p11.keep (p10.keep (p9.toggle k) (by decide)) (by decide)

#print axioms launch
end LangtonsAnt.Pigment.Gaff
