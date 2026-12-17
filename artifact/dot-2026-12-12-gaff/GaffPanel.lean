import GaffPrior
import BoomStart

/-!
# The four additional pre-read cells

The outermost two cells use the RUDDER zero counts at
adjacent labels. The lower cells come from the first loop.
All four equalities refer to index 20 of the second span.
-/
namespace LangtonsAnt.Pigment.Gaff
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

structure Panel (s : State) : Prop where
  reach : Boom.Extent s
  frame : Tern.Frame s
  six : (run s 6).pos=(-1,1)
  up : (run s 20).board (-5,3)=false
  down : (run s 20).board (1,-3)=false
  low : (run s 20).board (-2,-2)=false
  dark : (run s 20).board (-1,-2)=true

theorem panel (z : Span f r t u o p) (l : u=t+10) : Panel (viewed f.toState u r p) := by
  have b := Boom.extent z l
  have d := Tern.receipt z l
  have r₁ := prior z l
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  obtain ⟨h,w,_⟩ := Rudder.footprint z (by omega)
  have y := (z.high.second h).at6
  have m := w 3 (.inr (by decide))
  rw [Ready,normalized] at h
  rw [normalized] at m
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  have c := Rudder.cleared z (by omega)
  have j := (Tern.shadow (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide))
    (Yard.white e.toArrival (by decide))).2.2
  refine ⟨b,d,y,?_,?_,?_,?_⟩ <;> rw [viewed,j]
  · exact Skiff.white.mp ((Skiff.upper e (by decide : (5:Int)≠1)).trans
      ((c 5).mpr (by omega)))
  · exact Skiff.white.mp ((Skiff.upper e (by decide : (-1:Int)≠1)).trans
      ((c (-1)).mpr (by omega)))
  · exact r₁.1
  exact r₁.2

#print axioms panel
end LangtonsAnt.Pigment.Gaff
