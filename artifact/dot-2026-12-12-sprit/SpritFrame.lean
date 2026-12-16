import TernShadow

/-!
# The 18-branch receipt at step twenty of the next span

The first five colors are the same as in TERN, but the two
black low-row cells need their own transfer proof.
-/
namespace LangtonsAnt.Pigment.Sprit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

open Tern (shadow)

structure Frame (s : State) : Prop where
  p : Pin s 20 (-4,0) .west
  tr : Tern.Trace s 20
  up : (run s 20).board (-4,1)=false
  a : (run s 20).board (-3,1)=false
  b : (run s 20).board (-3,0)=true
  c : (run s 20).board (-2,0)=true
  d : (run s 20).board (-2,1)=true
  e : (run s 20).board (-3,-1)=true
  g : (run s 20).board (-4,-1)=true

theorem frame (a : Sweep s) (x : s.board (-3,1)=false) (l : s.board (-3,0)=false)
    (q : s.board (-3,2)=false) (w : s.board (-2,2)=false)
    (u : s.board (-4,1)=false) (j : s.board (-3,-1)=true)
    (k : s.board (-4,-1)=true) : Frame s := by
  obtain ⟨p,tr,b⟩ := shadow a x l q w
  refine ⟨p,tr,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [b]
  · exact u
  · change (!(!s.board (-3,1)))=false
    rw [x];rfl
  · change (!s.board (-3,0))=true
    rw [l];rfl
  · exact (show Yard.shadow s.board (-2,0)=true by
      rw [←(Yard.corner a).2];exact (Yard.corners a).1)
  · change (!Yard.shadow s.board (-2,1))=true
    rw [←(Yard.corner a).2,(Yard.corners a).2.1];rfl
  · exact j
  exact k


#print axioms frame
end LangtonsAnt.Pigment.Sprit
