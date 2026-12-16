import TernShadow

/-!
# A seven-color receipt at index twenty

The precondition on (−3,−1) and (−3,−2) will follow specifically
from an immediately preceding ten-step record gap. Neither bit
is treated as automatically white for a general fresh record.
-/
namespace LangtonsAnt.Pigment.Tern
open Inlet Tack
set_option maxHeartbeats 760000
variable {s : State}

structure Frame (s : State) : Prop where
  p : Pin s 20 (-4,0) .west
  tr : Trace s 20
  up : (run s 20).board (-4,1)=false
  a : (run s 20).board (-3,1)=false
  b : (run s 20).board (-3,0)=true
  c : (run s 20).board (-2,0)=true
  d : (run s 20).board (-2,1)=true
  e : (run s 20).board (-3,-1)=false
  g : (run s 20).board (-3,-2)=false

theorem frame (a : Sweep s) (x : s.board (-3,1)=false) (l : s.board (-3,0)=false)
    (q : s.board (-3,2)=false) (w : s.board (-2,2)=false)
    (u : s.board (-4,1)=false) (j : s.board (-3,-1)=false)
    (k : s.board (-3,-2)=false) : Frame s := by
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
end LangtonsAnt.Pigment.Tern
