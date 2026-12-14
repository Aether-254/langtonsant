import FrameBounds

namespace LangtonsAnt.Pigment.Frame
open Palette BoardTrace
set_option maxHeartbeats 0
variable {s t : FiniteState} {a b : Int} {C : Nat} {ps : List Point}

theorem Gallery.size (g : Gallery s t C a b) (h : Corner t ps) :
    2*radius s≤extent ps ∧ Gap ps := by
  have f := g.far
  have old := g.old
  have e := g.aperture h
  unfold Aperture at e
  have mx : (extent ps:Int)≤a+(a+b).natAbs+12 := by
    let z := a+(a+b).natAbs+12
    have u : extent ps≤z.toNat := by
      apply radius_le
      intro p hp
      rcases List.mem_cons.mp hp with first|mem
      · rw [first];simp [proxy,norm]
      have k := (g.bounds (h.sub mem)).2.2
      unfold z
      omega
    unfold z at u
    omega
  have minimum : peak ps≤(extent ps:Int) := by
    obtain ⟨p,m,r⟩ := tip_attained (proxy ps)
    have k := norm_le m
    change norm p≤extent ps at k
    change p.1=peak ps at r
    unfold norm at k
    omega
  unfold Gap gate
  omega

theorem Gallery.axes (g : Gallery s t C a b) (h : Corner t ps) :
    2*((east ps:Int)+1)≤(middle t.toState).1 ∧
    2*((south ps:Int)+1)≤ -(middle t.toState).2 := by
  have f := g.far
  have u := g.pose
  have e := g.aperture h
  unfold Aperture at e
  unfold Box at u
  cases hd : t.dir <;>
    simp [east,south,middle,FiniteState.toState,hd,move] <;> omega

#print axioms Gallery.size
#print axioms Gallery.axes
end LangtonsAnt.Pigment.Frame
