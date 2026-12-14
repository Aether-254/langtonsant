import FrameGallery
import FrameSight

/-!
# Aperture inequalities for late standard frames

The eastern and southern support coordinates track the current block
origin within [5,7] and [-4,3] respectively. The eastern lower bound
comes from the preceding northeast marker, not a postulated active
head at a side of the bounding rectangle.
-/
namespace LangtonsAnt.Pigment.Frame
open Palette BoardTrace
set_option maxHeartbeats 0
variable {s t : FiniteState} {a b : Int} {C : Nat} {ps : List Point}

def Aperture (ps : List Point) (a b : Int) : Prop :=
  a+5≤peak ps ∧ peak ps≤a+7 ∧ -b-4≤depth ps ∧ depth ps≤ -b+3

theorem Gallery.farther (g : Gallery s t C a b) : (C:Int)+200≤a ∧ b≤ -(C:Int)-200 := by
  have f := g.far
  omega

theorem Gallery.bounds (g : Gallery s t C a b) {p : Point} (m : p∈t.black) :
    p.1≤a+7 ∧ b-3≤p.2 ∧ (norm p:Int)≤a+(a+b).natAbs+12 := by
  have f := g.farther
  rcases g.black p m with o|⟨l,k⟩
  · have pr : p.1.natAbs≤C := Nat.le_trans (Nat.le_max_left _ _) o
    have py : p.2.natAbs≤C := Nat.le_trans (Nat.le_max_right _ _) o
    exact ⟨by omega,by omega,by omega⟩
  unfold Lane weight at k
  have x : (p.1.natAbs:Int)≤a+7 := by omega
  have y : (p.2.natAbs:Int)≤a+(a+b).natAbs+12 := by omega
  refine ⟨k.1,k.2.1,?_⟩
  unfold norm
  omega

theorem Gallery.aperture (g : Gallery s t C a b) (h : Corner t ps) :
    Aperture ps a b := by
  have f := g.farther
  have hi : peak ps≤a+7 := by
    obtain ⟨p,m,e⟩ := tip_attained (proxy ps)
    change p.1=peak ps at e
    rcases List.mem_cons.mp m with first|mem
    · rw [first] at e
      change (0:Int)=peak ps at e
      omega
    have k := g.bounds (h.sub mem)
    omega
  have top : depth ps≤ -b+3 := by
    obtain ⟨p,m,e⟩ := tip_attained (proxy (ps.map (rotatePoint .west)))
    change p.1=depth ps at e
    rcases List.mem_cons.mp m with first|mem
    · rw [first] at e
      change (0:Int)=depth ps at e
      omega
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    change -u.2=depth ps at e
    have k := g.bounds (h.sub hu)
    omega
  obtain ⟨p,m,x⟩ := g.marker
  have shown : p∈ps := by
    by_cases seen : p∈ps
    · exact seen
    have k := h.hidden p m seen
    omega
  have ex := le_peak shown
  have ey := le_depth shown
  rcases g.black p m with o|⟨_,k⟩
  · unfold norm at o
    omega
  unfold Lane weight at k
  unfold Aperture
  omega

#print axioms Gallery.aperture
end LangtonsAnt.Pigment.Frame
