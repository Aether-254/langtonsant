import SpanRay
import DialRecover

/-!
# Near sites and the baseline mask

The 104-step block ends at (2,−2). The next live half-strip covers
the far queries, and three more blocks suffice for every site with
x ≤ 7. The minimum realization of any phase fits in radius seven.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial Fuse Seal Fourteen
set_option maxHeartbeats 0
variable {R : Nat} {p : Point} {i : Fin 104}

theorem generous (big : 7≤R) : 416≤horizon R := by
  unfold horizon;split <;> omega

theorem zone_band (a : Zone i.val p) :
    0≤p.1 ∧ -2≤weight p ∧ weight p≤8 := by
  rcases a with ⟨j,_,rfl⟩|l
  · obtain ⟨x,u,v,_⟩ := point_live j
    exact ⟨x,u,by omega⟩
  obtain ⟨x,u,v,_⟩ := l
  omega

theorem near_contact (big : 7≤R) (a : Zone i.val p) (close : p.1≤7) :
    ∃ k<horizon R, (run (face i) k).pos=p := by
  obtain ⟨k,l,e⟩ := zone_contact a
  have b := generous big
  unfold deadline blocks at l
  exact ⟨k,by omega,e⟩

theorem in_time (hf : FrontOK) (hr : RaysOK) (big : 7≤R)
    (a : Zone i.val p) (inside : Near (point i) R p) :
    ∃ k<horizon R, (run (face i) k).pos=p := by
  by_cases e : p.1≤7
  · exact near_contact big a e
  exact reach_ray hf hr (by omega) (zone_band a).2 inside

theorem mask_box (m : p∈mask i) : 0≤p.1 ∧ p.1≤7 ∧ -3≤p.2 ∧ p.2≤3 := by
  obtain ⟨a,h⟩ := mem_mask.mp m
  have c := (stencil_bounds (mem_stencil.mpr ⟨h,Or.inr a⟩)).2
  obtain ⟨x,l,r⟩ := zone_band a
  obtain ⟨k,e⟩ := zone_iff.mp a
  obtain ⟨t,j,_,q⟩ := split_time i k
  rw [e] at q
  have z := (limits j).2.2.2
  have top : p.2≤3 := by rw [q];simp only [shift];omega
  refine ⟨x,c,?_,top⟩
  by_cases hite : ∃ u<i.val, (run root u).pos=p
  · obtain ⟨u,v,w⟩ := hite
    rw [←w,(placed root_track root_start _).1]
    exact (limits ⟨u,by omega⟩).2.2.1
  rw [face,TraceHull.untouched root i.val p (fun u v w => hite ⟨u,v,w⟩)] at h
  have mask0 := root_track.matches
  rw [root_start] at mask0
  have lo := (reach (X:=0) (Y:=0) mask0 (p:=p) (by omega) (by omega) h).2
  omega

theorem mask_inside (big : 7≤R) (m : p∈mask i) : Near (point i) R p := by
  have b := mask_box m
  have d := limits i
  unfold Near
  omega

#print axioms zone_band
#print axioms near_contact
#print axioms in_time
#print axioms mask_box
#print axioms mask_inside
end LangtonsAnt.Pigment.SpanRay
