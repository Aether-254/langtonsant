import BandRanks

/-!
# Orient a quadrant toward the nearer horizontal edge of the patch

In layer h, one can arrange that the strict quadrant has at most h
entries, while its doubled strict count plus its ray count is at most
m−2h−1. Horizontal and vertical ties are included in the latter bill.
-/

namespace LangtonsAnt.RangePower.Root.Cone.Bands
open Patch (Guard)
noncomputable section

variable {p : Point} {A : List Point} {s : State} {h n K : Nat}

theorem split_upper (hp : p∈A) :
    count A (strict p) + count (A.map reflect) (strict (reflect p)) ≤ above A p ∧
    count A (strict p) + count (A.map reflect) (strict (reflect p)) +
      rays A p + below A p + 1 ≤ A.length := by
  let T : Point → Prop := fun z => p.2<z.2 ∧ p.1≠z.1
  let U : Point → Prop := fun z => p.2<z.2
  let V : Point → Prop := fun z => p.2≤z.2 ∧ z≠p
  let W : Point → Prop := fun z => p.2≤z.2
  have h₁ := disjoint (P:=strict p) (Q:=fun z => strict (reflect p) (reflect z))
    (R:=T) A
    (by intro z hz;simp [T,strict] at hz ⊢;omega)
    (by intro z hz;simp [T,strict,reflect] at hz ⊢;omega)
    (by intro z hz;simp [strict,reflect] at hz ⊢;omega)
  have h₂ := disjoint (P:=T) (Q:=ray false (push false p)) (R:=U) A
    (fun _ hz => hz.1)
    (by intro z hz;simp [ray,push,closed,U] at hz ⊢;omega)
    (by intro z hz;simp [ray,push,closed,T] at hz ⊢;omega)
  have h₃ := disjoint (P:=U) (Q:=ray true (push true p)) (R:=V) A
    (by intro z hz;simp [U,V,Prod.ext_iff] at hz ⊢;omega)
    (by intro z hz;simp [ray,push,closed,V,Prod.ext_iff] at hz ⊢;omega)
    (by intro z hz;simp [ray,push,closed,U] at hz ⊢;omega)
  have h₄ := cost (P:=V) (R:=W) hp (by simp [W]) (by simp [V]) (fun _ hz => hz.1)
  have h₅ := disjoint (P:=W) (Q:=fun z => z.2<p.2) (R:=fun _ => True) A
    (fun _ _ => trivial) (fun _ _ => trivial) (by intro z hz;unfold W at hz;omega)
  rw [all_count] at h₅
  rw [count_map]
  unfold above below rays
  unfold U at h₂ h₃
  omega

private theorem upper_view (g : Guard s n A K) (hp : p∈A)
    (ha : above A p < 2*(h+1)) (hb : 2*h ≤ below A p) :
    ∃ t B q, Guard t n B K ∧ q∈B ∧ visits t n q=visits s n p ∧
      count B (strict q) ≤ h ∧ 2*h+score B q+1 ≤ A.length := by
  have hv := split_upper hp
  by_cases hl : count A (strict p) ≤ count (A.map reflect) (strict (reflect p))
  · exact ⟨s,A,p,g,hp,rfl,by omega,by unfold score;omega⟩
  · have hm : reflect p ∈ A.map reflect := List.mem_map.mpr ⟨_,hp,rfl⟩
    have hu := split_upper hm
    have hr : reflect ∘ reflect=id := by funext z;simp [reflect]
    have hf : reflect (reflect p)=p := by simp [reflect]
    have hz : below (A.map reflect) (reflect p) = below A p := by
      unfold below
      rw [count_map]
      rfl
    rw [List.map_map,hr,List.map_id,hf,hz,List.length_map] at hu
    exact ⟨mirror s,A.map reflect,reflect p,g.reflect,hm,mirror_visits _ _ _,
      by omega,by unfold score;omega⟩

theorem view (g : Guard s n A K) (hp : layer A h p) :
    ∃ t B q, Guard t n B K ∧ q∈B ∧ visits t n q=visits s n p ∧
      count B (strict q) ≤ h ∧ 2*h+score B q+1 ≤ A.length := by
  obtain ⟨⟨hm,ha,hb⟩,he⟩ := hp
  by_cases hu : above A p < 2*(h+1)
  · exact upper_view g hm hu hb
  have hh : below A p < 2*(h+1) :=
    Nat.lt_of_not_ge (fun hl => he ⟨hm,Nat.le_of_not_gt hu,hl⟩)
  obtain ⟨t,ht,hv⟩ := flipped g p
  have hf : above (A.map flipY) (flipY p)=below A p := by
    unfold above below
    rw [count_map]
    simp [flipY]
  have hg : below (A.map flipY) (flipY p)=above A p := by
    unfold above below
    rw [count_map]
    simp [flipY]
  obtain ⟨u,B,q,gu,hq,hu',hc,hs⟩ := upper_view ht
    (show flipY p∈A.map flipY from List.mem_map.mpr ⟨_,hm,rfl⟩)
    (by rw [hf];exact hh) (by rw [hg];exact ha)
  rw [List.length_map] at hs
  exact ⟨u,B,q,gu,hq,hu'.trans hv,hc,hs⟩

end
end LangtonsAnt.RangePower.Root.Cone.Bands
