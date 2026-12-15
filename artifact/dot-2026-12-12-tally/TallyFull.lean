import TallySlack

/-!
# The saturated case

With no spare mark, it suffices to query every mandatory black
point. Before the current block ends such a point is either visited
or survives on the next fourteen-dot support. The latter case needs
at most 78 further observations.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Fuse Seal Meter SpanRay Pocket
set_option maxHeartbeats 0
variable {i : Fin 104} {n R C : Nat} {p : Point} {ps : List Point} {f : FiniteState}

def DotOK : Prop :=
  ∀ d∈dots, ∃ k∈List.range 78, shift 1 (puppet k).1=site 2 (-2) d

theorem ink_early (d : DotOK) (m : p∈mask i) :
    ∃ k, i.val+k<182 ∧ (run (face i) k).pos=p := by
  by_cases v : ∃ k<104-i.val, (run (face i) k).pos=p
  · obtain ⟨k,l,e⟩ := v
    exact ⟨k,by omega,e⟩
  have skip := TraceHull.untouched (face i) (104-i.val) p (fun k l e => v ⟨k,l,e⟩)
  rw [face,←run_add,show i.val+(104-i.val)=104 by omega] at skip
  have z := Fuse.last.mpr ⟨(by
    rcases (mem_mask.mp m).1 with ⟨j,l,rfl⟩|a
    · exfalso
      apply v
      refine ⟨j.val-i.val,by omega,?_⟩
      rw [face,←run_add,show i.val+(j.val-i.val)=j.val by omega]
      exact (face_pose _).1
    exact Or.inr a),skip.trans (mem_mask.mp m).2⟩
  rw [rewind,List.mem_map] at z
  obtain ⟨q,h,rfl⟩ := z
  obtain ⟨k,u,w⟩ := d q h
  have l := List.mem_range.mp u
  let j : Fin 104 := ⟨k,by omega⟩
  refine ⟨104-i.val+k,by omega,?_⟩
  rw [face,←run_add,show i.val+(104-i.val+k)=104*1+j.val by simp only [j];omega,at_time]
  exact w

theorem shape_full (d : DotOK) (l : 182≤i.val+n) (small : ps.length≤(mask i).length)
    (h : Window (shape i ps).toState i n) : Signal (shape i ps).toState i := by
  have cert := (phase_prefix (i:=i) (b:=black ps) (n:=n)).mp h
  have sub : mask i ⊆ ps := by
    intro p m
    obtain ⟨k,t,e⟩ := ink_early d m
    have x := cert k (by omega)
    rw [e] at x
    exact of_decide_eq_true (x.trans (mem_mask.mp m).2)
  apply (match_list (i:=i) (ps:=ps)).mpr
  refine ⟨sub,?_⟩
  intro p m _
  by_cases a : p∈mask i
  · exact a
  have nd : (p::mask i).Nodup := List.nodup_cons.mpr ⟨a,rewind_nodup _⟩
  have b : p::mask i ⊆ ps := by
    intro q e
    rcases List.mem_cons.mp e with rfl|u
    · exact m
    exact sub u
  have y := nd.length_le_of_subset b
  rw [List.length_cons] at y
  omega

theorem force_full (d : DotOK) (l : 182≤i.val+n) (small : f.black.length≤(mask i).length)
    (h : Window f.toState i n) : Signal f.toState i := by
  obtain ⟨r,v,ps,len,e⟩ := Fuse.normalize f i
  have a := h.change r v
  rw [e] at a
  have w := shape_full d l (by omega : ps.length≤(mask i).length) a
  rw [←e] at w
  intro k
  have y := w k
  rw [translate_readColor,rotate_readColor] at y
  exact y

#print axioms ink_early
#print axioms shape_full
#print axioms force_full
end LangtonsAnt.Pigment.Tally
