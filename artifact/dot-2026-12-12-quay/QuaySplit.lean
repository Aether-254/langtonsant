import QuayOrder

/-!
# Stationary and escaping parts of the exact completion threshold

For a fixed all-active presentation, requiring a prescribed
positive overhead w for the final minimum is equivalent to a
fixed set of fewer than w invisible marks followed by the
remaining marks escaping all bounded sets. All changes are made
on the initial board; no choice is inserted during playback.
-/
namespace LangtonsAnt.Pigment.Quay
open Strata Ledger Palette
set_option maxHeartbeats 780000
variable {f g : FiniteState} {ps qs : List Point} {c n w : Nat}

structure Split (f : FiniteState) (w : Nat) (ps : List Point) : Prop where
  short : ps.length<w
  clean : (f.black++ps).Nodup
  stationary : ∀ p∈ps, Reserve.Unseen f.toState p
  old : trace (stock f ps)=trace f
  extend : ∀ N R, ∃ g,
    Dock.Extension (stock f ps) g N R (w-ps.length) ∧ Match f g N ∧
    Live g ∧ Good (Minimal (f.black.length+w)) (trace g) ∧
    ∀ p∈ps, ∃ j≥N, (run g.toState j).pos=p

theorem Maximal.split (a : Maximal f (f.black.length+w) ps) (l : 0<w) :
    Split f w ps := by
  have b := a.room (by omega)
  refine ⟨by omega,a.distinct,fun _ h => a.hidden h,a.original,?_⟩
  intro N R
  obtain ⟨u,h,away⟩ := a.far N R
  obtain ⟨qs,t,new⟩ := h.ordered a.distinct
  let g := stock (stock f ps) qs
  have num : qs.length=w-ps.length := by have r := t.sum;omega
  have v : (f.black++ps++qs).Nodup := t.live.unique
  have q := (List.nodup_append.mp v).2.1
  have m : Match (stock f ps) g N := by
    refine ⟨rfl,rfl,fun i r => ?_⟩
    exact (t.same.reads i r).trans (congrFun a.original.symm i)
  have p : Minimal (f.black.length+w) (trace g) := by
    have e := t.live.min
    rwa [t.num] at e
  refine ⟨g,⟨⟨qs,rfl,num,q,?_⟩,?_,fun _ => v,m,t.road⟩,t.same,t.live,
    ⟨p,standard_trace.mpr t.road⟩,?_⟩
  · intro z e
    obtain ⟨x,d⟩ := new z e
    have out : z∉f.black := fun r => d (List.mem_append_left _ r)
    exact ⟨d,away z x d,t.late (List.mem_append_right _ e) out⟩
  · exact (List.length_append).trans (congrArg (Nat.add (stock f ps).black.length) num)
  intro z e
  exact t.late (t.contains (List.mem_append_right _ e)) (a.new e)

theorem Split.bound (a : Split f w ps) (h : Live f) :
    Tide.crest (trace f)≤f.black.length+w := by
  apply (Tide.limit h.min).mp
  intro n
  obtain ⟨g,_,m,_,u,_⟩ := a.extend n 0
  exact ⟨trace g,⟨u.1.1,u.2⟩,m.reads⟩

theorem split (h : Live f) (l : 0<w) :
    Tide.crest (trace f)≤f.black.length+w ↔ ∃ ps, Split f w ps := by
  constructor
  · intro b
    obtain ⟨ps,a⟩ := maximal (begin_empty h b)
    exact ⟨ps,a.split l⟩
  exact fun ⟨_,a⟩ => a.bound h

theorem global (l : 0<w) :
    Tide.Uniform w ↔ ∀ f, Live f → ∃ ps, Split f w ps := by
  rw [Tide.uniform_iff]
  constructor
  · exact fun a f h => (split h l).mp (a _ _ h.min)
  intro t d x m
  obtain ⟨f,_,u,b,rfl,h⟩ := min_present m
  rw [←b]
  exact (split (f:=f) ⟨u,h⟩ l).mpr (t f ⟨u,h⟩)

#print axioms Maximal.split
#print axioms Split.bound
#print axioms split
#print axioms global
end LangtonsAnt.Pigment.Quay
