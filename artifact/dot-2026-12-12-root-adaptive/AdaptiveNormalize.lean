import AdaptiveExplore

/-!
# Normalization does not fix the patch

Translate and rotate all entries of the patch along with the ant.
The finite search can start from the origin facing north even when
the maximizing list was chosen after seeing the entire segment.
-/

namespace LangtonsAnt.RangePower.Root.Adaptive
open Phase (inside)

def relocate (s : State) (p : Point) :=
  rotatePoint (inverseRotation s.dir) (addPoint (negPoint s.pos) p)

theorem relocate_inj (s : State) (p q : Point)
    (h : relocate s p=relocate s q) : p=q := by
  have he := congrArg (rotatePoint s.dir) h
  simp only [relocate] at he
  simp at he
  simp only [Prod.ext_iff,negPoint,addPoint] at he ⊢
  omega

theorem relocate_mem (s : State) (A : List Point) (p : Point) :
    relocate s p ∈ A.map (relocate s) ↔ p∈A := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := List.mem_map.mp h
    rwa [←relocate_inj _ _ _ he]
  · exact fun hp => List.mem_map.mpr ⟨_,hp,rfl⟩

theorem relocate_inside (s : State) (A : List Point) (n : Nat) :
    inside (A.map (relocate s)) (normalize s.dir s.pos s) n = inside A s n := by
  unfold inside Mouth.tally Mouth.times
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  rw [normalize_run]
  have he : (normalize s.dir s.pos (run s i)).pos ∈ A.map (relocate s) ↔
      (run s i).pos∈A := relocate_mem _ _ _
  simp [he]

def bad (m a b K N : Nat) := explore m a b K N [] blank

theorem bad_iff {m a b K N : Nat} :
    bad m a b K N=true ↔ ∃ s A, A.length≤m ∧
      ∃ n≤N, b*n+K<a*inside A s n := by
  rw [bad,explore_iff]
  constructor
  · rintro ⟨s,_,A,ha,n,hn,hv⟩
    exact ⟨s,A,ha,n,hn,by simpa [hits] using hv⟩
  · rintro ⟨s,A,ha,n,hn,hv⟩
    have hs := normalized s s.pos rfl
    refine ⟨normalize s.dir s.pos s,⟨hs.1.symm,hs.2.symm,by simp [blank]⟩,
      A.map (relocate s),by rwa [List.length_map],n,hn,?_⟩
    simpa [hits,relocate_inside] using hv

end LangtonsAnt.RangePower.Root.Adaptive
