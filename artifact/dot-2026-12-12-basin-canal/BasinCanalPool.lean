import BasinCanalOdd

/-!
# Projection, then a disjoint join with all low and peak phases

Filtering the phase pools by rank prevents an unaligned peak
from silently paying twice. This also covers m+1=k.
-/
namespace LangtonsAnt.Basin.Canal
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X lo : Int} {P k m n i j : Nat} {l : List Int}

def bucket (s : State) (q : Bool) (P k : Nat) (r c : Int) :=
  (Catchment.pool s q P k r c).filter fun i => decide (rank s q i=r+1 ∨ rank s q i=r+3)

theorem member :
    i∈bucket s q P k r c ↔
      i∈Catchment.pool s q P k r c ∧ (rank s q i=r+1 ∨ rank s q i=r+3) := by
  simp [bucket]

theorem projected (h : March s q P k) (e : x%(k:Int)=c%(k:Int))
    (w : m=extent k (columns s q P k r) c) (v : m<k)
    (u : Credit n (charged s q x r m)) :
    n≤(bucket s q P k r c).length := by
  obtain ⟨l,nd,rfl,g⟩ := u
  have a : (l.map fun i => i%P).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {i j} p t ne eq =>
      ne (Catchment.inject h v (g i p).2 (g j t).2 eq)) nd
  have b : (l.map fun i => i%P) ⊆ bucket s q P k r c := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    apply member.mpr
    constructor
    · unfold Catchment.pool
      rw [←w]
      exact Catchment.member h e v (g _ hi).2
    rw [←(Strand.phase h i).2]
    exact (g _ hi).1.2.2
  simpa only [List.length_map] using a.length_le_of_subset b

def bank (s : State) (q : Bool) (P k : Nat) (r : Int) :=
  (starts k (columns s q P k r)).flatMap (bucket s q P k r)

theorem pool (h : Residues k (columns s q P k r)) (u : (columns s q P k r).Nodup) :
    (phases s q P r 0).length+(phases s q P (r+2) 0).length+
      (bank s q P k r).length ≤ (phases s q P r 3).length := by
  let l := phases s q P r 0 ++ phases s q P (r+2) 0
  have nd : (starts k (columns s q P k r)).Nodup := u.sublist List.filter_sublist
  have nb : (bank s q P k r).Nodup := by
    apply Shoal.flat nd
    · intro c _
      exact List.nodup_range.sublist ((List.filter_sublist.trans List.filter_sublist).trans
        List.filter_sublist)
    exact fun _ p _ t _ a b =>
      Catchment.separate h (maximal h p) (maximal h t) (member.mp a).1 (member.mp b).1
  have nl : l.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range.sublist List.filter_sublist,
      List.nodup_range.sublist List.filter_sublist,?_⟩
    intro i hi j hj e
    subst j
    have := Delta.low.mp hi
    have := Delta.low.mp hj
    omega
  have ne (i : Nat) (p : i∈l) : i<P ∧ (rank s q i=r ∨ rank s q i=r+2) := by
    rcases List.mem_append.mp p with y|y
    · obtain ⟨a,c⟩ := Delta.low.mp y
      exact ⟨a,Or.inl c⟩
    obtain ⟨a,c⟩ := Delta.low.mp y
    exact ⟨a,Or.inr c⟩
  have t : (l++bank s q P k r).Nodup := by
    refine List.nodup_append.mpr ⟨nl,nb,?_⟩
    intro i hi j hj e
    subst j
    obtain ⟨_,_,p⟩ := List.mem_flatMap.mp hj
    have := (member.mp p).2
    have := ne i hi
    omega
  have incl : l++bank s q P k r ⊆ phases s q P r 3 := by
    intro i hi
    rcases List.mem_append.mp hi with a|b
    · have := ne i a
      exact Delta.mem.mpr (by omega)
    obtain ⟨_,_,p⟩ := List.mem_flatMap.mp b
    exact (Catchment.assigned.mp (member.mp p).1).1
  simpa only [l,List.length_append] using t.length_le_of_subset incl

end LangtonsAnt.Basin.Canal
