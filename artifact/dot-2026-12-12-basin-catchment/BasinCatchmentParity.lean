import BasinCatchmentSum

/-!
# The boundary-free charge, also valid for a full circle

In a period, selected even levels and the phases immediately after
them are disjoint. The cyclic successor is injective on [0,P),
including at the transition through the end of the period.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

theorem advance (u : i<P) (v : j<P) (e : (i+1)%P=(j+1)%P) : i=j := by
  by_cases a : i+1=P
  · rw [a,Nat.mod_self] at e
    by_cases b : j+1=P
    · omega
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at e
  by_cases b : j+1=P
  · rw [b,Nat.mod_self] at e
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem paired (h : March s q P k) (t : ∀ i, r≤rank s q i) :
    2*((phases s q P r 0).length+(Lagoon.matching s q P k r 1).length) ≤
      (phases s q P r 3).length := by
  let u := phases s q P r 0 ++ Lagoon.matching s q P k r 1
  let f := fun i : Nat => (i+1)%P
  have even (i : Nat) (z : i∈u) :
      i<P ∧ (rank s q i=r ∨ rank s q i=r+2) := by
    rcases List.mem_append.mp z with v|v
    · exact ⟨(low.mp v).1,.inl (low.mp v).2⟩
    obtain ⟨e,b,_⟩ := Lagoon.member.mp v
    exact ⟨e,.inr (by omega)⟩
  have odd (i : Nat) (z : i∈u) :
      f i<P ∧ (rank s q (f i)=r+1 ∨ rank s q (f i)=r+3) := by
    have a := (even i z).2
    have b := Jetty.next s q i
    unfold Next at b
    have g := t (i+1)
    refine ⟨Nat.mod_lt _ h.length,?_⟩
    unfold f
    rw [←(Strand.phase h (i+1)).2]
    omega
  have nd : u.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_range.sublist List.filter_sublist,
      List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist),?_⟩
    intro i hi j hj e
    subst j
    have := (low.mp hi).2
    have := (Lagoon.member.mp hj).2.1
    omega
  have all : (u++u.map f).Nodup := by
    refine List.nodup_append.mpr ⟨nd,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun hp hq ne e =>
        ne (advance (even _ hp).1 (even _ hq).1 e)) nd
    intro i hi j hj e
    subst j
    obtain ⟨a,hb,rfl⟩ := List.mem_map.mp hj
    have := (even _ hi).2
    have := (odd _ hb).2
    omega
  have sub : u++u.map f ⊆ phases s q P r 3 := by
    intro i hi
    apply Delta.mem.mpr
    rcases List.mem_append.mp hi with v|v
    · have := even _ v
      omega
    obtain ⟨a,hb,rfl⟩ := List.mem_map.mp v
    have := odd _ hb
    omega
  have b := all.length_le_of_subset sub
  rw [List.length_append,List.length_map,←Nat.two_mul] at b
  unfold u at b
  rwa [List.length_append] at b

end LangtonsAnt.Basin.Catchment
