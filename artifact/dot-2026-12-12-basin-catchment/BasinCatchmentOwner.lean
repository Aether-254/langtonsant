import BasinCatchmentFence

/-!
# Disjoint cyclic ownership, including each trailing gap

If a credited address is occupied it belongs to the original
run. Otherwise it is that run's first gap; moving back one
selects a residue of the run. This rule does not depend on
which run was alleged to own a phase.
-/
namespace LangtonsAnt.Basin.Catchment
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina
open Delta Estuary Strand Shoal

variable {s : State} {q : Bool} {r c d x y z X : Int} {P k m n i j : Nat} {l : List Int}

def owner (k : Nat) (l : List Int) (x : Int) :=
  if x%(k:Int)∈l then x else x-1

theorem owns (u : Maximal k l c m) (v : slots k c (m+1) x) :
    slots k c m (owner k l x) := by
  have a := u.pos
  have b := u.short
  obtain ⟨y,h,t,e⟩ := (Strand.window _ _ (by omega) (by omega)).mp v
  apply (Strand.window _ _ (by omega) (by omega)).mpr
  unfold owner
  split
  · rename_i z
    refine ⟨y,h,?_,e⟩
    apply Classical.byContradiction
    intro n
    rw [show y=c+m by omega] at e
    exact u.gap (e.symm ▸ z)
  rename_i z
  have p : y=c+m := by
    by_cases l : y<c+m
    · exact False.elim (z (e ▸ u.slab _ h l))
    omega
  refine ⟨y-1,by omega,by omega,?_⟩
  rw [Int.sub_emod,e,←Int.sub_emod]

theorem separate (h : Residues k l) (u : Maximal k l c m) (v : Maximal k l d n)
    (a : i∈allocation s q P k r c m) (b : i∈allocation s q P k r d n) : c=d :=
  u.disjoint h v (owns u (assigned.mp a).2) (owns v (assigned.mp b).2)

def pool (s : State) (q : Bool) (P k : Nat) (r c : Int) :=
  allocation s q P k r c (extent k (columns s q P k r) c)

theorem pooled (h : Residues k (columns s q P k r)) (u : (columns s q P k r).Nodup) :
    ((starts k (columns s q P k r)).flatMap (pool s q P k r)).length ≤
      (phases s q P r 3).length := by
  have nd : (starts k (columns s q P k r)).Nodup := u.sublist List.filter_sublist
  apply List.Nodup.length_le_of_subset
  · apply Shoal.flat nd
    · intro c _
      exact List.nodup_range.sublist (List.filter_sublist.trans List.filter_sublist)
    exact fun _ p _ t _ a b => separate h (maximal h p) (maximal h t) a b
  intro i hi
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp hi
  exact (assigned.mp g).1

end LangtonsAnt.Basin.Catchment
