import PassageFlux

/-!
# Short shelves in a larger catalogue

Separate the deadline parameter C from the number k of shelves actually
needed. A cut whose stack has length at most k cannot have occupied a
shelf indexed j ≥ k at any earlier time, so no budget is lost by truncation.
-/
namespace LangtonsAnt.FinitePassage.Catalogue

theorem shelf_width {C j : Nat} {w : List Int} (hw : w ∈ shelf C j) :
    w.length = j+1 := by
  induction j generalizing w with
  | zero => simp [shelf] at hw; simp [hw]
  | succ j ih =>
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    rw [List.length_cons,List.length_map,ih hv]

theorem fee_too_high {s : State} {X : Int} {C j N : Nat}
    (h : (stack X s N).length ≤ j) : fee s X (shelf C j) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have hm := Nat.le_trans (stack_mono s X (Nat.le_succ n)) h
    rw [fee,ih hm,ite_eq_right]
    intro hw
    have hl := shelf_width hw
    simp only [shape,normalized,List.length_map] at hl
    omega

def fragment (C k : Nat) := (List.range k).flatMap (shelf C)

theorem fragment_ne_nil {C k : Nat} {w : List Int} (hw : w ∈ fragment C k) :
    w ≠ [] := by
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hw
  exact shelf_ne_nil hm

theorem fragment_length (C k : Nat) : (fragment C k).length ≤ k*capacity C (k-1) := by
  induction k with
  | zero => simp [fragment]
  | succ k ih =>
    have h := Nat.le_trans ih (Nat.mul_le_mul_left k (capacity_mono C (Nat.sub_le k 1)))
    have ht := shelf_length C k
    unfold fragment at h ⊢
    rw [List.range_succ,List.flatMap_append,List.length_append,Nat.succ_sub_one,Nat.succ_mul]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using Nat.add_le_add h ht

theorem short_fragment {s : State} {X : Int} {k C N : Nat}
    (hc : k ≤ C) (hn : ¬Expired s N C k X)
    (hs : (stack X s N).length ≤ k) (hp : stack X s N ≠ []) :
    shape s X N ∈ fragment C k := by
  have hf : ∀ j < C, fee s X (shelf C j) N < deadline C j := by
    intro j _
    by_cases hj : j < k
    · exact Nat.lt_of_not_le (fun hh => hn ⟨j,hj,hh⟩)
    rw [fee_too_high (by omega),deadline]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (capacity_pos C j)
  obtain ⟨j,_,he,hw⟩ :=
    (short_valid (Nat.le_refl _) hf (Nat.le_trans hs hc)).resolve_left hp
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),hw⟩

end LangtonsAnt.FinitePassage.Catalogue

#print axioms LangtonsAnt.FinitePassage.Catalogue.shelf_width
#print axioms LangtonsAnt.FinitePassage.Catalogue.fee_too_high
#print axioms LangtonsAnt.FinitePassage.Catalogue.fragment_length
#print axioms LangtonsAnt.FinitePassage.Catalogue.short_fragment
