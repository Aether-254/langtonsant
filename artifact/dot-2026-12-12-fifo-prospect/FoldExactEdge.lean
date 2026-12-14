import FoldFuel

/-!
# Exact finite prospect circuits

The preterminal fuel can be as small as max(1,P−2(m+1)).
At this cap every successful list has its full physical circuit.
In the converse direction *any* positive fuel works for soundness.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {v : Point} {F P n : Nat} {l : List Int}

def prepCap (v : Point) (P : Nat) := max 1 (P-2*(v.1.toNat+1))

theorem test_seed_stable (ht : test v P l=true) (hf : prepCap v P≤F) :
    seed F l=seed P l ∧ ∀ X, prior F l X=prior P l X := by
  rw [prepCap] at hf
  exact (test_settled ht (F:=F) (by omega)).unique (test_settled ht (by omega))

theorem test_census (ht : test v P l=true) (hf : prepCap v P≤F) :
    census F l (delay P l)=heights (rise P l,advance P l) := by
  obtain ⟨hx,hh⟩ := test_seed_stable ht hf
  obtain ⟨_,hq,hl,_⟩ := test_delay ht
  have he : eastEntries 1 (seed P l) P=eastEntries 1 (seed P l) (delay P l) :=
    entries_flat hq (fun j hj _ hc => hc.1 (hl.2 j (by have := (test_delay ht).1;omega)))
  have ho : output P l≠[] := (test_climb ht 0).2
  have hu := column_heights (c:=(0,l)) (P:=P) ho
  simp only [column,Int.zero_add,Int.add_zero,List.map_id'] at hu
  rw [census,hx,hh,hu,output,visits_entries,visits_entries,he]

theorem test_prospect (ht : test v P l=true) (hf : prepCap v P≤F) :
    prospect F l (advance P l) (rise P l) (delay P l)=true := by
  have hc := test_census ht hf
  have hs := (test_seed_stable ht hf).1
  rw [prepCap] at hf
  obtain ⟨hm,hp⟩ := test_positive ht
  obtain ⟨hd,_,hl,_⟩ := test_delay ht
  rw [prospect_iff,hs]
  refine ⟨⟨by omega,hd⟩,test_settled ht (by omega),
    test_settled (test_advance ht) (by omega),?_,?_,hc⟩
  · exact fun j _ => ((test_tile ht).lift hp (Int.le_of_lt hm) j).1
  obtain ⟨he,hh⟩ := crossing_pose hl.1
  rw [Nat.sub_add_cancel hd] at he hh
  exact ⟨congrArg Prod.fst he,hh⟩

theorem test_prospects (ht : test v P l=true) (hf : prepCap v P≤F) (n : Nat) :
    Prospects F n l (climb P l n) (winding P l n) (elapsed P l n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .snoc ih (test_prospect (test_climb ht n).1 hf)

theorem test_closed_prospects (ht : test v P l=true) (hf : prepCap v P≤F) :
    Prospects F v.1.toNat l l v.2 P := by
  have hr := test_prospects ht hf v.1.toNat
  obtain ⟨ha,hy⟩ := test_winding ht
  rwa [ha,hy,test_elapsed ht] at hr

theorem test_iff_prospects (hm : 0<v.1) (hf : prepCap v P≤F) :
    test v P l=true ↔ Prospects F v.1.toNat l l v.2 P := by
  refine ⟨fun ht => test_closed_prospects ht hf,?_⟩
  intro hr
  have hh := hr.to_test (by omega)
  rw [Int.toNat_of_nonneg (Int.le_of_lt hm)] at hh
  exact hh

theorem test_iff_some_prospects (hm : 0<v.1) :
    test v P l=true ↔ ∃ F, Prospects F v.1.toNat l l v.2 P := by
  refine ⟨fun ht => ⟨_,test_closed_prospects ht (Nat.le_refl _)⟩,?_⟩
  rintro ⟨_,hr⟩
  have hh := hr.to_test (by omega)
  rw [Int.toNat_of_nonneg (Int.le_of_lt hm)] at hh
  exact hh

#print axioms test_seed_stable
#print axioms test_census
#print axioms test_prospect
#print axioms test_closed_prospects
#print axioms test_iff_prospects
#print axioms test_iff_some_prospects

end LangtonsAnt.FreshPieces.Fold
