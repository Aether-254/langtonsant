import FoldGapSource

/-!
# The exact stable cutoff is the peak terminal delay

For a successful list, a full turn repeats the same unordered
set of phase delays at all later columns. Use a sufficiently remote
occurrence of each phase, so none of its preparatory excursions
can predate a fixed initial final-arrival clock. Thus all preparation
times are bounded by the peak delay minus four. The peak itself is
attained and is 2 modulo 4.
-/

namespace LangtonsAnt.FreshPieces.Fold

variable {s : State} {X Y : Int} {t B n P : Nat} {v : Point} {l : List Int}

theorem test_delay_all (ht : test v P l=true)
    (hb : ∀ i, i<v.1.toNat → delay P (climb P l i)≤B) (j : Nat) :
    delay P (climb P l j)≤B := by
  have hm := (test_positive ht).1
  rw [←Nat.div_add_mod j v.1.toNat,climb_add,climb_turns (test_winding ht).1]
  exact hb _ (Nat.mod_lt _ (by omega))

theorem Snapshot.gaps (h : Snapshot s X Y l t) (ht : test v P l=true)
    (hb : ∀ i, i<v.1.toNat → delay P (climb P l i)≤B) : Gaps s X B := by
  intro j
  have hc := h.future ht j
  have hg := h.future ht (j+1)
  rw [Int.natCast_succ,←Int.add_assoc,elapsed] at hg
  have hh := test_delay_all ht hb j
  exact ⟨_,_,hc.final,hg.final,by omega⟩

theorem test_four_slack (ht : test v P l=true)
    (hb : ∀ i, i<v.1.toNat → delay P (climb P l i)≤B) (j : Nat) :
    Settled (B-4) (climb P l j) := by
  obtain ⟨hm,_⟩ := test_positive ht
  have hk : (P:Int)≤(P:Int)*v.1 := by
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left
      (show (1:Int)≤v.1 by omega) (Int.natCast_nonneg P)
  have hc := test_complete ht hk
  have hg := hc.snapshot.gaps ht hb
  let m := v.1.toNat
  let r := P*P+1
  have hr : r≤m*r := by
    have hu : 1≤m := by unfold m;omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right r hu
  have hh : (seed P l).pos.1 + ((P*P:Nat):Int) <
      (P:Int)*v.1+((m*r+j:Nat):Int) := by
    rw [(seed_pose P l).1]
    unfold r at hr ⊢
    omega
  have hu := hg.strict hc.final (hc.snapshot.future ht (m*r+j)) hh
  rw [climb_add,climb_turns (test_winding ht).1] at hu
  exact hu

theorem horizon_delay_iff (ht : test v P l=true) :
    horizon v P l≤B ↔ ∀ i, i<v.1.toNat → delay P (climb P l i)≤B := by
  rw [horizon_iff ht]
  refine ⟨fun h i hi => (h i hi).2,?_⟩
  intro hb i hi
  exact ⟨((test_four_slack ht hb i).stable (Nat.sub_le _ _)).1,hb i hi⟩

theorem horizon_preterminal (ht : test v P l=true) (n : Nat) :
    preparation P (launch (fun _ => false) 0) (climb P l n)≤horizon v P l-4 := by
  have hs := test_settled (test_climb ht n).1 (F:=P) (by omega)
  apply (Ready.preparation_iff hs).mp
  exact test_four_slack ht ((horizon_delay_iff ht).mp (Nat.le_refl _)) n

theorem horizon_attained (ht : test v P l=true) :
    ∃ i, i<v.1.toNat ∧ delay P (climb P l i)=horizon v P l := by
  have hm := (test_positive ht).1
  have hp := (horizon_delay_iff ht).mp (Nat.le_refl _)
  have hh := hp 0 (by omega)
  rw [climb] at hh
  have hd := (test_delay ht).1
  apply Classical.byContradiction
  intro hn
  have hv : horizon v P l≤horizon v P l-1 := by
    apply (horizon_delay_iff ht).mpr
    intro i hi
    have he : delay P (climb P l i)≠horizon v P l := fun h => hn ⟨i,hi,h⟩
    have := hp i hi
    omega
  omega

theorem horizon_mod (ht : test v P l=true) : horizon v P l%4=2 := by
  obtain ⟨i,_,he⟩ := horizon_attained ht
  rw [←he]
  exact test_delay_mod (test_climb ht i).1

#print axioms Snapshot.gaps
#print axioms test_four_slack
#print axioms horizon_delay_iff
#print axioms horizon_preterminal
#print axioms horizon_attained
#print axioms horizon_mod

end LangtonsAnt.FreshPieces.Fold
