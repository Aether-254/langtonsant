import FoldWindow

/-!
# A common graph for many periods and horizontal drifts

One deterministic horizon B recovers the exact local transfer at
every successful phase satisfying P ≤ B+2(m−1). This includes both
the one-column labels and all iterated labels.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

variable {v : Point} {P B : Nat} {l : List Int}

theorem test_horizon (ht : test v P l=true) (hb : P≤B+2*(v.1.toNat-1)) :
    live B l=true ∧ delay B l=delay P l ∧ output B l=output P l := by
  obtain ⟨hd,_,hl,_⟩ := test_delay ht
  have hq := test_delay_budget ht
  have hf : prepCap v P≤B := by rw [prepCap];omega
  have hs := (test_seed_stable ht hf).1
  have he : LastEastCrossing (seed B l) 1 (delay P l-1) := by rw [hs];exact hl
  have ht' := delay_eq (P:=B) (by omega) he
  rw [Nat.sub_add_cancel hd] at ht'
  refine ⟨live_iff.mpr ⟨test_settled ht (by omega),?_,by omega⟩,ht',?_⟩
  · intro j _
    rw [hs]
    obtain ⟨hm,hp⟩ := test_positive ht
    exact ((test_tile ht).lift hp (Int.le_of_lt hm) j).1
  have hv := (delay_window (show 0<delay B l by omega)).2.2.1
  rw [ht',test_census ht hf] at hv
  have hu := column_heights (c:=(0,l)) (P:=P) (test_climb ht 0).2
  simp only [column,Int.zero_add,Int.add_zero,List.map_id'] at hu
  exact hv.symm.trans hu

theorem test_horizon_iterate (ht : test v P l=true) (hb : P≤B+2*(v.1.toNat-1))
    (n : Nat) :
    climb B l n=climb P l n ∧ winding B l n=winding P l n ∧
    elapsed B l n=elapsed P l n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨ha,hy,ht'⟩ := ih
    obtain ⟨_,hd,ho⟩ := test_horizon (test_climb ht n).1 hb
    simp only [climb,winding,elapsed,ha,hy,ht',hd,advance,rise,ho,true_and]

theorem test_horizon_live (ht : test v P l=true) (hb : P≤B+2*(v.1.toNat-1))
    (n : Nat) : live B (climb B l n)=true := by
  rw [(test_horizon_iterate ht hb n).1]
  exact (test_horizon (test_climb ht n).1 hb).1

theorem test_horizon_cycle (ht : test v P l=true) (hb : P≤B+2*(v.1.toNat-1)) :
    climb B l v.1.toNat=l ∧ winding B l v.1.toNat=v.2 ∧ elapsed B l v.1.toNat=P := by
  obtain ⟨ha,hy,ht'⟩ := test_horizon_iterate ht hb v.1.toNat
  obtain ⟨hc,hw⟩ := test_winding ht
  exact ⟨ha.trans hc,hy.trans hw,ht'.trans (test_elapsed ht)⟩

#print axioms test_horizon
#print axioms test_horizon_iterate
#print axioms test_horizon_live
#print axioms test_horizon_cycle

end LangtonsAnt.FreshPieces.Fold
