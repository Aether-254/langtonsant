import FoldExactEdge

/-!
# Deterministic horizon and its local admissibility test

The graph at horizon B uses the already defined advance, rise and
delay. A vertex is live when all reset launches really return by B,
the terminal launch does not, and an east arrival into x=1 has been
observed on the terminal launch. No particular drift or period is
part of this test.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def live (B : Nat) (l : List Int) :=
  settled B l && decide (0≤(returned B (seed B l)).pos.1) &&
    decide (0<delay B l)

variable {s : State} {B n a : Nat} {l : List Int} {X : Int}

theorem no_return_iff :
    0≤(returned B s).pos.1 ↔ ∀ j, j≤B → 0≤(run s j).pos.1 := by
  constructor
  · intro hw j hj
    by_cases hh : (run s j).pos.1<0
    · obtain ⟨i,hi,hx,hmin⟩ := least_witness (fun t => (run s t).pos.1<0) j hh
      rw [returned_at (by omega : i≤B) hx (fun t ht => Int.le_of_not_gt (hmin t ht))] at hw
      omega
    exact Int.le_of_not_gt hh
  · intro h
    rw [(duration_valid B s).2.1]
    exact h _ (duration_valid B s).1

theorem live_iff : live B l=true ↔ Settled B l ∧
    (∀ j, j≤B → 0≤(run (seed B l) j).pos.1) ∧ 0<delay B l := by
  simp only [live,Bool.and_eq_true,settled_iff,decide_eq_true_eq,and_assoc,no_return_iff]

private theorem entries_cutoff (h : (eastEntries X s n).getLast?=some a) :
    a<n ∧ Crossing X s a ∧ eastEntries X s n=eastEntries X s (a+1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases hc : Crossing X s n
    · rw [entries_enter hc,List.getLast?_concat] at h
      cases h
      exact ⟨by omega,hc,rfl⟩
    rw [entries_skip hc] at h ⊢
    obtain ⟨hn,ha,he⟩ := ih h
    exact ⟨by omega,ha,he⟩

theorem delay_window (hd : 0<delay B l) :
    delay B l≤B ∧ Entry (run (seed B l) (delay B l)) ∧
    census B l (delay B l)=output B l ∧ output B l≠[] := by
  unfold delay at hd ⊢
  cases hh : (eastEntries 1 (seed B l) B).getLast? with
  | none => rw [hh] at hd;contradiction
  | some a =>
    obtain ⟨ha,hc,he⟩ := entries_cutoff hh
    obtain ⟨hx,ht⟩ := crossing_pose hc
    dsimp only
    refine ⟨by omega,⟨congrArg Prod.fst hx,ht⟩,?_,?_⟩
    · rw [census,output,visits_entries,visits_entries,he]
    rw [output,visits_entries,he,entries_enter hc,List.map_append,List.map_singleton]
    simp

theorem live_prospect (h : live B l=true) (hr : settled B (advance B l)=true) :
    prospect B l (advance B l) (rise B l) (delay B l)=true := by
  obtain ⟨hs,hw,hd⟩ := live_iff.mp h
  obtain ⟨hb,he,hc,ho⟩ := delay_window hd
  have hu := column_heights (c:=(0,l)) (P:=B) ho
  simp only [column,Int.zero_add,Int.add_zero,List.map_id'] at hu
  exact prospect_iff.mpr ⟨⟨by omega,hd⟩,hs,settled_iff.mp hr,
    fun j hj => hw j (by omega),he,hc.trans hu.symm⟩

#print axioms live_iff
#print axioms delay_window
#print axioms live_prospect

end LangtonsAnt.FreshPieces.Fold
