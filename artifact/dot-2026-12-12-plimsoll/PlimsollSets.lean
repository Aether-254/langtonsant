import PlimsollEast

/-!
# Distinct initially black queried cells and their projections

The membership theorem uses the initial board, never the
color after earlier visits. Deduplication is done again after
projection and restriction to an open endpoint interval.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

def active (s : State) (N : Nat) : List Point :=
  (((List.range N).map fun i => (run s i).pos).filter s.board).eraseDups

def dirty (s : State) (N : Nat) : List Int :=
  (((active s N).map Prod.fst).filter fun t => decide (s.pos.1<t ∧ t<x s N)).eraseDups

theorem distinct {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  have aux (n : Nat) : ∀ ys : List α, ys.length≤n → ys.eraseDups.Nodup := by
    induction n with
    | zero =>
      intro ys h
      rw [List.eq_nil_of_length_eq_zero (by omega : ys.length=0)]
      exact List.nodup_nil
    | succ n ih =>
      intro ys h
      cases ys with
      | nil => exact List.nodup_nil
      | cons y ys =>
        rw [List.eraseDups_cons,List.nodup_cons]
        constructor
        · intro c
          have g := (List.mem_filter.mp (List.mem_eraseDups.mp c)).2
          simp at g
        rw [List.length_cons] at h
        exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by omega))
  exact aux _ xs (Nat.le_refl _)

theorem active_iff {p : Point} : p∈active s N ↔
    (∃ i<N, (run s i).pos=p) ∧ s.board p=true := by
  simp only [active,List.mem_eraseDups,List.mem_filter,List.mem_map,List.mem_range]

theorem dirty_iff : U∈dirty s N ↔
    (∃ p∈active s N, p.1=U) ∧ s.pos.1<U ∧ U<x s N := by
  simp only [dirty,List.mem_eraseDups,List.mem_filter,List.mem_map,decide_eq_true_eq]

theorem simple (s : State) (N : Nat) : (active s N).Nodup ∧ (dirty s N).Nodup :=
  ⟨distinct _,distinct _⟩

theorem dirty_le (s : State) (N : Nat) : (dirty s N).length≤(active s N).length := by
  have sub : dirty s N ⊆ (active s N).map Prod.fst := by
    intro i e
    exact List.mem_map.mpr (dirty_iff.mp e).1
  have h := (simple s N).2.length_le_of_subset sub
  rwa [List.length_map] at h

theorem paid (u : EastClock) (s : State) (N : Nat) :
    42*(x s N-s.pos.1)≤(N:Int)+321*((dirty s N).length+1:Int) := by
  apply east u
  intro i l e c d
  exact dirty_iff.mpr ⟨⟨_,active_iff.mpr ⟨⟨i,l,rfl⟩,e⟩,rfl⟩,c,d⟩

#print axioms distinct
#print axioms active_iff
#print axioms dirty_iff
#print axioms simple
#print axioms dirty_le
#print axioms paid
end LangtonsAnt.Foreland.Plimsoll
