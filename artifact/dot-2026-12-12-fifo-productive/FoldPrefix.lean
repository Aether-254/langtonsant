import FoldFlow

/-!
# Live finite segments

A prefix through index n includes the local check at n itself.
Every proposed arrival is really reached by the initial list's
terminal trajectory. It need not be the final arrival at that cut.
-/

namespace LangtonsAnt.FreshPieces.Fold

def Prefix (B : Nat) (l : List Int) (n : Nat) :=
  ∀ i, i≤n → live B (climb B l i)=true

variable {B n i j t : Nat} {l : List Int}

theorem live_minimum (h : live B l=true) : 2≤B := by
  have hd := (live_iff.mp h).2.2
  obtain ⟨hb,⟨hx,_⟩,_⟩ := delay_window hd
  by_cases he : delay B l=1
  · rw [he,run_succ,run_zero] at hx
    obtain ⟨h₀,h₁⟩ := seed_pose B l
    cases hc : (seed B l).board (seed B l).pos <;>
      simp [step,h₁,hc,turn,Direction.right,Direction.left,move,h₀] at hx
  omega

theorem elapsed_mono (B : Nat) (l : List Int) (hi : i≤j) :
    elapsed B l i≤elapsed B l j := by
  have he := elapsed_add B l i (j-i)
  rw [Nat.add_sub_cancel' hi] at he
  omega

theorem Prefix.head (h : Prefix B l n) : live B l=true := h 0 (Nat.zero_le _)

theorem Prefix.take (h : Prefix B l n) (hi : i≤n) : Prefix B l i :=
  fun j hj => h j (Nat.le_trans hj hi)

theorem Prefix.residual (h : Prefix B l n) (hij : i+j≤n) :
    Prefix B (climb B l i) j := by
  intro k hk
  rw [←climb_add]
  exact h _ (by omega)

theorem Prefix.pool (h : Prefix B l n) (hi : depth B≤i) (hn : i≤n) :
    climb B l i∈Fold.pool B := by
  have hh := h.residual (show i-depth B+depth B≤n by omega)
  have hp := pool_iff.mpr (live_segment_cost hh (live_minimum h.head))
  rwa [←climb_add,Nat.sub_add_cancel hi] at hp

theorem Prefix.entry (h : Prefix B l n) :
    (run (seed B l) (elapsed B l n)).pos.1=(n:Int) ∧
      (run (seed B l) (elapsed B l n)).dir=.east := by
  by_cases hn : n=0
  · subst n
    exact seed_pose _ _
  have hh := ((live_chain h).patch (by omega)).copy
  rw [hh.1,hh.2.1]
  simp only [addPoint,(seed_pose B (climb B l n)).1,(seed_pose B (climb B l n)).2,
    Int.zero_add,and_self]

theorem Prefix.count (h : Prefix B l n) (hi : 0<i) (hn : i≤n)
    (ht : elapsed B l i≤t) : 1≤eastCount (seed B l) t i := by
  have he := (h.take hn).entry
  have hp := ((live_chain (h.take hn)).patch hi).duration
  have hh := east_count_tick (seed B l) i (elapsed B l i-1)
  rw [Nat.sub_add_cancel hp,ite_eq_left ⟨he.2,he.1⟩] at hh
  exact Nat.le_trans (by omega) (east_count_mono _ _ ht)

theorem Prefix.traffic (h : Prefix B l n) (hi : depth B≤i) (hn : i≤n)
    (ht : elapsed B l i≤t) :
    (climb B l i).length+1≤eastCount (seed B l) t i := by
  have hb := live_minimum h.head
  have hp : 0<i := by unfold depth at hi;omega
  have hs := (live_iff.mp h.head).1
  have hh := ((live_chain (h.take hn)).patch hp).heights hs hi hp
  have hu := congrArg List.length hh
  simp only [heights,List.length_map,List.length_cons] at hu
  apply Nat.le_trans _ (east_count_mono _ _ ht)
  exact Nat.le_of_eq hu.symm

#print axioms live_minimum
#print axioms Prefix.pool
#print axioms Prefix.entry
#print axioms Prefix.count
#print axioms Prefix.traffic

end LangtonsAnt.FreshPieces.Fold
