import DrawlineCharge

/-!
# Choose a first discovery with no loss of budget

Replacing an initial-black revisit by its first occurrence
can only lengthen the available time. If that occurrence
precedes the cut, it is an earlier-path witness instead.
-/
namespace LangtonsAnt.Foreland.Drawline
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def First (s : State) (k : Nat) := ∀ j<k, (run s j).pos≠(run s k).pos

theorem first (s : State) (k : Nat) :
    ∃ j≤k, (run s j).pos=(run s k).pos ∧ First s j := by
  obtain ⟨j,w,b⟩ := exists_first_nat (fun j => (run s j).pos=(run s k).pos) ⟨k,rfl⟩
  exact ⟨j,Nat.le_of_not_lt fun h => b _ h rfl,w,
    fun v h y => b v h (y.trans w)⟩

theorem window (u : EastClock) (s : State) (l : i≤N) :
    (∃ j≤i, First s j ∧ 42*box (run s j).pos (run s N).pos≤N-i+22*cost 42) ∨
    (∃ j<N, i<j ∧ First s j ∧ Ink s j ∧
      42*box (run s j).pos (run s N).pos≤N-j+22*cost 42) := by
  obtain ⟨k,h,x⟩ := raw u s l
  obtain ⟨j,g,b,c⟩ := first s k
  rw [←b] at x
  by_cases y : j≤i
  · exact .inl ⟨j,y,c,by omega⟩
  rcases h with d|⟨_,d,v⟩
  · omega
  have e : Ink s j := by unfold Ink;rw [b];exact v
  exact .inr ⟨j,by omega,by omega,c,e,by omega⟩

theorem causal (u : EastClock) (s : State) (N : Nat) :
    42*box s.pos (run s N).pos≤N+22*cost 42 ∨
    ∃ k<N, 0<k ∧ First s k ∧ Ink s k ∧
      42*box (run s k).pos (run s N).pos≤N-k+22*cost 42 := by
  rcases window u s (Nat.zero_le N) with ⟨j,l,_,v⟩|w
  · rw [show j=0 by omega,run_zero] at v
    exact .inl v
  exact .inr w

#print axioms first
#print axioms window
#print axioms causal
end LangtonsAnt.Foreland.Drawline
