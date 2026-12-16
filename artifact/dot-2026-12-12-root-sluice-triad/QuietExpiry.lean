import QuietLoans

/-!
# An old outstanding write is either permanent or expires

No Pale hypothesis is needed. Among the finitely many writes
through time A, each nonpermanent one has a finite first return.
Late enough, every outstanding nonpermanent write is thus later
than A, even if it has a permanently black successor at its site.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Triad
open Scars (Scar)
open Loans (Outstanding Loan Pair)
open BoardTrace (coord)

variable {s : State} {A n i j k : Nat}

theorem expires (s : State) (A : Nat) :
    ∃ T, ∀ n≥T, ∀ i, Outstanding s n i → ¬Scar s i → A<i := by
  have he : ∀ i∈List.range (A+1), ∃ m, Scar s i ∨ ¬Exposed s i m := by
    intro i _
    by_cases h : Scar s i
    · exact ⟨0,Or.inl h⟩
    apply Classical.byContradiction
    intro ht
    exact h (Scars.all_widths.mpr (fun m => Classical.byContradiction
      fun hn => ht ⟨m,Or.inr hn⟩))
  obtain ⟨K,hk⟩ := Scars.uniform _ _ he
  refine ⟨A+K+1,?_⟩
  intro n hn i hi hs
  apply Classical.byContradiction
  intro hn'
  obtain ⟨m,hm,ht⟩ := hk i (List.mem_range.mpr (by omega))
  exact ht.elim hs (fun hh => hh ⟨hi.2.1,fun k hk hu => hi.2.2 k hk (by omega)⟩)

theorem repay (h : Outstanding s n i) (hn : (run s n).pos≠(run s i).pos)
    (hs : ¬Scar s i) : ∃ j, Loan s n i j := by
  have he : ∃ j, i<j ∧ (run s j).pos=(run s i).pos := by
    apply Classical.byContradiction
    intro hf
    exact hs ⟨h.2.1,fun j hj hp => hf ⟨j,hj,hp⟩⟩
  obtain ⟨j,⟨hj,hp⟩,hu⟩ := exists_first_nat _ he
  have ht : n<j := by
    by_cases hl : j<n
    · exact False.elim (h.2.2 j hj hl hp)
    by_cases heq : j=n
    · exact False.elim (hn (heq ▸ hp))
    omega
  have hv : ∀ k, i<k → k<j → (run s k).pos≠(run s i).pos :=
    fun k hk ht he => hu k ht ⟨hk,he⟩
  have hc := stays (s:=s) (j:=i) (W:=j-i-1)
    ⟨h.2.1,fun k hk ht => hv k hk (by omega)⟩
  rw [show i+(j-i-1)+1=j by omega] at hc
  exact ⟨j,h.1,ht,h.2.1,by rwa [readColor,hp],hp,hv⟩

theorem tick (s : State) (k : Nat) :
    checkerSign (run s (k+1)).pos= -checkerSign (run s k).pos :=
  checkerSign_move _ _

theorem even (s : State) (i d : Nat) :
    checkerSign (run s (i+2*d)).pos=checkerSign (run s i).pos := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show i+2*(d+1)=i+2*d+1+1 by omega,tick,tick,ih,Int.neg_neg]

theorem checker (s : State) (h : i%4=k%4) :
    checkerSign (run s i).pos=checkerSign (run s k).pos := by
  rcases Nat.le_total i k with hi|hi
  · have ht := even s i ((k-i)/2)
    rwa [show i+2*((k-i)/2)=k by omega,eq_comm] at ht
  · have ht := even s k ((i-k)/2)
    rwa [show k+2*((i-k)/2)=i by omega] at ht

theorem different (hi : Scar s i) (hk : Scar s k) (hne : i≠k) :
    (run s i).pos≠(run s k).pos := by
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact Ne.symm (hi.2 k h)
  exact hk.2 i h

end LangtonsAnt.BlackCountBound.Sluice.Triad
