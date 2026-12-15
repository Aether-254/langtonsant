import EndFlip

/-!
# Identical start and terminal color budgets

The reverse construction establishes the terminal profile, not
a simultaneous two-budget equivalence. For a given window all four
individual budget inequalities apply at once.
-/

namespace LangtonsAnt.RangePower.Root.TraceBook.Endpoints
open Picket.Time (Covers seen_cover)
open Mouth.Pocket.Ten (rangeSize)

def panel (s : State) (A : List Point) (b : Bool) :=
  A.filter (fun p => s.board p==b)

variable {s : State} {A F : List Point} {m n M : Nat} {b : Bool}

theorem panel_sparse (s : State) (A : List Point) (b : Bool) :
    Sparse s A b (panel s A b) :=
  fun p hp he => List.mem_filter.mpr ⟨hp,by simp [he]⟩

theorem start (hc : Verified) (hm : m≤18) (ha : A.length≤m)
    (h : Covers s n A) (b : Bool) :
    n≤chart m (panel s A b).length :=
  upper hc hm ha (Nat.le_refl _) (panel_sparse s A b) h

theorem finish (hc : Verified) (hm : m≤18) (ha : A.length≤m)
    (h : Covers s n A) (b : Bool) :
    n≤chart m (panel (run s n) A b).length := by
  have ht := start hc hm ha (reverse_cover h) b
  simpa only [panel,board] using ht

theorem ink_board (s : State) (M : Nat) :
    InkAtMost (turnBack s) M ↔ InkAtMost s M := by
  simp only [InkAtMost,board]

theorem terminal_upper (hc : Verified) (hm : m≤18)
    (hi : InkAtMost (run s n) M) (ha : rangeSize s n≤m) :
    n≤chart m M :=
  upper_ink hc hm ((ink_board _ _).mpr hi)
    (Nat.le_trans (Nat.le_of_eq (same_range s n)) ha)

theorem terminal_exact (hc : Verified) (ht : Trials) (hm : m≤18) :
    (∃ t, FiniteSupport t.board ∧ InkAtMost (run t n) M ∧ rangeSize t n≤m)
      ↔ n≤chart m M := by
  constructor
  · rintro ⟨t,_,hi,ha⟩
    exact terminal_upper hc hm hi ha
  · intro hn
    obtain ⟨t,_,hi,ha⟩ := lower ht hm hn
    refine ⟨turnBack (run t n),?_,?_,?_⟩
    · rw [board]
      exact finiteSupport_run t hi.finite n
    · rw [unwind,ink_board]
      exact hi
    · rw [same_range]
      exact ha

theorem both (hc : Verified) (hm : m≤18)
    (ha : A.length≤m) (h : Covers s (cap m) A) (b : Bool) :
    ink m≤(panel s A b).length ∧ ink m≤(panel (run s (cap m)) A b).length := by
  constructor
  · apply (ink_threshold hm _).mp
    exact Nat.le_antisymm (bounded hm _) (start hc hm ha h b)
  · apply (ink_threshold hm _).mp
    exact Nat.le_antisymm (bounded hm _) (finish hc hm ha h b)

end LangtonsAnt.RangePower.Root.TraceBook.Endpoints
