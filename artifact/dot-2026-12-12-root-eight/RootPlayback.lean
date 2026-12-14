import RootSearch

/-!
# Concrete finite black sets and linear playback of their prefix tests
-/

namespace LangtonsAnt.RangePower.Root

def sample (cells : List Point) : State :=
  ⟨fun p => decide (p ∈ cells),O,.north⟩

theorem sample_canonical (cells : List Point) : Canonical (sample cells) := ⟨rfl,rfl⟩

theorem sample_finite (cells : List Point) : FiniteSupport (sample cells).board :=
  ⟨cells,fun _ h => of_decide_eq_true h⟩

def playback (c L : Nat) : Nat → Nat → Nat → State → Bool
  | 0,T,V,_ => decide (c*T ≤ L*V)
  | m+1,T,V,s => decide (c*T ≤ L*V) &&
      playback c L m (T+1) (V+tick s.pos) (step s)

variable {c L m T V : Nat} {s : State}

theorem ledger_of_playback (h : playback c L m T V s=true) : Ledger c L T V m s := by
  induction m generalizing T V s with
  | zero =>
    rw [playback,decide_eq_true_eq] at h
    intro k hk
    simpa [Nat.eq_zero_of_le_zero hk,visits,DiagonalStrip.visitTimes] using h
  | succ m ih =>
    rw [playback,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Ledger.cons h.1 (ih h.2)

theorem through_of_playback (h : playback c L m 0 0 s=true) : Through s O c L m := by
  simpa [Ledger,Through] using ledger_of_playback h

end LangtonsAnt.RangePower.Root
