import SignLimitTransfer

/-!
# A physical read limit on any cofinal subsequence

At each length choose a next bit that preserves cofinally many
possible starts. The resulting infinite string is physically realizable
by ChronicleModel; this step allows infinite ambient ink.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit
open Bilateral Bilateral.Active Bilateral.Active.Focus Bilateral.Active.Compact

variable {s z : State} {P T N d n t a k : Nat} {S : Nat → Prop}

noncomputable def choose (s : State) (S : Nat → Prop) (n : Nat) : Bool := by
  classical
  exact decide (Frequent fun t => S t ∧ readColor s (t+n)=true)

noncomputable def keep (s : State) (S : Nat → Prop) : Nat → Nat → Prop
  | 0 => S
  | n+1 => fun t => keep s S n t ∧ readColor s (t+n)=choose s (keep s S n) n

noncomputable def limitBits (s : State) (S : Nat → Prop) :=
  fun i => choose s (keep s S i) i

theorem next_bit (s : State) (h : Frequent S) (n : Nat) :
    Frequent fun t => S t ∧ readColor s (t+n)=choose s S n := by
  classical
  unfold choose
  by_cases he : Frequent fun t => S t ∧ readColor s (t+n)=true
  · rw [decide_eq_true he]
    exact he
  rw [decide_eq_false he]
  intro B
  apply Classical.byContradiction
  intro hx
  apply he
  intro C
  obtain ⟨t,ht,hh⟩ := h (max B C)
  exact ⟨t,by omega,hh,by
    cases hu : readColor s (t+n) with
    | true => rfl
    | false => exact (hx ⟨_,by omega,hh,hu⟩).elim⟩

theorem retained (s : State) (h : Frequent S) (n : Nat) : Frequent (keep s S n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact next_bit s ih n

theorem reads_at (h : keep s S n t) :
    S t ∧ ∀ i, i<n → readColor s (t+i)=limitBits s S i := by
  induction n with
  | zero => exact ⟨h,by intro _ _;omega⟩
  | succ n ih =>
    obtain ⟨hh,he⟩ := ih h.1
    refine ⟨hh,?_⟩
    intro i hi
    by_cases hu : i=n
    · rw [hu]
      exact h.2
    exact he i (by omega)

theorem realizes (s : State) (h : Frequent S) :
    Pigment.Chronicle.Physical (limitBits s S) := by
  apply Pigment.Chronicle.physical_iff.mpr
  intro n
  obtain ⟨t,_,ht⟩ := retained s h n 0
  apply Pigment.Chronicle.valid_of_near (s:=snap s t)
  intro i hi
  rw [snap_read]
  exact (reads_at ht).2 _ hi

theorem extract (s : State) (h : Frequent S) : ∃ z, Along s S z := by
  obtain ⟨z,hz⟩ := realizes s h
  refine ⟨z,?_⟩
  intro n B
  obtain ⟨t,ht,hh⟩ := retained s h n B
  obtain ⟨he,hv⟩ := reads_at hh
  exact ⟨_,ht,he,by rw [hz];exact hv⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit
