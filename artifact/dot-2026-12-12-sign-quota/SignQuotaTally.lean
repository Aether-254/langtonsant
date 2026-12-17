import SignTraceAge

/-!
# Counting events on half-open intervals

Everything here is about natural numbers. Predicates can be
nondecidable; there is no assumption of a decision procedure for
the persistent phase graph.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

open Classical in
noncomputable def tick (h : Prop) : Nat := if h then 1 else 0

noncomputable def tally (f : Nat → Prop) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f a n + tick (f (a+n))

theorem tick_on {h : Prop} (he : h) : tick h = 1 := by simp [tick,he]
theorem tick_off {h : Prop} (he : ¬h) : tick h = 0 := by simp [tick,he]

theorem split (f : Nat → Prop) (a n m : Nat) :
    tally f a (n+m) = tally f a n + tally f (a+n) m := by
  induction m with
  | zero => simp [tally]
  | succ m ih =>
    rw [show n+m.succ=n+m+1 by omega,tally,ih,tally,
      ←Nat.add_assoc a n m,←Nat.add_assoc]

theorem cap (f : Nat → Prop) (a n : Nat) : tally f a n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally]
    unfold tick
    split <;> omega

theorem mono (h : n≤m) (f : Nat → Prop) (a : Nat) :
    tally f a n ≤ tally f a m := by
  obtain ⟨d,rfl⟩ := Nat.le.dest h
  rw [split]
  omega

theorem compare (h : ∀ i, a≤i → i<a+n → f i → g i) :
    tally f a n ≤ tally g a n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hb := ih (fun i hi hj => h i hi (by omega))
    rw [tally,tally]
    by_cases hf : f (a+n)
    · rw [tick_on hf,tick_on (h _ (by omega) (by omega) hf)]
      omega
    rw [tick_off hf]
    omega

theorem flat (h : ∀ i, a+C≤i → ¬f i) (n : Nat) : tally f a n ≤ C := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases hx : n<C
    · exact Nat.le_trans (cap _ _ _) hx
    rw [tally,tick_off (h _ (by omega))]
    exact ih

theorem many (h : ∀ B, ∃ i, B≤i ∧ f i) (a m : Nat) : ∃ n, m≤tally f a n := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨i,hi,he⟩ := h (a+n)
    have ht := mono (by omega : n≤i-a) f a
    refine ⟨i-a+1,?_⟩
    rw [tally,show a+(i-a)=i by omega,tick_on he]
    omega

theorem quiet (h : ∀ B, ∃ n, B≤n ∧ tally f a n ≤ C) : ∃ B, ∀ i, B≤i → ¬f i := by
  apply Classical.byContradiction
  intro hn
  have hu (B : Nat) : ∃ i, B≤i ∧ f i := by
    apply Classical.byContradiction
    intro hh
    exact hn ⟨B,fun i hi he => hh ⟨i,hi,he⟩⟩
  obtain ⟨n,ht⟩ := many hu a (C+1)
  obtain ⟨m,hm,hh⟩ := h n
  have := mono hm f a
  omega

theorem balance (f g : Nat → Prop) (a n : Nat) :
    tally f a n + tally (fun i => g i ∧ ¬f i) a n =
    tally g a n + tally (fun i => f i ∧ ¬g i) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tally]
    by_cases hf : f (a+n) <;> by_cases hg : g (a+n) <;> simp [tick,hf,hg] <;> omega

end LangtonsAnt.SignTrace.Grid.Local.Quota
