import GuideLimit

/-!
# Scoring arbitrary causal read learners

A revision at i is a change between the answers after i and i+1
colors. Scoring can start arbitrarily late at any fixed K.
-/
namespace LangtonsAnt.Pigment.Relay
open Ledger Guide Fuse
set_option maxHeartbeats 0
variable {n k : Nat} {α : Type} [DecidableEq α] {f g : FiniteState}

theorem monotone (q : Nat → α) (l : n≤k) : changes q n≤changes q k := by
  induction l with
  | refl => exact Nat.le_refl _
  | @step i h ih =>
    rw [changes]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem strict (q : Nat → α) (l : n≤k) (u : q n≠q k) :
    changes q n<changes q k := by
  induction l with
  | refl => exact (u rfl).elim
  | @step i h ih =>
    by_cases b : q i=q (i+1)
    · exact Nat.lt_of_lt_of_le (ih (fun a => u (a.trans b))) (monotone q (Nat.le_succ _))
    have m := monotone q h
    simp only [changes,ite_eq_right b]
    omega

theorem overlap {q w : Nat → α} (h : ∀ i≤n, q i=w i) :
    changes q n=changes w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [changes,ih (fun i u => h i (by omega)),h n (Nat.le_succ n),h (n+1) (Nat.le_refl _)]

abbrev Observer := List Bool → Nat
def output (a : Observer) (f : FiniteState) (n : Nat) := a (tape f.toState n)

theorem common (a : Observer) (h : Same f.toState g.toState n) (l : k≤n) :
    output a f k=output a g k ∧ changes (output a f) k=changes (output a g) k := by
  have e (i : Nat) (u : i≤k) : output a f i=output a g i :=
    congrArg a (tape_eq.mpr (shorten h (Nat.le_trans u l)))
  exact ⟨e k (Nat.le_refl _),overlap e⟩

#print axioms strict
#print axioms common
end LangtonsAnt.Pigment.Relay
