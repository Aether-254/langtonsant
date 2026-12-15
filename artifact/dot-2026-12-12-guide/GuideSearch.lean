import Std

/-!
# An executable bounded minimum

The parameter n means indices strictly below n.
-/
namespace LangtonsAnt.Pigment.Guide
variable {n i : Nat} {p : Nat → Bool}

def first (p : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | n+1 => match first p n with
    | some i => some i
    | none => if p n then some n else none

theorem sound (a : first p n=some i) : i<n ∧ p i=true := by
  induction n with
  | zero => simp [first] at a
  | succ n ih =>
    rw [first] at a
    cases e : first p n with
    | none =>
      rw [e] at a
      by_cases h : p n=true <;> simp [h] at a
      subst i
      exact ⟨Nat.lt_succ_self _,h⟩
    | some j =>
      rw [e] at a
      have b := Option.some.inj a
      subst j
      exact ⟨Nat.lt_succ_of_lt (ih e).1,(ih e).2⟩

theorem hit (l : i<n) (a : p i=true) :
    ∃ j≤i, first p n=some j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [first]
    by_cases u : i<n
    · obtain ⟨j,v,e⟩ := ih u a
      rw [e]
      exact ⟨j,v,rfl⟩
    have e : i=n := by omega
    subst i
    cases h : first p n with
    | none => exact ⟨n,Nat.le_refl _,by simp [a]⟩
    | some j =>
      exact ⟨j,Nat.le_of_lt (sound h).1,rfl⟩

theorem least (l : i<n) (a : p i=true) (h : ∀ j, p j=true → i≤j) :
    first p n=some i := by
  obtain ⟨j,u,e⟩ := hit l a
  have z := h j (sound e).2
  rwa [Nat.le_antisymm u z] at e

#print axioms hit
#print axioms sound
#print axioms least
end LangtonsAnt.Pigment.Guide
