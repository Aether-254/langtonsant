import GlossBranch

/-!
# Exact Pascal volume and its elementary power bounds

No hypotheses on the actual realizability of branch choices are made.
-/
namespace LangtonsAnt.Pigment.Gloss
variable {n C m : Nat}

@[simp] theorem empty (n : Nat) : volume n 0=1 := by
  cases n <;> rfl

theorem upper (n C : Nat) : volume n C≤(n+1)^C := by
  induction n generalizing C with
  | zero => simp [volume]
  | succ n ih =>
    cases C with
    | zero => simp
    | succ c =>
      rw [volume]
      apply Nat.le_trans (Nat.add_le_add (ih _) (ih _))
      rw [Nat.pow_succ,←Nat.mul_succ,Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem full (h : n≤C) : volume n C=2^n := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    cases C with
    | zero => omega
    | succ c =>
      rw [volume,ih (by omega),ih (by omega),Nat.pow_succ,Nat.mul_two]

theorem mono (h : n≤m) : volume n C≤volume m C := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    cases C with
    | zero => simp
    | succ c => rw [volume]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem blocks (n m C : Nat) : m*volume n C≤volume (n+m) (C+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,volume]
    exact Nat.add_le_add ih (mono (Nat.le_add_right n m))

theorem lower (h : m*C≤n) : m^C≤volume n C := by
  apply Nat.le_trans _ (mono h)
  clear h
  induction C with
  | zero => simp
  | succ c ih =>
    rw [Nat.pow_succ,Nat.mul_comm,Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left m ih) (blocks _ _ _)

#print axioms upper
#print axioms full
#print axioms lower
end LangtonsAnt.Pigment.Gloss
