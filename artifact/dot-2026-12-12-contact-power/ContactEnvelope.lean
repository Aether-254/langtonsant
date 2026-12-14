import ContactBound

/-!
# The discovery-clock recurrence grows more slowly than √2 to the k

A rational upper bound on the characteristic root and a quadratic
envelope on the binary length of the coefficient. Integer arithmetic
is sufficient, including all short initial cases.
-/
namespace LangtonsAnt.Hamming.Contact

private theorem extend (k : Nat)
    (ha : 5*21^(k+3)*degree (k+3) ≤ 3*29^(k+3))
    (hb : 5*21^k*degree k ≤ 3*29^k) :
    5*21^(k+4)*degree (k+4) ≤ 3*29^(k+4) := by
  rw [degree_step,Nat.mul_add]
  have h₁ := Nat.mul_le_mul_left 21 ha
  have h₂ := Nat.mul_le_mul_left (21^4) hb
  have h₃ : 21*(3*29^(k+3)) + 21^4*(3*29^k) ≤ 3*29^(k+4) := by
    rw [Nat.pow_add 29 k 3,Nat.pow_add 29 k 4]
    omega
  apply Nat.le_trans _ h₃
  exact Nat.add_le_add
    (Nat.le_trans (Nat.le_of_eq (by rw [Nat.pow_succ 21 (k+3)];ac_rfl)) h₁)
    (Nat.le_trans (Nat.le_of_eq (by rw [Nat.pow_add 21 k 4];ac_rfl)) h₂)

theorem degree_growth {k : Nat} (hk : 2 ≤ k) :
    5*21^k*degree k ≤ 3*29^k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases ht : k < 6
    · have he : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases he with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨j,rfl⟩ : ∃ j, k=j+4 := ⟨k-4,by omega⟩
    exact extend j (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

def bits (k : Nat) := 7+5*k+k*k/32

private theorem units_bound {k : Nat} (h : 4 ≤ k) : units k+k ≤ 2^bits k := by
  by_cases he : k=4
  · subst k;decide
  have hs : 2*k+3 ≤ 2^k := by
    clear he
    induction h with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ];omega
  have hu : units k ≤ 2^(2*k)*(4*149184) := by
    rw [Nat.mul_comm 2 k,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)
  have hk : k ≤ 2^(2*k) :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hh : units k+k ≤ 2^(2*k+20) := by rw [Nat.pow_add];omega
  exact Nat.le_trans hh (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))

private theorem bits_step (k : Nat) : 2*(k+1)*2^bits k ≤ 2^bits (k+1) := by
  let t := (2*k+1)/32
  have ht : 2*(k+1) ≤ 2^(5+t) := by
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n := t)
    unfold t at *
    omega
  have hd : 5+t+bits k ≤ bits (k+1) := by
    unfold bits t
    simp only [Nat.mul_succ,Nat.add_mul,Nat.one_mul]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ ht) (by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) hd)

theorem coeff_bound (k : Nat) : coeff k ≤ 2^bits k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 => decide
    | j+4 =>
      rw [coeff]
      exact Nat.max_le_of_le_of_le (units_bound (by omega))
        (Nat.le_trans (Nat.mul_le_mul_left _ (ih (j+3) (by omega))) (bits_step (j+3)))

def budget (k : Nat) := 12+(162*k+k*k)/32

theorem budget_bound (k : Nat) : coeff k * (2*(k+1)) ≤ 2^budget k := by
  have hm : 2*(k+1) ≤ 2^(5+k/16) := by
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n := k/16)
    omega
  refine Nat.le_trans (Nat.mul_le_mul (coeff_bound k) hm) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold bits budget;omega)

def cutoff (k : Nat) := budget k * degree k

theorem cutoff_sparse (k : Nat) (c : Board) (s : State) (T n : Nat) (hn : 2^cutoff k ≤ n) :
    (k+1) * count (Ball c k) (run s T) n ≤ n := by
  rw [cutoff,Nat.pow_mul] at hn
  exact sparse _ _ _ _ _ _ (Nat.le_trans (Nat.pow_le_pow_left (budget_bound k) _) hn)

end LangtonsAnt.Hamming.Contact
