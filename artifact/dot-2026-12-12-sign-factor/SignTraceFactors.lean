import SignTraceRatio

/-!
# Vanishing exponential overhead

For every k, soon both k-th powers of the factor counts
are within a multiplicative 2^n of one another. No logarithms
or abstract limit formalism are used.
-/

namespace LangtonsAnt.SignTrace

def threshold (X : List Point) (k : Nat) := (4*X.length*k+5)*k

def ZeroEntropy (F : Family) (R : Board) :=
  ∀ k, ∃ N, ∀ n, N≤n → complexity F R n^k≤2^n

variable {X : List Point} {R Q : Board} {c : Bool} {F : Family}
variable {m n k A : Nat}

theorem quadratic (hm : 5≤m) : m*(m+1)≤2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hl : m<5
    · rw [show m=4 by omega];decide
    have ih := ih (by omega)
    rw [Nat.pow_succ]
    calc
      _ ≤ (m+1)*(m*2) := Nat.mul_le_mul_left _ (by omega)
      _ = m*(m+1)*2 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem linear (h : (A*k+5)*k≤n) : (A*n+1)^k≤2^n := by
  by_cases hk : k=0
  · rw [hk,Nat.pow_zero]
    exact Nat.pow_pos (by decide)
  have kp : 0<k := by omega
  have hd := (Nat.le_div_iff_mul_le kp).mpr h
  have hx : n≤k*(n/k+1) := by
    have := Nat.mod_add_div n k
    have := Nat.mod_lt n kp
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hh : A*n+1≤2^(n/k) := by
    calc
      _ ≤ A*(k*(n/k+1))+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hx) _
      _ ≤ (A*k+1)*(n/k+1) := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc];omega
      _ ≤ (n/k)*(n/k+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := quadratic (by omega)
  apply Nat.le_trans (Nat.pow_le_pow_left hh k)
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem margin (h : Apart R Q X c) (F : Family) (hn : threshold X k≤n) :
    complexity F Q n^k≤2^n*complexity F R n^k := by
  have hh := Nat.pow_le_pow_left (general h F n).1 k
  rw [Nat.mul_pow,show 4*n*X.length=4*X.length*n by ac_rfl] at hh
  exact Nat.le_trans hh (Nat.mul_le_mul_right _ (linear hn))

theorem symmetric (h : Apart R Q X c) (F : Family) (hn : threshold X k≤n) :
    complexity F Q n^k≤2^n*complexity F R n^k ∧
      complexity F R n^k≤2^n*complexity F Q n^k :=
  ⟨margin h F hn,margin (reverse h) F hn⟩

theorem transport (h : Apart R Q X c) (hs : ZeroEntropy F R) : ZeroEntropy F Q := by
  intro k
  obtain ⟨N,he⟩ := hs (k*2)
  refine ⟨max N (threshold X (k*2)),?_⟩
  intro n hn
  have hh := Nat.le_trans (margin h F (Nat.le_trans (Nat.le_max_right _ _) hn))
    (Nat.mul_le_mul_left _ (he n (Nat.le_trans (Nat.le_max_left _ _) hn)))
  rw [Nat.pow_mul,←Nat.pow_two] at hh
  by_cases hx : 2^n<complexity F Q n^k
  · have := Nat.pow_lt_pow_left hx (by decide : 2≠0)
    omega
  omega

theorem zero_entropy (h : Apart R Q X c) (F : Family) :
    ZeroEntropy F R ↔ ZeroEntropy F Q :=
  ⟨transport h,transport (reverse h)⟩

end LangtonsAnt.SignTrace
