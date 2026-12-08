import Lean.Elab.Tactic.Omega

namespace Round62

-- Conditional time obstructions only; no enumeration completeness claim.
theorem cycleB (a b c d e : Int)
    (h1 : b = a + 1) (h2 : c = b + 1) (h3 : d = c + 1)
    (h4 : d < e) (h5 : a = e + 1) : False := by omega

theorem cycleC (a b c d : Int)
    (h1 : b = a + 1) (h2 : c = b + 1)
    (h3 : d = c + 1) (h4 : a = d + 1) : False := by omega

theorem tr1_cycle6 (a b c d e f : Int)
    (h1 : b = a + 1) (h2 : b < c) (h3 : d = c + 1)
    (h4 : d < e) (h5 : f = e + 1) (h6 : a = f + 1) : False := by
  omega

theorem conditional_cover (B C : Prop) (cover : B ∨ C)
    (noB : B → False) (noC : C → False) : False := by
  cases cover with
  | inl h => exact noB h
  | inr h => exact noC h

-- Multiplication is bounded using its sign, before linear arithmetic.
theorem modular_adjacency (m d k : Int) (hm : 5 ≤ m)
    (lo : -4 ≤ d) (hi : d ≤ 4) (heq : d = m * k) : d = 0 := by
  have hk : k = 0 := by
    by_cases hp : 0 < k
    · have h : m * 1 ≤ m * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · by_cases hn : k < 0
      · have h : m * k ≤ m * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      · omega
  subst k
  simpa using heq

theorem connection_budget (P S : Int)
    (h : -139 + 2 * P = S - 28 + P) : P = 111 + S := by omega

theorem budget_lower (P S : Int) (h : P = 111 + S) (hs : 107 ≤ S) :
    218 ≤ P := by omega

-- For a fixed voltage k, the endpoint equation is linear in P.
theorem connection_rewrite (P L k a b : Int)
    (h : b = a + L - 1 - P * k) : L = b - a + 1 + P * k := by omega

-- A cycle with accumulated increment c and voltage v satisfies 0=c-P*v.
theorem seam_zero (P c : Int) (hc : 0 < c) (h : 0 = c - P * 0) : False := by omega

theorem seam_negative (P c v : Int) (hp : 0 ≤ P) (hc : 0 < c)
    (hv : v ≤ 0) (h : 0 = c - P * v) : False := by
  have hprod : P * v ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hp hv
  omega

end Round62

#print axioms Round62.cycleB
#print axioms Round62.cycleC
#print axioms Round62.tr1_cycle6
#print axioms Round62.conditional_cover
#print axioms Round62.modular_adjacency
#print axioms Round62.connection_budget
#print axioms Round62.budget_lower
#print axioms Round62.connection_rewrite
#print axioms Round62.seam_zero
#print axioms Round62.seam_negative
