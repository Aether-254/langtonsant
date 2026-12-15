import LangtonsAnt

/-!
# Integer amplification without an analytic limit theorem

If x<y then from k>c·x onwards, the factor (y/x)^k dominates c.
The statement also covers x=0.
-/
namespace LangtonsAnt.Pigment.Calyx
set_option maxHeartbeats 1000000
variable {x y c k : Nat}

theorem binomial (a : x<y) (k : Nat) : (x+k)*x^k≤x*y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (x+(k+1))*x≤(x+k)*y := by
      calc
        _ = (x+k)*x+x := by rw [←Nat.add_assoc,Nat.add_mul,Nat.one_mul]
        _ ≤ (x+k)*x+(x+k) := Nat.add_le_add_left (by omega) _
        _ = (x+k)*(x+1) := (Nat.mul_succ ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ a
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (x+(k+1))*x*x^k := by ac_rfl
      _ ≤ (x+k)*y*x^k := Nat.mul_le_mul_right _ h
      _ = ((x+k)*x^k)*y := by ac_rfl
      _ ≤ (x*y^k)*y := Nat.mul_le_mul_right _ ih
      _ = _ := Nat.mul_assoc ..

theorem amplify (a : x<y) (b : c*x<k) : c*x^k<y^k := by
  by_cases p : 0<x
  · apply Nat.lt_of_mul_lt_mul_left (a:=x)
    calc
      _ = c*x*x^k := by ac_rfl
      _ < (x+k)*x^k := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos p)
      _ ≤ _ := binomial a _
  have e : x=0 := by omega
  rw [e,Nat.zero_pow (by omega),Nat.mul_zero]
  exact Nat.pow_pos (by omega)

theorem remove_factor (h : ∀ k, y^k≤c*x^k) : y≤x := by
  by_cases b : y≤x
  · exact b
  have e := amplify (c:=c) (Nat.lt_of_not_le b) (Nat.lt_succ_self _)
  exact (Nat.not_lt_of_le (h _) e).elim

#print axioms binomial
#print axioms amplify
#print axioms remove_factor
end LangtonsAnt.Pigment.Calyx
