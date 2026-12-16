import QuietPairKraft

/-!
# Integer conversion of the two-endpoint roster price

The elementary comparison 4^7≤7^5 permits a saving of b bits
whenever 7k+5b≤2n, before the extra reflection bit at n>0.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair

variable {n k b : Nat}

theorem seventh {m u : Nat} (h : 5*m≤7*u) : 4^m≤7^u := by
  have hh : (4^m)^5≤(7^u)^5 := by
    calc
      _ = 4^(5*m) := by rw [←Nat.pow_mul,Nat.mul_comm]
      _ ≤ 4^(7*u) := Nat.pow_le_pow_right (by decide) h
      _ = (4^7)^u := Nat.pow_mul _ _ _
      _ ≤ (7^5)^u := Nat.pow_le_pow_left (by decide) _
      _ = (7^u)^5 := by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm]
  by_cases hu : 7^u<4^m
  · have := Nat.pow_lt_pow_left hu (by decide : 5≠0)
    omega
  omega

theorem factor (h : 7*k+5*b≤2*n) : 4^(n+b)*7^k≤7^n := by
  have hh := seventh (m:=n+b) (u:=n-k) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hh)
  rw [←Nat.pow_add,Nat.sub_add_cancel (by omega : k≤n)]
  exact Nat.le_refl _

theorem saving (h : 7*k+5*b≤2*n) :
    multiplier n*size n k*2^b≤2^n := by
  apply HuePoly.root
  apply Nat.le_of_mul_le_mul_left (c:=7^n) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_pow (multiplier n*size n k),←Nat.mul_assoc]
  calc
    _ ≤ 16^n*7^k*(2^b)^2 := Nat.mul_le_mul_right _ (two_endpoint n k)
    _ = 4^(n+b)*7^k*(2^n)^2 := by
      rw [HuePoly.square,HuePoly.square,Nat.pow_add,show (16:Nat)=4*4 by decide,Nat.mul_pow]
      ac_rfl
    _ ≤ 7^n*(2^n)^2 := Nat.mul_le_mul_right _ (factor h)

theorem empty (k : Nat) : size 0 k=1 := by rfl

theorem no_truncation (hn : 0<n) (h : 7*k+5*b≤2*n) :
    b+1≤n ∧ n-1-b+(b+1)=n := by omega

theorem allocation (h : 7*k+5*b≤2*n) : size n k≤2^(n-1-b) := by
  by_cases hn : n=0
  · rw [hn,empty,show b=0 by omega]
    decide
  have hh := saving h
  rw [multiplier,ite_eq_right hn] at hh
  apply Nat.le_of_mul_le_mul_right (c:=2^(b+1)) _ (Nat.pow_pos (by decide))
  rw [←Nat.pow_add,(no_truncation (by omega) h).2,Nat.pow_succ]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) hh

def bits (n k : Nat) := n-1-((2*n-7*k)/5)

theorem compressed (h : 7*k≤2*n) : size n k≤2^bits n k :=
  allocation (by omega)

end LangtonsAnt.BlackCountBound.Sluice.HuePair
