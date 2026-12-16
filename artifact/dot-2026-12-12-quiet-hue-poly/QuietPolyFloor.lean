import QuietPolyCenter

/-!
# A matching scalar lower estimate

This lower estimate concerns the central coefficient only. It
does not give a physical lower bound for a Hamming decoder.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HuePascal (center)

theorem reverse_step {k x y M : Nat}
    (h : (k+1)*y=2*(2*k+1)*x) (hb : M≤4*k*x^2) :
    M*16≤4*(k+1)*y^2 := by
  apply Nat.le_of_mul_le_mul_right (c:=(k+1)^2) _ (Nat.pow_pos (by omega))
  calc
    _ ≤ 4*k*x^2*16*(k+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)
    _ ≤ 4*k*x^2*16*(k+1)^2+16*(k+1)*x^2 := Nat.le_add_right _ _
    _ = 4*(k+1)*(2*(2*k+1)*x)^2 := by grind
    _ = 4*(k+1)*y^2*(k+1)^2 := by rw [←h,Nat.mul_pow];ac_rfl

theorem even_floor (k : Nat) (hk : 1≤k) : 4^(2*k)≤4*k*center (2*k)^2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases ht : 1≤k
    · rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add]
      exact reverse_step (recycle k) (ih ht)
    rw [show k=0 by omega]
    decide

theorem odd_floor (k : Nat) : 4^(2*k+1)≤4*(k+1)*center (2*k+1)^2 := by
  have ht := even_floor (k+1) (by omega)
  rw [doubles,Nat.mul_pow,show 2*(k+1)=2*k+1+1 by omega,Nat.pow_succ] at ht
  apply Nat.le_of_mul_le_mul_right (c:=4) _ (by decide)
  exact Nat.le_trans ht (Nat.le_of_eq (by rw [show (2:Nat)^2=4 by decide];ac_rfl))

def allowance (m : Nat) := 2*m+2

theorem floor (m : Nat) : 4^m≤allowance m*center m^2 := by
  obtain ⟨k,hk⟩ : ∃ k, m=2*k ∨ m=2*k+1 := ⟨m/2,by omega⟩
  rcases hk with rfl|rfl
  · by_cases hp : 1≤k
    · exact Nat.le_trans (even_floor k hp) (Nat.mul_le_mul_right _ (by unfold allowance;omega))
    rw [show k=0 by omega]
    decide
  rw [show allowance (2*k+1)=4*(k+1) by unfold allowance;omega]
  exact odd_floor k

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
