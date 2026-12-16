import QuietPolyRatio

/-!
# An integral central-coefficient estimate

(28m+16+28(m mod 2))·c(m)^2 ≤ 18·4^m. The two even base cases are separate;
in the step the required polynomial inequality differs from
equality by exactly 8(k−1). Odd rows follow from the next even row.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HuePascal (center)

theorem auxiliary {k : Nat} (hk : 1≤k) :
    (56*(k+1)+16)*(2*k+1)^2≤(56*k+16)*4*(k+1)^2 := by
  have h : (56*(k+1)+16)*(2*k+1)^2+8*k=(56*k+16)*4*(k+1)^2+8 := by grind
  omega

theorem transfer {k x y M : Nat} (hk : 1≤k)
    (h : (k+1)*y=2*(2*k+1)*x) (hb : (56*k+16)*x^2≤M) :
    (56*(k+1)+16)*y^2≤M*16 := by
  apply Nat.le_of_mul_le_mul_right (c:=(k+1)^2) _ (Nat.pow_pos (by omega))
  calc
    _ = (56*(k+1)+16)*((k+1)*y)^2 := by rw [Nat.mul_pow];ac_rfl
    _ = (56*(k+1)+16)*(2*k+1)^2*(4*x^2) := by rw [h];grind
    _ ≤ (56*k+16)*4*(k+1)^2*(4*x^2) := Nat.mul_le_mul_right _ (auxiliary hk)
    _ = (56*k+16)*x^2*16*(k+1)^2 := by grind
    _ ≤ M*16*(k+1)^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)

theorem even (k : Nat) : (56*k+16)*center (2*k)^2≤18*4^(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : 1≤k
    · rw [show 2*(k+1)=2*k+2 by omega,Nat.pow_add,←Nat.mul_assoc]
      exact transfer hk (recycle k) ih
    rw [show k=0 by omega]
    decide

theorem odd (k : Nat) : (56*(k+1)+16)*center (2*k+1)^2≤18*4^(2*k+1) := by
  have hh := even (k+1)
  rw [doubles,Nat.mul_pow] at hh
  apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
  calc
    _ = (56*(k+1)+16)*(2^2*center (2*k+1)^2) := by rw [show (2:Nat)^2=4 by decide];ac_rfl
    _ ≤ 18*4^(2*(k+1)) := hh
    _ = 4*(18*4^(2*k+1)) := by rw [show 2*(k+1)=2*k+1+1 by omega,Nat.pow_succ];ac_rfl

def weight (m : Nat) := 28*m+16+28*(m%2)

theorem scalar (m : Nat) : weight m*center m^2≤18*4^m := by
  obtain ⟨k,hk⟩ : ∃ k, m=2*k ∨ m=2*k+1 := ⟨m/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [show weight (2*k)=56*k+16 by unfold weight;omega]
    exact even k
  rw [show weight (2*k+1)=56*(k+1)+16 by unfold weight;omega]
  exact odd k

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
