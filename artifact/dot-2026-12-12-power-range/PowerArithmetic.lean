import PowerEstimate

/-!
# Choosing the two length scales

The exponent costs from long moves, short moves and the support-size
prefactor are each bounded, up to a constant, by T/(4r).
-/

namespace LangtonsAnt.RangePower

variable {r b L S : Nat}

private theorem linear_cost (hr : 0 < r) (T : Nat) :
    T ≤ 4*r * 2^(T/(4*r)) := by
  have hu := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (T/(4*r))) (by omega)
  rw [Nat.mul_comm] at hu
  exact Nat.le_trans (Nat.le_of_lt hu) (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)

private theorem long_cost (hr : 0 < r) (hL : L=16*r) (T : Nat) :
    4^(2*T/L) ≤ 2^(T/(4*r)) := by
  have hu := Nat.mul_div_le (2*T) L
  rw [hL,Nat.mul_assoc] at hu
  suffices hh : 2*(2*T/L) ≤ T/(4*r) by
    have hd := Nat.pow_le_pow_right (n:=2) (by decide) hh
    rw [Nat.pow_mul] at hd
    exact hd
  apply (Nat.le_div_iff_mul_le (by omega : 0<4*r)).mpr
  rw [hL,Nat.mul_comm _ (4*r),Nat.mul_assoc,Nat.mul_left_comm r 2]
  omega

private theorem short_budget (hr : 0<r) (hS : S=96*r*b) (T D : Nat) :
    b*(8*D*(3*T/(S*D))) ≤ T/(4*r) := by
  let q := 3*T/(S*D)
  have hu : S*D*q ≤ 3*T := Nat.mul_div_le _ _
  have he : 3*((b*(8*D*q))*(4*r)) = S*D*q := by
    rw [hS,show (96:Nat)=3*4*8 by decide]
    ac_rfl
  apply (Nat.le_div_iff_mul_le (by omega : 0<4*r)).mpr
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq he) hu) (by decide)

private theorem short_cost (hr : 0<r) (hb : 16*L ≤ 2^b) (hS : S=96*r*b) (T D : Nat) :
    (16*L)^(8*D*(3*T/(S*D)+1)) ≤ 2^(b*(8*D)+T/(4*r)) := by
  apply Nat.le_trans (Nat.pow_le_pow_left hb _)
  rw [← Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_succ,Nat.mul_add]
  have := short_budget hr hS T D
  omega

private theorem combine (hr : 0<r) (T : Nat) :
    T/(4*r) + T/(4*r) + T/(4*r) ≤ T/r := by
  have hu := Nat.mul_div_le T (4*r)
  rw [Nat.mul_assoc] at hu
  apply (Nat.le_div_iff_mul_le hr).mpr
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add]
  omega

def price (r b L S : Nat) := 4*r * base L (S*2^S) * 2^(b*(8*2^S))

theorem scale (hr : 0<r) (hb : 16*L ≤ 2^b) (hL : L=16*r) (hS : S=96*r*b) (T : Nat) :
    T*peak L S T ≤ price r b L S * 2^(T/r) := by
  let e := T/(4*r)
  calc
    _ ≤ (4*r * 2^e) * (base L (S*2^S) * 2^(b*(8*2^S)+e) * 2^e) :=
      Nat.mul_le_mul (linear_cost hr T)
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (short_cost hr hb hS T _)) (long_cost hr hL T))
    _ = price r b L S * 2^(e+e+e) := by
      unfold price
      rw [Nat.pow_add 2 (b*(8*2^S)),Nat.pow_add 2 (e+e),Nat.pow_add 2 e]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (combine hr T))

theorem scales (hr : 0<r) :
    ∃ L S C : Nat, 0<L ∧ 0<S ∧ ∀ T, T*peak L S T ≤ C * 2^(T/r) := by
  let b := 8+r
  let L := 16*r
  let S := 96*r*b
  have hb : 16*L ≤ 2^b := by
    unfold b L
    rw [← Nat.mul_assoc,Nat.pow_add]
    exact Nat.mul_le_mul_left (2^8) (Nat.le_of_lt Nat.lt_two_pow_self)
  exact ⟨L,S,price r b L S,by unfold L;omega,Nat.mul_pos (by omega) (by unfold b;omega),
    scale hr hb rfl rfl⟩

end LangtonsAnt.RangePower
