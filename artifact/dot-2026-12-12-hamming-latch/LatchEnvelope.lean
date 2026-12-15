import LatchGrowth
import LatchScale

/-!
# Absorbing coefficient growth into the discovery exponent

Given A.cap ≤ 2^p, the logarithm to base two of the density cutoff
is at most budget(p,k) times degree(A.radius,k). The free parameter
K absorbs budget into an exponential with base ((K+1)/K)^2.
-/
namespace LangtonsAnt.Hamming.Latch

def bits (k : Nat) := 5*k+k*k/32

private theorem units_cost (A : Base) {k : Nat} (h : A.radius < k) :
    units A k+k ≤ 2^bits k * A.cap := by
  have hk : 2 ≤ k := Nat.le_trans (Nat.succ_le_succ A.pos) h
  have hs : 2*k+3 ≤ 2^(k+1) := by
    clear h
    induction hk with
    | refl => decide
    | step _ ih => rw [Nat.pow_succ];omega
  have hu : units A k ≤ 4*(2^((k+1)*2)*A.cap) := by
    rw [Nat.mul_left_comm 4,Nat.pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 2)
  have hr : k ≤ 2^((k+1)*2)*A.cap :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=k)))
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.le_mul_of_pos_right _ A.positive))
  have ht : units A k+k ≤ 8*(2^((k+1)*2)*A.cap) := by omega
  have hi : (k+1)*2+3 ≤ bits k := by unfold bits;omega
  refine Nat.le_trans ht (Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)))
  rw [Nat.pow_add]
  change 8*(2^((k+1)*2)*A.cap) = 2^((k+1)*2)*8*A.cap
  ac_rfl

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

theorem coeff_bits (A : Base) (k : Nat) : coeff A k ≤ 2^bits k * A.cap := by
  induction k with
  | zero => simp [coeff,bits]
  | succ k ih =>
    rw [coeff]
    split
    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    · rename_i h
      refine Nat.max_le_of_le_of_le (units_cost A (by omega))
        (Nat.le_trans (Nat.mul_le_mul_left _ ih) ?_)
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (bits_step k)

def budget (p k : Nat) := p+5+(162*k+k*k)/32
def cutoff (r p k : Nat) := budget p k * degree r k

theorem coeff_budget (A : Base) {p : Nat} (hp : A.cap ≤ 2^p) (k : Nat) :
    coeff A k * (2*(k+1)) ≤ 2^budget p k := by
  have hm : 2*(k+1) ≤ 2^(5+k/16) := by
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n := k/16)
    omega
  have hc := Nat.le_trans (coeff_bits A k) (Nat.mul_le_mul_left _ hp)
  refine Nat.le_trans (Nat.mul_le_mul hc hm) ?_
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold bits budget;omega)

theorem budget_square {K p : Nat} (h : 81 ≤ K) (hp : 32*(p+5) ≤ K^2) (k : Nat) :
    32*budget p k ≤ (K+k)^2 := by
  have hm := Nat.mul_le_mul_right k h
  rw [Nat.pow_two] at hp
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm k K]
  unfold budget
  omega

theorem cutoff_power {a b r p K q d E : Nat} (ha : b ≤ a) (hb : 0 < b)
    (hr : a^r*b+b^(r+1) ≤ a^(r+1)) (hK : 81 ≤ K) (hp : 32*(p+5) ≤ K^2)
    (hm : (a*(K+1)^2)^q ≤ 2^d * (b*K^2)^q) (hn : (K^2)^q ≤ 2^E * 32^q) (k : Nat) :
    (cutoff r p k)^q ≤ 2^(E+d*k) := by
  refine absorb (a:=a*(K+1)^2) (b:=b*K^2) (A:=K^2) (B:=32)
    (Nat.mul_pos hb (Nat.pow_pos (by omega : 0 < K))) (by decide) ?_ hm hn
  have hk := Nat.le_trans (Nat.mul_le_mul_left _ (budget_square hK hp k)) (inflate_square K k)
  have h := Nat.mul_le_mul (degree_root ha hr k) hk
  rw [Nat.mul_pow b,Nat.mul_pow a,cutoff]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))

theorem cutoff_sparse (A : Base) {p : Nat} (hp : A.cap ≤ 2^p) (k : Nat)
    (c : Board) (s : State) (T n : Nat) (hn : 2^cutoff A.radius p k ≤ n) :
    (k+1) * count (Ball c k) (run s T) n ≤ n := by
  rw [cutoff,Nat.pow_mul] at hn
  exact sparse A _ _ _ _ _ _ (Nat.le_trans (Nat.pow_le_pow_left (coeff_budget A hp k) _) hn)

end LangtonsAnt.Hamming.Latch
