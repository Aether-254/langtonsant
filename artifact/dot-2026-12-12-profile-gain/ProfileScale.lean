import ProfileRange

/-!
# Bounds uniform over all boards and time windows

The number T counts distinct queried sites, not terminal states.
-/

namespace LangtonsAnt.RangePower.Profile
open Mouth.Pocket.Ten (rangeSize)

theorem width_eq (k : Nat) : width k = 2^(k*(k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [width,ih]
    have he : (k+1)*(k+1+1) = 2*(k+1) + k*(k+1) := by
      rw [Nat.mul_succ (k+1),Nat.succ_mul k]
      omega
    rw [he,Nat.pow_add,Nat.pow_mul 2 2]
    rfl

def exponent (T k : Nat) := 2*T/2^k + 1 + 2^(k*(k+1))

theorem occupation (s : State) (n : Nat) (p : Point) (k : Nat) :
    visits s n p ≤ radix (rangeSize s n) ^ exponent (rangeSize s n) k := by
  apply Nat.le_of_not_gt
  intro h
  unfold exponent at h
  rw [←width_eq] at h
  have hu := many h
  exact Nat.not_lt_of_ge hu (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (Nat.pow_pos (by decide)))

theorem duration (s : State) (n k : Nat) :
    n ≤ rangeSize s n * radix (rangeSize s n) ^ exponent (rangeSize s n) k :=
  total_visits (fun p => occupation s n p k)

private theorem binary {n T b k : Nat} (hn : n ≤ T * radix T ^ exponent T k)
    (hb : radix T ≤ 2^b) :
    n.log2 ≤ b*(2*T/2^k) + b*(2^(k*(k+1))+2) := by
  by_cases he : n=0
  · simp [he]
  have hh : 2^n.log2 ≤ 2^(b*(exponent T k+1)) := by
    calc
      _ ≤ n := (Nat.le_log2 he).mp (Nat.le_refl _)
      _ ≤ _ := hn
      _ ≤ radix T * radix T ^ exponent T k :=
        Nat.mul_le_mul_right _ (by unfold radix;omega)
      _ = radix T ^ (exponent T k+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ (2^b)^(exponent T k+1) := Nat.pow_le_pow_left hb _
      _ = _ := (Nat.pow_mul _ _ _).symm
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  rw [←Nat.mul_add]
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ (by unfold exponent;omega))

private theorem exp_quadratic (r : Nat) (hr : 9 ≤ r) : r*r + 12*r ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r=8
    · rw [he];decide
    have hu := ih (by omega)
    rw [Nat.succ_mul r,Nat.mul_succ r,Nat.pow_succ]
    omega

private theorem absorb (q m k : Nat) (hq : q=m.log2) (hk : (k+3)*(k+3) ≤ q) :
    2*((q+k+6)*(2^(k*(k+1))+2)) ≤ m := by
  let r := q-k*(k+1)
  have he : q=r+k*(k+1) ∧ 5*k+9 ≤ r := by
    rw [Nat.add_mul,Nat.mul_add] at hk
    unfold r
    rw [Nat.mul_succ]
    omega
  have hu : 6*(q+k+6) ≤ 2^r := by
    have hh := Nat.mul_le_mul (show 2*k ≤ r by omega) (show 3*k ≤ r by omega)
    rw [Nat.mul_mul_mul_comm,Nat.mul_assoc] at hh
    have h₁ := he.1
    rw [Nat.mul_succ] at h₁
    apply Nat.le_trans _ (exp_quadratic r (by omega))
    omega
  have hm : 2^q ≤ m := (Nat.le_log2 (by have := Nat.log2_le_self m;omega)).mp (by omega)
  calc
    _ ≤ 2*((q+k+6)*(3*2^(k*(k+1)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by have := Nat.pow_pos (n:=k*(k+1)) (by decide : 0<2);omega))
    _ = 6*(q+k+6)*2^(k*(k+1)) := by rw [show (6:Nat)=2*3 by decide];ac_rfl
    _ ≤ 2^r * 2^(k*(k+1)) := Nat.mul_le_mul_right _ hu
    _ = 2^q := by rw [←Nat.pow_add,←he.1]
    _ ≤ m := hm

/-- For m=floor(log₂ n), q=floor(log₂ m), every integer k with
(k+3)^2 ≤ q gives m·2^k ≤ 4(q+k+6) times the distinct range. -/
theorem scaled (s : State) (n k : Nat) (hk : (k+3)*(k+3) ≤ n.log2.log2) :
    n.log2 * 2^k ≤ 4*(n.log2.log2+k+6)*rangeSize s n := by
  let b := n.log2.log2+k+6
  let T := rangeSize s n
  have ha : 2*(b*(2^(k*(k+1))+2)) ≤ n.log2 := absorb _ _ _ rfl hk
  by_cases ht : n.log2 * 2^k ≤ T
  · exact Nat.le_trans ht (Nat.le_mul_of_pos_left T (by omega))
  have hm : n.log2 ≠ 0 := by intro he;rw [he,Nat.zero_mul] at ht;omega
  have hb : radix T ≤ 2^b := by
    have hi : n.log2 < 2^(n.log2.log2+1) := (Nat.log2_lt hm).mp (Nat.lt_succ_self _)
    have hu := Nat.mul_le_mul_right (2^k) (Nat.le_of_lt hi)
    have hw : T+1 ≤ 2^(n.log2.log2+1)*2^k := Nat.le_trans (by omega) hu
    rw [show b=5+((n.log2.log2+1)+k) by unfold b;omega,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul_left (2^5) hw
  have hu := binary (duration s n k) hb
  have hm' : n.log2 ≤ 2*b*(2*T/2^k) := by
    rw [Nat.mul_assoc]
    change n.log2 ≤ b*(2*T/2^k)+b*(2^(k*(k+1))+2) at hu
    omega
  calc
    _ ≤ 2*b*(2*T/2^k)*2^k := Nat.mul_le_mul_right _ hm'
    _ = 2*b*(2^k*(2*T/2^k)) := by ac_rfl
    _ ≤ 2*b*(2*T) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = 4*b*T := by rw [show (4:Nat)=2*2 by decide];ac_rfl

theorem scaled_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (run s (t+i)).pos ∈ A) (hk : (k+3)*(k+3) ≤ n.log2.log2) :
    n.log2 * 2^k ≤ 4*(n.log2.log2+k+6)*A.length :=
  Nat.le_trans (scaled (run s t) n k hk) (Nat.mul_le_mul_left _ (cover ha))

end LangtonsAnt.RangePower.Profile
