import SurgePair

/-!
# A triangular cutoff for all horizons

For m = floor(log₂ n), q = floor(log₂ m), the admissible k now reach
sqrt(2q) up to a constant. The denominator costs one additional
linear factor k+2 compared to the quadratic-width estimate.
-/

namespace LangtonsAnt.RangePower.Surge
open Patch (Guard)
open Profile (radix)
open Mouth.Pocket.Ten (rangeSize)
noncomputable section

variable {n T b k : Nat}

theorem quiet (s : State) (n : Nat) : Guard s n (sites s n) 1 := by
  intro q hq
  exact Nat.le_of_not_gt (fun hh => hq.1 (mem_sites (by omega : 0<visits s n q)))

theorem occupation (s : State) (n : Nat) (p : Point) (k : Nat) :
    visits s n p ≤ radix (rangeSize s n) ^ exponent (rangeSize s n) k := by
  by_cases hm : 0<visits s n p
  · have ht := pressure (quiet s n) (by decide) (mem_sites hm) k
    rw [Nat.mul_one] at ht
    exact ht
  · omega

theorem duration (s : State) (n k : Nat) :
    n ≤ rangeSize s n * radix (rangeSize s n) ^ exponent (rangeSize s n) k :=
  total_visits (fun p => occupation s n p k)

theorem count_bits (hn : n ≤ T * radix T ^ b) (h : n.log2*2^k > T) :
    n.log2 ≤ (n.log2.log2+k+6)*(b+1) := by
  let r := n.log2.log2+k+6
  have hz : n.log2 ≠ 0 := by intro e;rw [e,Nat.zero_mul] at h;omega
  have hn' : n≠0 := by intro e;simp [e] at hz
  have hb : radix T ≤ 2^r := by
    have hi : n.log2 < 2^(n.log2.log2+1) := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
    have hu := Nat.mul_le_mul_right (2^k) (Nat.le_of_lt hi)
    have hw : T+1 ≤ 2^(n.log2.log2+1)*2^k := Nat.le_trans h hu
    rw [show r=5+((n.log2.log2+1)+k) by unfold r;omega,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul_left (2^5) hw
  have hh : 2^n.log2 ≤ 2^(r*(b+1)) := by
    calc
      _ ≤ n := (Nat.le_log2 hn').mp (Nat.le_refl _)
      _ ≤ _ := hn
      _ ≤ radix T * radix T ^ b := Nat.mul_le_mul_right _ (by unfold radix;omega)
      _ = radix T ^ (b+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ (2^r)^(b+1) := Nat.pow_le_pow_left hb _
      _ = _ := (Nat.pow_mul _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh

private theorem exponential (r : Nat) (hr : 9≤r) : r*r+12*r ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases he : r=8
    · rw [he];decide
    have hu := ih (by omega)
    rw [Nat.succ_mul r,Nat.mul_succ r,Nat.pow_succ]
    omega

theorem absorb {q k : Nat} (hk : (k+5)*(k+5)≤2*q) :
    2*((q+k+6)*(span k+3)) ≤ 2^q := by
  let r := q-tri k
  have h₀ : q=r+tri k ∧ 4*k+12 ≤ r := by
    rw [Nat.add_mul,Nat.mul_add] at hk
    unfold r tri
    rw [Nat.mul_succ]
    omega
  have hx : 8*(q+k+6) ≤ 2^r := by
    apply Nat.le_trans _ (exponential r (by omega))
    have hs := Nat.mul_le_mul (show 4*k≤r by omega) (show 4*(k+1)≤r by omega)
    rw [Nat.mul_mul_mul_comm] at hs
    unfold tri at h₀
    rw [Nat.mul_succ k k] at hs h₀
    omega
  calc
    _ ≤ 2*((q+k+6)*(4*span k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (by have := span_pos k;omega))
    _ = 8*(q+k+6)*span k := by rw [show (8:Nat)=2*4 by decide];ac_rfl
    _ ≤ 2^r * span k := Nat.mul_le_mul_right _ hx
    _ = 2^q := by rw [span,←Nat.pow_add,←h₀.1]

theorem scaled (s : State) (n k : Nat) (hk : (k+5)*(k+5) ≤ 2*n.log2.log2) :
    n.log2 * 2^k ≤ (n.log2.log2+k+6)*(k+2)*rangeSize s n := by
  let r := n.log2.log2+k+6
  let T := rangeSize s n
  by_cases ht : n.log2*2^k ≤ T
  · exact Nat.le_trans ht (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega)))
  have hu := count_bits (k:=k) (duration s n k) (Nat.lt_of_not_ge ht)
  have hz : n.log2 ≠ 0 := by intro e;rw [e,Nat.zero_mul] at ht;omega
  have ha : 2*(r*(span k+3)) ≤ n.log2 :=
    Nat.le_trans (absorb hk) ((Nat.le_log2 hz).mp (Nat.le_refl _))
  let u := (k+2)*(T-1)/2^(k+1)
  have hf : n.log2 ≤ 2*(r*u) := by
    change n.log2 ≤ r*(u+1+span k+1+1) at hu
    rw [show u+1+span k+1+1=u+(span k+3) by omega,Nat.mul_add] at hu
    omega
  calc
    _ ≤ 2*(r*u)*2^k := Nat.mul_le_mul_right _ hf
    _ = r*(2^(k+1)*u) := by rw [Nat.pow_succ];ac_rfl
    _ ≤ r*((k+2)*(T-1)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ ≤ r*(k+2)*T := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_left _ (by omega)

theorem scaled_window (s : State) (n t k : Nat) (A : List Point)
    (ha : ∀ i, i<n → (run s (t+i)).pos ∈ A) (hk : (k+5)*(k+5) ≤ 2*n.log2.log2) :
    n.log2 * 2^k ≤ (n.log2.log2+k+6)*(k+2)*A.length :=
  Nat.le_trans (scaled (run s t) n k hk) (Nat.mul_le_mul_left _ (cover ha))

end
end LangtonsAnt.RangePower.Surge
