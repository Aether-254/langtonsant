import ScaleBound

/-!
# Sublinear power bounds on all Hamming-ball counts

Use D = 1 + floor(2*n/a) when a > 0 hits occur. Then
2*n < D*a ≤ 3*n, so the additive-loss estimate can be rearranged
without extracting roots or using real analysis.
-/
namespace LangtonsAnt.Hamming.Scales

theorem power_of_bound {a n e C : Nat} (he : 0 < e) (ha : a ≤ n)
    (h : ∀ D : Nat, 0 < D → D*a ≤ n + (C*D)^e) :
    a^e ≤ (3*C)^e * n^(e-1) := by
  by_cases hz : a = 0
  · rw [hz,Nat.zero_pow he];exact Nat.zero_le _
  let D := 2*n / a + 1
  have h₁ : 2*n < D*a := by rw [Nat.mul_comm D];exact Nat.lt_mul_div_succ _ (show 0 < a by omega)
  have h₂ : D*a ≤ 3*n := by
    unfold D
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (2*n) a
    omega
  have h₃ := h D (Nat.succ_pos _)
  have h₄ : n ≤ (C*D)^e := by omega
  have h₅ : C*D*a ≤ 3*C*n := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left C h₂) (Nat.le_of_eq (by ac_rfl))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  calc
    n*a^e ≤ (C*D)^e*a^e := Nat.mul_le_mul_right _ h₄
    _ = (C*D*a)^e := (Nat.mul_pow _ _ _).symm
    _ ≤ (3*C*n)^e := Nat.pow_le_pow_left h₅ _
    _ = n*((3*C)^e * n^(e-1)) := by
      rw [Nat.mul_pow,← Nat.pow_sub_mul_pow n (show 1 ≤ e by omega),Nat.pow_one]
      ac_rfl

theorem ball_power (k : Nat) (c : Board) (s : State) (n : Nat) :
    (count (Ball c k) s n)^degree k ≤ (3*coeff k)^degree k * n^(degree k-1) :=
  power_of_bound (degree_pos k) (count_le _ _ _) (fun D hD => ball_bound k D hD c s n)

theorem sample_power (k : Nat) (c : Board) (s : State) (T n : Nat)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ i ∈ ts, i < n ∧ Ball c k (run s (T+i))) :
    ts.length^degree k ≤ (3*coeff k)^degree k * n^(degree k-1) := by
  refine Nat.le_trans (Nat.pow_le_pow_left ?_ _) (ball_power k c (run s T) n)
  apply hd.length_le_of_subset
  intro i hi
  apply mem_slots.mpr
  simpa only [run_add] using ht i hi

theorem low_power (k : Nat) (s : State) (T n : Nat)
    {ts : List Nat} (hd : ts.Nodup) (ht : ∀ i ∈ ts, i < n ∧ LowBlack.Few (run s (T+i)) k) :
    ts.length^degree k ≤ (3*coeff k)^degree k * n^(degree k-1) :=
  sample_power k (fun _ => false) s T n hd
    (fun i hi => ⟨(ht i hi).1,(white_ball k _).mpr (ht i hi).2⟩)

theorem radius_four (c : Board) (s : State) (n : Nat) :
    (count (Ball c 4) s n)^3 ≤ 10741248^3 * n^2 := ball_power 4 c s n

theorem radius_five (c : Board) (s : State) (n : Nat) :
    (count (Ball c 5) s n)^4 ≤ 322237440^4 * n^3 := ball_power 5 c s n

theorem radius_six (c : Board) (s : State) (n : Nat) :
    (count (Ball c 6) s n)^6 ≤ 11600547840^6 * n^5 := ball_power 6 c s n

end LangtonsAnt.Hamming.Scales
