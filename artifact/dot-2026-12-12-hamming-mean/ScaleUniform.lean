import ScaleEnvelope

/-!
# Admit the full shape factor but on the E-th power scale

Use the same classification of ball hits as in ScaleBound. This time
absorb the overhead by charging at most 4096 per exponent, rather than
requiring the coefficient itself to exceed the shape count. The result
is aimed at asymptotic growth in k, not optimal small-radius constants.
-/
namespace LangtonsAnt.Hamming.Scales

private theorem absorb {k D : Nat} (hk : 4 ≤ k) {B : Nat}
    (hB : 4096*(3*B) ≤ amplitude k * D) :
    D * (units k * (3*B)^(quota k / 2)) + (k*D) * (3*B)^(quota k / 2) ≤
      (amplitude k * D)^degree k := by
  rw [← Nat.mul_assoc D,Nat.mul_comm D (units k),← Nat.add_mul,← Nat.add_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right D (units_cap hk))) ?_
  rw [degree,ite_eq_right (show ¬ k < 4 by omega),Nat.pow_add,Nat.pow_add _ 1,Nat.pow_one,
    Nat.pow_one]
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_right D (amplitude_large hk))
    (Nat.pow_le_pow_left hB (quota k / 2))
  rw [Nat.mul_pow] at ht
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ht

private theorem small_amplitude {k : Nat} (hk : k < 4) : coeff k ≤ amplitude k := by
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ _ => omega

theorem uniform_bound (k D : Nat) (hD : 0 < D) (c : Board) (s : State) (n : Nat) :
    D * count (Ball c k) s n ≤ n + (amplitude k * D)^degree k := by
  induction k using Nat.strongRecOn generalizing D c s n with
  | ind k ih =>
    by_cases hk : k < 4
    · exact Nat.le_trans (ball_bound k D hD c s n)
        (Nat.add_le_add_left (Nat.pow_le_pow_left
          (Nat.mul_le_mul_right _ (small_amplitude hk)) _) _)
    have hk' : 4 ≤ k := by omega
    let B := amplitude (k-1) * (2*(k*D))
    have hB : 0 < B :=
      Nat.mul_pos (amplitude_pos _) (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hD))
    let d := quota k / 2
    let f := fun j => Far c k (k-j) (B^degree j)
    let P := fun u => ∃ j ∈ List.range k, f j u
    have hfar (j : Nat) (hj : j ∈ List.range k) :
        (k*D) * count (f j) s n ≤ n + (k*D) * (3*B)^d := by
      have hj' := List.mem_range.mp hj
      let L := B^degree j
      have ht : L ≤ (3*B)^d := Nat.le_trans (Nat.pow_le_pow_right hB (degree_cap hj' hk'))
        (Nat.pow_le_pow_left (by omega) _)
      have hb (u : State) : (k*D) * count (f j) u L ≤ L := by
        obtain ⟨b,he⟩ := far_block c (show k-j ≤ k by omega) L u
        rw [show k-(k-j) = j by omega] at he
        have h := Nat.mul_le_mul_left (k*D) (show count (f j) u L ≤ count (Ball b j) u L from he)
        have hs := ih j hj' (2*(k*D))
          (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hD)) b u L
        have ha : amplitude j ≤ amplitude (k-1) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (by omega : j ≤ k-1)) (by omega))
        have hp : (amplitude j * (2*(k*D)))^degree j ≤ L :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ha) _
        rw [Nat.mul_assoc] at hs
        omega
      exact Nat.le_trans (every_block (Nat.pow_pos hB) hb s n)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
    have hr : D * count P s n ≤ n + (k*D) * (3*B)^d := by
      have h := count_union_scaled (List.range k) f hfar
      rw [List.length_range,Nat.mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (by omega)
    have hl := Nat.mul_le_mul_left D (labeled_count c k hB s n)
    have hh := absorb (D := D) (B := B) hk' (by
      apply Nat.le_trans _ (Nat.mul_le_mul_right D (amplitude_step hk'))
      unfold B
      rw [show (6 : Nat) = 3*2 by decide]
      exact Nat.le_of_eq (by ac_rfl))
    have hc := Nat.mul_le_mul_left D (count_cases (Q := Labeled c k B) (R := P)
      (s := s) (n := n) (fun _ _ h => classify h B))
    rw [Nat.mul_add] at hc
    unfold d at hr
    omega

def cutoff (k : Nat) := (3*k*k+k+1) * degree k

theorem cutoff_sparse (k : Nat) (c : Board) (s : State) (T n : Nat) (hn : 2^cutoff k ≤ n) :
    (k+1) * count (Ball c k) (run s T) n ≤ n := by
  have hm : amplitude k * (2*(k+1)) ≤ 2^(3*k*k+k+1) := by
    rw [Nat.add_assoc,Nat.pow_add,Nat.pow_succ 2 k,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := k)))
  have hx : (amplitude k * (2*(k+1)))^degree k ≤ n := by
    rw [cutoff,Nat.pow_mul] at hn
    exact Nat.le_trans (Nat.pow_le_pow_left hm _) hn
  have ht := uniform_bound k (2*(k+1)) (by omega) c (run s T) n
  rw [Nat.mul_assoc] at ht
  omega

end LangtonsAnt.Hamming.Scales
