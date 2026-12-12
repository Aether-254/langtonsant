import ScaleKeys

/-!
# Multiscale escape rate for Hamming balls

For every integer D ≥ 1 a radius-k ball is hit at most
(n + (coeff k * D)^(degree k)) / D times in any n-step window.
Both constants depend only on k. No assumption of finite support,
periodicity, or recurrence is made on the ant.
-/
namespace LangtonsAnt.Hamming.Scales

def coeff : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 1027
  | 3 => 149184
  | k+4 => max (units (k+4)+(k+4)) (6*(k+4)*coeff (k+3))

theorem coeff_step {k : Nat} (hk : 4 ≤ k) :
    units k+k ≤ coeff k ∧ 6*k*coeff (k-1) ≤ coeff k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+4 := ⟨k-4,by omega⟩
  rw [coeff]
  exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

theorem coeff_next (k : Nat) : coeff k ≤ coeff (k+1) := by
  by_cases hk : 4 ≤ k+1
  · have h := (coeff_step hk).2
    apply Nat.le_trans _ h
    exact Nat.le_mul_of_pos_left _ (by omega)
  · cases k with
    | zero => decide
    | succ k =>
      cases k with
      | zero => decide
      | succ k =>
        cases k with
        | zero => decide
        | succ _ => omega

theorem coeff_mono {i j : Nat} (h : i ≤ j) : coeff i ≤ coeff j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (coeff_next _)

theorem coeff_pos (k : Nat) : 0 < coeff k := coeff_mono (Nat.zero_le k)

private def base (k D : Nat) := (2*k*coeff (k-1))*D

private theorem base_pos {k D : Nat} (hk : 4 ≤ k) (hD : 0 < D) : 0 < base k D :=
  Nat.mul_pos (Nat.mul_pos (by omega) (coeff_pos _)) hD

private theorem base_le {k D : Nat} (hk : 4 ≤ k) :
    3*base k D ≤ coeff k * D := by
  unfold base
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right D (coeff_step hk).2

private def Rare (c : Board) (k B j : Nat) := Far c k (k-j) (B^degree j)

private def Bound (k : Nat) :=
  ∀ D : Nat, 0 < D → ∀ (c : Board) (s : State) (n : Nat),
    D * count (Ball c k) s n ≤ n + (coeff k * D)^degree k

private theorem rare_count {k D j : Nat} (hk : 4 ≤ k) (hD : 0 < D)
    (hj : j < k) (ih : Bound j) (c : Board) (s : State) (n : Nat) :
    (k*D) * count (Rare c k (base k D) j) s n ≤
      n + (k*D) * (3*base k D)^(quota k / 2) := by
  let L := (base k D)^degree j
  have hB := base_pos hk hD
  have hL : 0 < L := Nat.pow_pos hB
  have hm : coeff j * (2*(k*D)) ≤ base k D := by
    have h := Nat.mul_le_mul_right (2*(k*D)) (coeff_mono (show j ≤ k-1 by omega))
    refine Nat.le_trans h (Nat.le_of_eq ?_)
    unfold base
    ac_rfl
  have hs (u : State) : (k*D) * count (Rare c k (base k D) j) u L ≤ L := by
    obtain ⟨b,hb⟩ := far_block c (show k-j ≤ k by omega) L u
    rw [show k-(k-j) = j by omega] at hb
    have he : count (Rare c k (base k D) j) u L ≤ count (Ball b j) u L := hb
    have hit := ih (2*(k*D)) (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hD)) b u L
    have hp : (coeff j * (2*(k*D)))^degree j ≤ L := Nat.pow_le_pow_left hm _
    rw [Nat.mul_assoc] at hit
    have := Nat.mul_le_mul_left (k*D) he
    omega
  have ht := every_block hL hs s n
  have hu : L ≤ (3*base k D)^(quota k / 2) :=
    Nat.le_trans (Nat.pow_le_pow_right hB (degree_cap hj hk))
      (Nat.pow_le_pow_left (by omega) _)
  exact Nat.le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)

private theorem large {k : Nat} (hk : 4 ≤ k) (ih : ∀ j < k, Bound j) : Bound k := by
  intro D hD c s n
  let B := base k D
  let d := quota k / 2
  let P := fun u => ∃ j ∈ List.range k, Rare c k B j u
  have hr : D * count P s n ≤ n + (k*D) * (3*B)^d := by
    have h := count_union_scaled (List.range k) (Rare c k B) (s := s) (n := n)
      (fun j hj => rare_count hk hD (List.mem_range.mp hj) (ih j (List.mem_range.mp hj)) c s n)
    rw [List.length_range,Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hl := Nat.mul_le_mul_left D (labeled_count c k (base_pos hk hD) s n)
  have hm : D * (units k * (3*B)^d) + (k*D) * (3*B)^d ≤ (coeff k * D)^degree k := by
    rw [degree,ite_eq_right (show ¬ k < 4 by omega),Nat.pow_add,Nat.pow_one,
      ← Nat.mul_assoc D,Nat.mul_comm D (units k),← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (coeff_step hk).1)
      (Nat.pow_le_pow_left (base_le hk) _)
  have ht := Nat.mul_le_mul_left D (count_cases (Q := Labeled c k B) (R := P)
    (s := s) (n := n) (fun _ _ h => classify h B))
  rw [Nat.mul_add] at ht
  change D * count (Labeled c k B) s n ≤ D * (units k * (3*B)^d) at hl
  omega

theorem ball_bound (k D : Nat) (hD : 0 < D) (c : Board) (s : State) (n : Nat) :
    D * count (Ball c k) s n ≤ n + (coeff k * D)^degree k := by
  suffices h : Bound k from h D hD c s n
  clear D hD c s n
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : 4 ≤ k
    · exact large hk ih
    intro D _ c s n
    rw [degree,ite_eq_left (by omega : k < 4),Nat.pow_one,Nat.mul_comm (coeff k)]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    cases k with
    | zero => exact at_most_once c s n
    | succ k =>
      cases k with
      | zero => exact one_three c s n
      | succ k =>
        cases k with
        | zero => exact two_bound c s n
        | succ k =>
          cases k with
          | zero => exact three_bound c s n
          | succ _ => omega

theorem sparse (k D : Nat) (c : Board) (s : State) (T n : Nat)
    (hn : (coeff k * (2*D))^degree k ≤ n) :
    D * count (Ball c k) (run s T) n ≤ n := by
  by_cases hD : D = 0
  · simp [hD]
  have h := ball_bound k (2*D) (by omega) c (run s T) n
  rw [Nat.mul_assoc] at h
  omega

end LangtonsAnt.Hamming.Scales
