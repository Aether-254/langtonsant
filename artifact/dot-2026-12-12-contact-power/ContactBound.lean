import ContactIndex

/-!
# Uniform rates from discovery clocks

The j+1-st discovery, counted from zero, has budget B^degree(j).
At a regular hit only k−3 such discoveries must be specified. If a
budget fails, persistent errors reduce the radius from k to j on
the remainder of the aligned block, starting at the first such hit.
-/
namespace LangtonsAnt.Hamming.Contact

def coeff : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 1027
  | 3 => 149184
  | k+4 => max (units (k+4)+(k+4)) (2*(k+4)*coeff (k+3))

theorem coeff_step {k : Nat} (hk : 4 ≤ k) :
    units k+k ≤ coeff k ∧ 2*k*coeff (k-1) ≤ coeff k := by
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

private def Rare (c : Board) (k B j : Nat) := Delayed c k j (B^degree j)

private def Bound (k : Nat) :=
  ∀ D : Nat, 0 < D → ∀ (c : Board) (s : State) (n : Nat),
    D * count (Ball c k) s n ≤ n + (coeff k * D)^degree k

private theorem rare_count {k D j : Nat} (hk : 4 ≤ k) (hD : 0 < D)
    (hj : j < k) (ih : Bound j) (c : Board) (s : State) (n : Nat) :
    (k*D) * count (Rare c k (coeff k * D) j) s n ≤
      n + (k*D) * (coeff k * D)^(degree k-1) := by
  let L := (coeff k * D)^degree j
  have hB := Nat.mul_pos (coeff_pos k) hD
  have hL : 0 < L := Nat.pow_pos hB
  have hm : coeff j * (2*(k*D)) ≤ coeff k * D := by
    have h := Nat.mul_le_mul_right (2*(k*D)) (coeff_mono (show j ≤ k-1 by omega))
    refine Nat.le_trans h (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right D (coeff_step hk).2))
    ac_rfl
  have hs (u : State) : (k*D) * count (Rare c k (coeff k * D) j) u L ≤ L := by
    obtain ⟨b,hb⟩ := delayed_block c (Nat.le_of_lt hj) L u
    have he : count (Rare c k (coeff k * D) j) u L ≤ count (Ball b j) u L := hb
    have hit := ih (2*(k*D)) (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hD)) b u L
    have hp : (coeff j * (2*(k*D)))^degree j ≤ L := Nat.pow_le_pow_left hm _
    rw [Nat.mul_assoc] at hit
    have := Nat.mul_le_mul_left (k*D) he
    omega
  have ht := every_block hL hs s n
  have hu : L ≤ (coeff k * D)^(degree k-1) :=
    Nat.pow_le_pow_right hB (degree_cap hj hk)
  exact Nat.le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)

private theorem large {k : Nat} (hk : 4 ≤ k) (ih : ∀ j < k, Bound j) : Bound k := by
  intro D hD c s n
  let B := coeff k * D
  let d := degree k-1
  have hr : D * count (Slow c k B) s n ≤ n + (k*D)*B^d := by
    have h := Scales.count_union_scaled (List.range k) (Rare c k B) (s := s) (n := n)
      (fun j hj => rare_count hk hD (List.mem_range.mp hj) (ih j (List.mem_range.mp hj)) c s n)
    rw [List.length_range,Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hl := Nat.mul_le_mul_left D (regular_count c hk B s n)
  have hm : D * (units k * B^d) + (k*D)*B^d ≤ (coeff k * D)^degree k := by
    rw [← Nat.mul_assoc D,Nat.mul_comm D (units k),← Nat.add_mul,← Nat.add_mul]
    refine Nat.le_trans (Nat.mul_le_mul_right (B^d) (Nat.mul_le_mul_right D (coeff_step hk).1))
      (Nat.le_of_eq ?_)
    change B*B^d = B^degree k
    rw [Nat.mul_comm B,← Nat.pow_succ,show d.succ=degree k by have := degree_pos k;omega]
  have ht := Nat.mul_le_mul_left D (count_cases (Q := Regular c k B) (R := Slow c k B)
    (s := s) (n := n) (fun _ _ h => classify hk h B))
  rw [Nat.mul_add] at ht
  change D * count (Regular c k B) s n ≤ D * (units k * B^d) at hl
  omega

theorem small_degree {k : Nat} (h : k < 4) : degree k = 1 := by
  have := degree_pos k
  have hh := degree_mono (show k ≤ 3 by omega)
  rw [show degree 3 = 1 by rfl] at hh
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
    rw [small_degree (by omega : k < 4),Nat.pow_one,Nat.mul_comm (coeff k)]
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

end LangtonsAnt.Hamming.Contact
