import LatchCode

/-!
# Uniform sublinear rate from a certified radius

The induction weights each lag j by d(j). At regular hits one clock
per discrepancy is enough until only A.radius remain. At other hits
the persistent errors of the first such state lower the radius over
the rest of the corresponding observation block.
-/
namespace LangtonsAnt.Hamming.Latch
open Contact

def coeff (A : Base) : Nat → Nat
  | 0 => A.cap
  | k+1 => if k < A.radius then A.cap else
    max (units A (k+1)+(k+1)) (2*(k+1)*coeff A k)

theorem coeff_small (A : Base) {k : Nat} (h : k ≤ A.radius) : coeff A k = A.cap := by
  cases k with
  | zero => rfl
  | succ k => rw [coeff,ite_eq_left (by omega)]

theorem coeff_step (A : Base) {k : Nat} (hk : A.radius < k) :
    units A k+k ≤ coeff A k ∧ 2*k*coeff A (k-1) ≤ coeff A k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  rw [coeff,ite_eq_right (by omega)]
  exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩

theorem coeff_next (A : Base) (k : Nat) : coeff A k ≤ coeff A (k+1) := by
  by_cases hk : A.radius < k+1
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) (coeff_step A hk).2
  rw [coeff_small A (show k ≤ A.radius by omega),coeff_small A (by omega : k+1 ≤ A.radius)]
  exact Nat.le_refl _

theorem coeff_mono (A : Base) {i j : Nat} (h : i ≤ j) : coeff A i ≤ coeff A j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (coeff_next _ _)

theorem coeff_pos (A : Base) (k : Nat) : 0 < coeff A k :=
  Nat.lt_of_lt_of_le A.positive (coeff_mono A (Nat.zero_le k))

private def Rare (A : Base) (c : Board) (k B j : Nat) := Delayed c k j (B^degree A.radius j)

private def Bound (A : Base) (k : Nat) :=
  ∀ D : Nat, 0 < D → ∀ (c : Board) (s : State) (n : Nat),
    D * count (Ball c k) s n ≤ n + (coeff A k * D)^degree A.radius k

private theorem rare_count (A : Base) {k D j : Nat} (hk : A.radius < k) (hD : 0 < D)
    (hj : j < k) (ih : Bound A j) (c : Board) (s : State) (n : Nat) :
    (k*D) * count (Rare A c k (coeff A k * D) j) s n ≤
      n + (k*D) * (coeff A k * D)^(degree A.radius k-1) := by
  let L := (coeff A k * D)^degree A.radius j
  have hB := Nat.mul_pos (coeff_pos A k) hD
  have hL : 0 < L := Nat.pow_pos hB
  have hm : coeff A j * (2*(k*D)) ≤ coeff A k * D := by
    have h := Nat.mul_le_mul_right (2*(k*D)) (coeff_mono A (show j ≤ k-1 by omega))
    refine Nat.le_trans h (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right D (coeff_step A hk).2))
    ac_rfl
  have hs (u : State) : (k*D) * count (Rare A c k (coeff A k * D) j) u L ≤ L := by
    obtain ⟨b,hb⟩ := delayed_block c (Nat.le_of_lt hj) L u
    have he : count (Rare A c k (coeff A k * D) j) u L ≤ count (Ball b j) u L := hb
    have hit := ih (2*(k*D)) (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) hD)) b u L
    have hp : (coeff A j * (2*(k*D)))^degree A.radius j ≤ L := Nat.pow_le_pow_left hm _
    rw [Nat.mul_assoc] at hit
    have := Nat.mul_le_mul_left (k*D) he
    omega
  have ht := every_block hL hs s n
  have hu : L ≤ (coeff A k * D)^(degree A.radius k-1) :=
    Nat.pow_le_pow_right hB (degree_cap hj hk)
  exact Nat.le_trans ht (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _)

private theorem large (A : Base) {k : Nat} (hk : A.radius < k) (ih : ∀ j < k, Bound A j) : Bound A k := by
  intro D hD c s n
  let B := coeff A k * D
  let d := degree A.radius k-1
  have hr : D * count (Slow A c k B) s n ≤ n + (k*D)*B^d := by
    have h := Scales.count_union_scaled (List.range k) (Rare A c k B) (s := s) (n := n)
      (fun j hj => rare_count A hk hD (List.mem_range.mp hj) (ih j (List.mem_range.mp hj)) c s n)
    rw [List.length_range,Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by omega)
  have hl := Nat.mul_le_mul_left D (regular_count A c hk B s n)
  have hm : D * (units A k * B^d) + (k*D)*B^d ≤ (coeff A k * D)^degree A.radius k := by
    rw [← Nat.mul_assoc D,Nat.mul_comm D (units A k),← Nat.add_mul,← Nat.add_mul]
    refine Nat.le_trans (Nat.mul_le_mul_right (B^d) (Nat.mul_le_mul_right D (coeff_step A hk).1))
      (Nat.le_of_eq ?_)
    change B*B^d = B^degree A.radius k
    rw [Nat.mul_comm B,← Nat.pow_succ,show d.succ=degree A.radius k by have := degree_pos A.radius k;omega]
  have ht := Nat.mul_le_mul_left D (count_cases (Q := Regular A c k B) (R := Slow A c k B)
    (s := s) (n := n) (fun _ _ h => classify A hk h B))
  rw [Nat.mul_add] at ht
  change D * count (Regular A c k B) s n ≤ D * (units A k * B^d) at hl
  omega

theorem ball_bound (A : Base) (k D : Nat) (hD : 0 < D) (c : Board) (s : State) (n : Nat) :
    D * count (Ball c k) s n ≤ n + (coeff A k * D)^degree A.radius k := by
  suffices h : Bound A k from h D hD c s n
  clear D hD c s n
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : A.radius < k
    · exact large A hk ih
    have hm : k ≤ A.radius := by omega
    intro D _ c s n
    rw [degree_small hm,coeff_small A hm,Nat.pow_one,Nat.mul_comm A.cap]
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    refine Nat.le_trans (Scales.count_mono ?_) (A.bound c s n)
    rintro _ _ ⟨xs,hl,he⟩
    exact ⟨xs,Nat.le_trans hl hm,he⟩

theorem sparse (A : Base) (k D : Nat) (c : Board) (s : State) (T n : Nat)
    (hn : (coeff A k * (2*D))^degree A.radius k ≤ n) :
    D * count (Ball c k) (run s T) n ≤ n := by
  by_cases hD : D = 0
  · simp [hD]
  have h := ball_bound A k (2*D) (by omega) c (run s T) n
  rw [Nat.mul_assoc] at h
  omega

end LangtonsAnt.Hamming.Latch
