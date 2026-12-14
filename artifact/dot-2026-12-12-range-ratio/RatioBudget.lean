import PowerRange

/-!
# Uniform estimates before choosing the dyadic scale
-/

namespace LangtonsAnt.RangePower
open Mouth.Pocket.Ten (rangeSize trace)
open AxialCurrent (HotPath hot_path_of_many_visits)

private theorem log_of_bound {n k : Nat} (h : n ≤ 2^k) : n.log2 ≤ k := by
  by_cases hn : n=0
  · simp [hn]
  have hu := (Nat.le_log2 hn).mp (Nat.le_refl _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans hu h)

private theorem delta {s : State} {n W : Nat} {q : Point}
    (h : HotPath s n 0 q W) (i : Nat) (hi : i ≤ W) :
    ∃ z ∈ sites s n, weight z = weight q+i := by
  induction h generalizing i with
  | @here q hq => exact ⟨q,mem_sites hq,by omega⟩
  | @east q r hq _ ih | @north q r hq _ ih =>
    cases i with
    | zero => exact ⟨q,mem_sites hq,by omega⟩
    | succ i =>
      obtain ⟨z,hz,he⟩ := ih i (by omega)
      exact ⟨z,hz,by simp only [weight,move] at he ⊢;omega⟩

theorem path_cost {s : State} {n W : Nat} {p : Point} (h : HotPath s n 0 p W) :
    W+1 ≤ rangeSize s n := by
  have hs : List.range (W+1) ⊆ (sites s n).map (fun z => (weight z-weight p).toNat) := by
    intro i hi
    obtain ⟨z,hz,he⟩ := delta h i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    exact List.mem_map.mpr ⟨z,hz,by omega⟩
  have hv := List.nodup_range.length_le_of_subset hs
  rw [List.length_range,List.length_map] at hv
  exact hv

theorem coarse_peak (s : State) (n : Nat) (p : Point) :
    visits s n p ≤ 8*3^rangeSize s n - 8 := by
  apply Nat.le_of_not_gt
  intro h
  have hp : HotPath s n 0 p (rangeSize s n) :=
    hot_path_of_many_visits (by unfold visits at h;omega)
  exact Nat.not_succ_le_self _ (path_cost hp)

theorem coarse (s : State) (n : Nat) : n.log2 ≤ 4 * rangeSize s n := by
  let T := rangeSize s n
  have hn : n ≤ T * (8*3^T - 8) := total_visits (coarse_peak s n)
  apply log_of_bound
  change n ≤ 2^(4*T)
  by_cases ht : T<3
  · have hx : T=0 ∨ T=1 ∨ T=2 := by omega
    rcases hx with h|h|h <;> rw [h] at hn ⊢ <;> omega
  calc
    _ ≤ _ := hn
    _ ≤ T * (8*3^T) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ 2^T * (2^3 * (2^2)^T) :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide) _))
    _ = 2^(T+(3+2*T)) := by rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add]
    _ ≤ 2^(4*T) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem prefactor {S W : Nat} (hs : 0 < S) (hw : S ≤ W) (T : Nat) :
    T ≤ 2^(W + T/S) := by
  have hu := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (T/S)) hs
  have he := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=S)))
    (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.mul_comm] at hu
  rw [Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_lt hu) (Nat.mul_le_mul he Nat.lt_two_pow_self)

private theorem base_cost {S W : Nat} (hw : S ≤ W) (hw' : 2 ≤ W) :
    base S W ≤ 2^(7*W) := by
  have ha : 64*S ≤ 2^(6*W) := by
    calc
      _ ≤ 2^6*2^S := Nat.mul_le_mul_left 64 (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(6+S) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^(6*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 8*3^W ≤ 2^(6*W) := by
    calc
      _ ≤ 2^3*(2^2)^W := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide) _)
      _ = 2^(3+2*W) := by rw [← Nat.pow_mul,← Nat.pow_add]
      _ ≤ 2^(6*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := Nat.pow_le_pow_right (n:=2) (i:=6*W+1) (j:=7*W) (by decide) (by omega)
  rw [Nat.pow_succ] at hc
  unfold base
  omega

private theorem rate {S b : Nat} (hs : 0 < S) (hb : b ≤ 3*S) (hscale : 16*S ≤ 2^b)
    (T : Nat) :
    T * peak S S T ≤ 2^(32*(S*2^S) + T/S + b*(8*2^S*(3*T/(S*2^S))) + 2*(2*T/S)) := by
  let D := 2^S
  let W := S*D
  have hw : S ≤ W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have hw' : 2 ≤ W := Nat.le_trans (show 2^1 ≤ 2^S from
    Nat.pow_le_pow_right (by decide) hs) (Nat.le_mul_of_pos_left D hs)
  have he : b*(8*D) ≤ 24*W := by
    have hu := Nat.mul_le_mul_right D hb
    rw [Nat.mul_assoc] at hu
    rw [Nat.mul_left_comm b 8]
    unfold W
    omega
  let K := 3*T/W
  calc
    _ ≤ 2^(W+T/S) * (2^(7*W) * (2^b)^(8*D*(K+1)) * (2^2)^(2*T/S)) :=
      Nat.mul_le_mul (prefactor hs hw T)
        (Nat.mul_le_mul (Nat.mul_le_mul (base_cost hw hw') (Nat.pow_le_pow_left hscale _))
          (Nat.le_refl _))
    _ = 2^((W+T/S) + ((7*W + b*(8*D*(K+1))) + 2*(2*T/S))) := by
      rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    _ ≤ 2^(32*W+T/S+b*(8*D*K)+2*(2*T/S)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_succ (8*D),Nat.mul_add b]
      omega

theorem log_budget (s : State) (n : Nat) {S b : Nat}
    (hs : 0 < S) (hb : b ≤ 3*S) (hscale : 16*S ≤ 2^b) :
    S*n.log2 ≤ 32*S*S*2^S + (5+24*b)*rangeSize s n := by
  let T := rangeSize s n
  let D := 2^S
  let K := 3*T/(S*D)
  have hu : n.log2 ≤ 32*(S*D) + T/S + b*(8*D*K) + 2*(2*T/S) :=
    log_of_bound (Nat.le_trans (duration s n hs hs) (rate hs hb hscale T))
  have hk : S*(b*(8*D*K)) ≤ 24*b*T := by
    have hi : S*D*K ≤ 3*T := Nat.mul_div_le _ _
    calc
      _ = 8*b*(S*D*K) := by ac_rfl
      _ ≤ 8*b*(3*T) := Nat.mul_le_mul_left _ hi
      _ = 24*b*T := by rw [show (24:Nat)=8*3 by decide];ac_rfl
  have hl := Nat.mul_div_le T S
  have hm := Nat.mul_div_le (2*T) S
  apply Nat.le_trans (Nat.mul_le_mul_left S hu)
  change _ ≤ 32*S*S*D + (5+24*b)*T
  rw [Nat.mul_add,Nat.mul_add S,Nat.mul_add S,Nat.mul_left_comm S 2,
    Nat.add_mul 5, show S*(32*(S*D))=32*S*S*D by ac_rfl]
  omega

end LangtonsAnt.RangePower
