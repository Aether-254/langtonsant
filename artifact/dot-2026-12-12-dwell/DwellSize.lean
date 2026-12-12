import DwellAccount

/-! Size control on the potentials and the all-layer weight sum. -/

namespace LangtonsAnt.S120.Dwell
open Incidence

theorem weight_step (k : Nat) : Motif.weight k ≤ Motif.weight (k+1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 => decide +kernel
    | n+5 =>
      have ha : Motif.weight (n+3) ≤ Motif.weight (n+4) := ih (n+3) (by omega)
      have hb := ih n (by omega)
      have he : Motif.weight (n+6) = 3 * Motif.weight (n+4) + 2 * Motif.weight (n+1) :=
        Motif.weight.eq_6 (n+1)
      change Motif.weight (n+5) ≤ Motif.weight (n+6)
      rw [he, Motif.weight.eq_6]
      omega

theorem weight_mono {i j : Nat} (h : i ≤ j) : Motif.weight i ≤ Motif.weight j := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases hj : i ≤ j
    · exact Nat.le_trans (ih hj) (weight_step j)
    · simp [show i = j+1 by omega]

set_option maxRecDepth 4096 in
theorem potential_check : (List.range 25).all (fun s =>
    (List.range 7).all (fun d =>
      decide (1 - 3 * (Motif.weight d : Int) ≤ Motif.potential s d ∧
        Motif.potential s d ≤ 3 * (Motif.weight d : Int) - 1))) = true := by
  decide +kernel

theorem potential_bound (s d : Nat) :
    1 - 3 * (Motif.weight d : Int) ≤ Motif.potential s d ∧
    Motif.potential s d ≤ 3 * (Motif.weight d : Int) - 1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd : d < 7
    · by_cases hs : s < 25
      · exact of_decide_eq_true (List.all_eq_true.mp
          (List.all_eq_true.mp potential_check s (List.mem_range.mpr hs)) d (List.mem_range.mpr hd))
      obtain ⟨n, rfl⟩ : ∃ n, s = n + 25 := ⟨s-25, by omega⟩
      have hz : Motif.potential (n+25) d = 0 := by
        match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
        | k+7 => omega
      have hm : 1 ≤ Motif.weight d := weight_mono (Nat.zero_le d)
      omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 7 := ⟨d-7, by omega⟩
    have ha := ih (k+5) (by omega)
    have hb := ih (k+2) (by omega)
    have hw : Motif.weight (k+7) = 3 * Motif.weight (k+5) + 2 * Motif.weight (k+2) :=
      Motif.weight.eq_6 (k+2)
    rw [hw, Motif.potential.eq_8]
    omega

theorem account_bound (t : Bool) (B : Int) (s : State) (k : Nat) (hb : B ≤ z t s) :
    1 - 3 * (Motif.weight k : Int) ≤ account t (B+k) s ∧
    account t (B+k) s ≤ 3 * (Motif.weight k : Int) - 1 := by
  unfold account
  split
  · have hm := weight_mono (i := (B + k - z t s).toNat) (j := k) (by omega)
    have ha := potential_bound (tag t s) (B + k - z t s).toNat
    omega
  · have hm : 1 ≤ Motif.weight k := weight_mono (Nat.zero_le k)
    omega

def allWeights (k : Nat) : Nat := tot (k+1) (fun j => Motif.weight (k-j))

theorem allWeights_le (k : Nat) : allWeights k ≤ 2 * Motif.envelope k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 => decide +kernel
    | n+2 =>
      have he := ih n (by omega)
      have hw : Motif.weight (n+1) ≤ Motif.weight (n+2) := weight_step (n+1)
      rw [Motif.envelope_step]
      change tot (n+1+2) _ ≤ _
      rw [Motif.tot_skip_two]
      simp only [Nat.sub_zero, Nat.add_sub_add_right, show n+2-1 = n+1 by omega]
      unfold allWeights at he
      omega

theorem weight_le (k : Nat) : Motif.weight k ≤ Motif.envelope k := by
  match k with
  | 0 | 1 => decide +kernel
  | n+2 => rw [Motif.envelope_step]; omega

end LangtonsAnt.S120.Dwell
