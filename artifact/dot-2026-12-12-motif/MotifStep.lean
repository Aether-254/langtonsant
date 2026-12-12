import MotifTable

/-! Apply the verified transition inequalities along the actual cyclic word. -/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool}

theorem past_take (t : Bool) (P : Nat) (w : Nat → Bool) (i n : Nat) :
    (past t P w i (n+1)).take n = past t P w i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [past, List.take_succ_cons, ih, past]

def tag (t : Bool) (P : Nat) (w : Nat → Bool) (i : Nat) :=
  table.read (past t P w i 13)

theorem tag_step (t : Bool) (h : ConsistentWord P w) (hi : i < P) :
    base (tag t P w i) (tag t P w (nextPhase P i)) (fromBelow t w i) (upward t w i) = true := by
  have he := verify_sound (tail := past t P w (prevPhase P i) 12)
    (table_checked (fromBelow t w i) (upward t w i)) (clean_window t 13 h hi)
    (by simp [past_length])
  unfold tag
  rw [← past_take t P w (nextPhase P i) 13, Trie.read_take _ _ table_height, past_next t 13 h hi]
  exact he

theorem up_slope (t : Bool) (w : Nat → Bool) (i : Nat) :
    slope true t w i = if upward t w i then 1 else -1 := by
  unfold upward slope
  cases t <;> cases outDir w i <;> rfl

theorem up_level (t : Bool) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P) :
    level t w (nextPhase P i) = level t w i + (if upward t w i then 1 else -1) := by
  rw [← up_slope]
  exact level_ray true t h hv hi

def account (t : Bool) (P : Nat) (w : Nat → Bool) (L : Int) (i : Nat) : Int :=
  if level t w i ≤ L then potential (tag t P w i) (L - level t w i).toNat else 0

def income (t : Bool) (w : Nat → Bool) (L : Int) (i : Nat) : Int :=
  if level t w i ≤ L then payment (fromBelow t w i) (upward t w i) (L - level t w i).toNat else 0

theorem toll_eq (t : Bool) (w : Nat → Bool) (L : Int) (i : Nat) :
    (hit (here t w L (upward t w) i) : Int) =
      if level t w i ≤ L then toll (upward t w i) (L - level t w i).toNat else 0 := by
  by_cases he : level t w i = L
  · cases hu : upward t w i <;> simp [hit, here, toll, hu, he]
  · by_cases hl : level t w i ≤ L
    · have hn : (L - level t w i).toNat ≠ 0 := by omega
      simp [hit, here, he, hl, toll, hn]
    · simp [hit, here, he, hl]

theorem account_next (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P) (hl : level t w i ≤ L) :
    account t P w L (nextPhase P i) =
      nextValue (tag t P w (nextPhase P i)) (upward t w i) (L - level t w i).toNat := by
  unfold account nextValue
  rw [up_level t h hv hi]
  cases upward t w i
  · have eq : (L - (level t w i + -1)).toNat = (L - level t w i).toNat + 1 := by omega
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by omega), eq]
  · simp only [ite_true]
    split
    · rename_i he
      have hn : (L - level t w i).toNat ≠ 0 := by omega
      rw [ite_eq_right hn, show (L - (level t w i + 1)).toNat =
        (L - level t w i).toNat - 1 by omega]
    · rw [ite_eq_left (by omega)]

theorem step (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) (hi : i < P) :
    account t P w L i + hit (here t w L (upward t w) i) ≤
      income t w L i + account t P w L (nextPhase P i) := by
  have hb := tag_step t h hi
  rw [toll_eq]
  by_cases hl : level t w i ≤ L
  · rw [account_next t L h hv hi hl, account, income, ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
    exact holds_all hb _
  · rw [account, income, ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, Int.zero_add, Int.zero_add]
    unfold account
    have hs := up_level t h hv hi
    split
    · rename_i hh
      have hu : upward t w i = false := by split at hs <;> first | omega | simp_all
      rw [hu] at hb
      rw [show (L - level t w (nextPhase P i)).toNat = 0 by split at hs <;> omega]
      exact entry _ _ _ hb
    · exact Int.le_refl _

end LangtonsAnt.S120.Motif
