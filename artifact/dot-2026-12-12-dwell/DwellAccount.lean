import DwellHistory

/-!
# Signed traffic accounting with nonperiodic endpoints

Increasing projected level means moving inward from the chosen side.
Endpoint accounts remain explicit; in particular we do not identify
the start state with the end state, even for a path that returns.
-/

namespace LangtonsAnt.S120.Dwell
open Incidence

def z (t : Bool) (s : State) := orient t (weight s.pos)

theorem up_level (t : Bool) (s : State) :
    z t (step s) = z t s + (if up t s then 1 else -1) := by
  have he : (step s).pos = move s.pos (step s).dir := rfl
  unfold z up
  rw [he]
  cases t <;> cases (step s).dir <;>
    simp [Motif.sign, orient, layerDelta, move, weight] <;> omega

def account (t : Bool) (L : Int) (s : State) : Int :=
  if z t s ≤ L then Motif.potential (tag t s) (L - z t s).toNat else 0

def income (t : Bool) (L : Int) (s : State) : Int :=
  if z t s ≤ L then Motif.payment (Motif.sign t s.dir) (up t s) (L - z t s).toNat else 0

def cross (t : Bool) (L : Int) (s : State) : Int :=
  if z t s = L ∧ up t s then 1 else 0

theorem cross_eq (t : Bool) (L : Int) (s : State) :
    cross t L s = if z t s ≤ L then Motif.toll (up t s) (L - z t s).toNat else 0 := by
  by_cases he : z t s = L
  · cases hu : up t s <;> simp [cross, Motif.toll, hu, he]
  · by_cases hl : z t s ≤ L
    · have hn : (L - z t s).toNat ≠ 0 := by omega
      simp [cross, he, hl, Motif.toll, hn]
    · simp [cross, he, hl]

theorem account_next (t : Bool) (L : Int) (s : State) (hl : z t s ≤ L) :
    account t L (step s) =
      Motif.nextValue (tag t (step s)) (up t s) (L - z t s).toNat := by
  unfold account Motif.nextValue
  rw [up_level]
  cases up t s
  · have eq : (L - (z t s + -1)).toNat = (L - z t s).toNat + 1 := by omega
    simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_left (by omega), eq]
  · simp only [ite_true]
    split
    · rename_i he
      have hn : (L - z t s).toNat ≠ 0 := by omega
      rw [ite_eq_right hn, show (L - (z t s + 1)).toNat = (L - z t s).toNat - 1 by omega]
    · rw [ite_eq_left (by omega)]

theorem account_step (t : Bool) (L : Int) (s : State) :
    account t L s + cross t L s ≤ income t L s + account t L (step s) := by
  have hb := tag_step t s
  rw [cross_eq]
  by_cases hl : z t s ≤ L
  · rw [account_next t L s hl, account, income, ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
    exact Motif.holds_all hb _
  · rw [account, income, ite_eq_right hl, ite_eq_right hl, ite_eq_right hl, Int.zero_add, Int.zero_add]
    unfold account
    have hs := up_level t s
    split
    · rename_i hh
      have hu : up t s = false := by split at hs <;> first | omega | simp_all
      rw [hu] at hb
      rw [show (L - z t (step s)).toNat = 0 by split at hs <;> omega]
      exact Motif.entry _ _ _ hb
    · exact Int.le_refl _

def traffic (t : Bool) (L : Int) (s : State) (N : Nat) : Int :=
  Motif.total N (fun i => cross t L (run s i))

theorem financed (t : Bool) (L : Int) (s : State) (N : Nat) :
    account t L s + traffic t L s N ≤
      Motif.total N (fun i => income t L (run s i)) + account t L (run s N) := by
  unfold traffic
  induction N with
  | zero => simp [Motif.total]
  | succ N ih =>
    have h := account_step t L (run s N)
    rw [Motif.total, Motif.total, run_succ]
    omega

end LangtonsAnt.S120.Dwell
