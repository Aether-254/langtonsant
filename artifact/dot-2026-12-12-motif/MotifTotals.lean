import MotifStep

/-! Elementary signed finite sums and cancellation around a cyclic seam. -/

namespace LangtonsAnt.S120.Motif
open Incidence DiagonalMultipleLanes TwoCellDiagonal

variable {P i j m : Nat} {w : Nat → Bool}

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_add (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, total, ih]; omega

theorem total_sub (n : Nat) (f g : Nat → Int) :
    total n (fun i => f i - g i) = total n f - total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, total, ih]; omega

theorem total_mul (n : Nat) (a : Int) (f : Nat → Int) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, total, ih, Int.mul_add]

theorem total_nat (n : Nat) (f : Nat → Nat) :
    total n (fun i => (f i : Int)) = tot n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, tot_succ]; omega

theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih]; rfl

theorem total_eq {f g : Nat → Int} (he : ∀ i, i < P → f i = g i) : total P f = total P g := by
  induction P with
  | zero => rfl
  | succ n ih =>
    rw [total, total, he n (by omega), ih (fun i hi => he i (by omega))]

theorem total_le {f g : Nat → Int} (he : ∀ i, i < P → f i ≤ g i) : total P f ≤ total P g := by
  induction P with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [total, total]
    exact Int.add_le_add (ih (fun i hi => he i (by omega))) (he n (by omega))

theorem total_swap (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => exact (total_zero m).symm
  | succ n ih =>
    rw [total, ih]
    simp only [total, total_add]

theorem total_next (P : Nat) (f : Nat → Int) :
    total P (fun i => f (nextPhase P i)) = total P f := by
  cases P with
  | zero => rfl
  | succ n =>
    have hs (k : Nat) : total k (fun i => f (i+1)) + f 0 = total (k+1) f := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [total, total]
        omega
    have he : total n (fun i => f (nextPhase (n+1) i)) =
        total n (fun i => f (i+1)) := by
      apply total_eq
      intro i hi
      rw [nextPhase_eq_ite (by omega), ite_eq_left (by omega)]
    rw [total, he, nextPhase_eq_ite (by omega), ite_eq_right (by omega)]
    exact hs n

theorem total_single (n j : Nat) (v : Int) :
    total n (fun k => if j = k then v else 0) = if j < n then v else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    split <;> split <;> split <;> omega

/-- Inward traffic at the chosen level is entirely financed by the
weighted excess of turning phases over straight phases through it. -/
theorem financed (t : Bool) (L : Int) (h : ConsistentWord P w)
    (hv : layer (wordDrift P w) = 0) :
    (flow t P w (orient t L) : Int) ≤ total P (income t w L) := by
  have hb := total_le (P := P)
    (f := fun i => account t P w L i + hit (here t w L (upward t w) i))
    (g := fun i => income t w L i + account t P w L (nextPhase P i))
    (fun _ hi => step t L h hv hi)
  rw [total_add, total_add, total_nat, total_next, here_upward, ← counted_tot] at hb
  unfold flow
  omega

end LangtonsAnt.S120.Motif
