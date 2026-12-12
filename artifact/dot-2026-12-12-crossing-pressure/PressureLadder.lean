import PressureTraffic

/-!
# Comparing a cut to all higher cuts

A completed crossing pair at a farther cut costs at most five.
Use the row prices only in the intervening slab; any complex behavior
farther away is accounted for by crossings, not by elapsed time.
-/

namespace LangtonsAnt.Mouth

open StripFour (traffic)
open StripFive (Slot fee charge charge_length)
open StripFive.Leak (tape above debit inside above_split row_charge)

noncomputable section
open scoped Classical

variable {X Y Z : Int} {s : State} {n m K : Nat}

theorem above_mono (X : Int) (s : State) (n : Nat) (h : Y≤Z) :
    above X Z s n ≤ above X Y s n := by
  unfold above
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (step s)
    rw [debit,debit]
    split <;> split <;> simp only [decide_eq_true_eq,inside] at * <;> omega

private theorem above_tail (X : Int) (s : State) (n : Nat) (h : Y≤Z) :
    above X Y (step s) n + above X Z s (n+1) ≤
      above X Y s (n+1) + above X Z (step s) n := by
  unfold above
  rw [debit,debit]
  split <;> split <;> simp only [decide_eq_true_eq,inside] at * <;> omega

private theorem upper_fee (l : List Slot) : 2*charge l ≤ 5*l.length := by
  induction l using charge.induct with
  | case1 a b l ih =>
    have hf : fee a b ≤ 5 := by cases a <;> cases b <;> decide
    rw [charge,List.length_cons,List.length_cons]
    omega
  | case2 l h =>
    cases l with
    | nil => simp [charge]
    | cons a l =>
      cases l with
      | nil => simp [charge]
      | cons b l => exact False.elim (h a b l rfl)

theorem ladder (X : Int) (m n : Nat) (hy : s.pos.2<Y) :
    charge (tape X Y s n) + 11*above X (Y+m) s n ≤
      charge (tape X (Y+m) s n) + 6*m + 11*above X Y s n := by
  induction m generalizing Y with
  | zero => simp
  | succ m ih =>
    have hi := ih (Y:=Y+1) (by omega)
    have hr := row_charge X n hy
    rw [show Y+↑(m+1)=Y+1+(m:Int) by omega,above_split X Y]
    omega

private theorem first_compare (X : Int) (m n : Nat) (hy : s.pos.2<Y) :
    crossings Y s n + 22*above X (Y+m) s n ≤
      5*crossings (Y+m) s n + 12*m + 1 + 22*above X Y s n := by
  rw [length_eq X,length_eq X]
  have := charge_length (tape X Y s n)
  have := upper_fee (tape X (Y+m) s n)
  have := ladder X m n hy
  omega

theorem comparison (X Y : Int) (m : Nat) (s : State) (n : Nat) :
    crossings Y s n + 22*above X (Y+m) s n ≤
      5*crossings (Y+m) s n + 12*m + 2 + 22*above X Y s n := by
  induction n generalizing s with
  | zero =>
    have hc (y : Int) : crossings y s 0=0 := rfl
    have ha (y : Int) : above X y s 0=0 := rfl
    rw [hc,hc,ha,ha]
    omega
  | succ n ih =>
    by_cases h₀ : s.pos.2<Y
    · have := first_compare X m (n+1) h₀
      omega
    have hm := above_tail (Y:=Y) (Z:=Y+m) X s n (by omega)
    rw [crossings_step,crossings_step]
    by_cases h₁ : (step s).pos.2<Y
    · have := first_compare X m n h₁
      have hd : delta Y s≤1 := by unfold delta; split <;> omega
      omega
    have hd : delta Y s=0 := by
      unfold delta
      split <;> simp only [StripFour.cross] at * <;> omega
    have := ih (step s)
    omega

private theorem sum_compare (hk : above X Y s n ≤ above X (Y+m) s n + K) :
    m * crossings Y s n ≤ 5 * traffic 0 Y s n m + 6*(m*(m+1)) + 2*m + 22*(m*K) := by
  induction m with
  | zero => simp [traffic]
  | succ m ih =>
    have hm := above_mono (Y:=Y+m) (Z:=Y+↑(m+1)) X s n (by omega)
    have hi := ih (by omega)
    have he := comparison X Y (m+1) s n
    rw [show Y+↑(m+1)=Y+m+1 by omega] at he hk
    rw [traffic]
    unfold crossings at *
    simp only [Nat.succ_mul,Nat.mul_succ] at hi ⊢
    omega

/-- The height m is freely chosen. The error K need only cover
queries outside the core within rows Y through Y+m−1. -/
theorem averaged (hk : above X Y s n ≤ above X (Y+m) s n + K) :
    (2*m+5) * crossings Y s n ≤ 12*(m*m) + 16*m + 44*(m*K) + 5*(upper Y s n+1) := by
  have := sum_compare hk
  rw [Nat.mul_succ] at this
  have := vertical_balance Y m s n
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end
end LangtonsAnt.Mouth
