import CalyxCut
import OrchidDictionary

/-!
# Removing the fixed multiplicative loss from the unrestricted lower bound

A bound at length n propagates *upward as an upper bound* to
multiples of n. Thus if it were smaller than the desired rate at
even a single length, it would contradict the bridge lower bound at
a sufficiently large multiple.
-/
namespace LangtonsAnt.Pigment.Calyx
set_option maxHeartbeats 1000000
variable {p q : Nat}

theorem balanced (k : Nat) : 61*106^k≤80*47^k*L (2*k) := by
  have a : (Orchid.freshWords (2*k) k).Nodup := (Prism.unique _).filter _
  have b : Orchid.freshWords (2*k) k ⊆ Prism.tree (2*k) :=
    fun _ h => (Orchid.belongs.mp h).1
  exact Nat.le_trans (Orchid.even_lower _) (Nat.mul_le_mul_left _ (a.length_le_of_subset b))

theorem lower (n : Nat) : 106^n≤47^n*(L n)^2 := by
  apply remove_factor (c:=80)
  intro m
  have h : L (2*(n*m))≤((L n)^2)^m := by
    rw [show 2*(n*m)=n*(2*m) by ac_rfl,←Nat.pow_mul]
    exact iterate n _
  calc
    _ = 106^(n*m) := (Nat.pow_mul ..).symm
    _ ≤ 61*106^(n*m) := by omega
    _ ≤ 80*47^(n*m)*L (2*(n*m)) := balanced _
    _ ≤ 80*47^(n*m)*((L n)^2)^m := Nat.mul_le_mul_left _ h
    _ = _ := by rw [Nat.mul_pow,Nat.pow_mul 47 n m,Nat.mul_assoc]

theorem not_above (h : p^2*47≤106*q^2) : ¬Above p q := by
  apply lower_iff.mpr
  intro n
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=n) (by decide : 0<47))
  calc
    _ = (p^2*47)^n := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm n,Nat.mul_comm]
    _ ≤ (106*q^2)^n := Nat.pow_le_pow_left h _
    _ = 106^n*(q^2)^n := Nat.mul_pow ..
    _ ≤ (47^n*(L n)^2)*(q^2)^n := Nat.mul_le_mul_right _ (lower n)
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm n];ac_rfl

theorem growth (n : Nat) :
    1501^n≤1000^n*L n ∧ 10^n*L n≤14*17^n :=
  ⟨lower_iff.mp (not_above (by decide)) n,exponential n⟩

#print axioms balanced
#print axioms lower
#print axioms not_above
#print axioms growth
end LangtonsAnt.Pigment.Calyx
