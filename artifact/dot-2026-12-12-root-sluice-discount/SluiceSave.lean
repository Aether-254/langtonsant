import SluiceCollar

/-!
# Exponentially many saved slots

The two collar injections give at least B(k) black-initial
open keys when W=2k, and 2B(k) when W=2k+1, for k>0 and the
two-state ORCHID bridge count B. In particular D(W)<L(W)
at every width W≥2, not merely along a subsequence.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Bridge
open Pigment.Orchid (count)

variable {k W p q : Nat}

theorem binary (d : Bool) (k : Nat) : 2^k≤count d k := by
  induction k generalizing d with
  | zero => rw [(Pigment.Orchid.small d).1,Nat.pow_zero];exact Nat.le_refl _
  | succ k ih =>
    have ht := ih true
    have hf := ih false
    rw [Pigment.Orchid.next_count,Nat.pow_succ]
    omega

theorem power (hW : 2≤W) : 2^((W+1)/2) ≤ (half W true).length := by
  obtain ⟨k,hk,he⟩ : ∃ k, 0<k ∧ (W=2*k ∨ W=2*k+1) := ⟨W/2,by omega,by omega⟩
  rcases he with rfl|rfl
  · rw [show (2*k+1)/2=k by omega]
    exact Nat.le_trans (binary _ _) (even hk)
  rw [show (2*k+1+1)/2=k+1 by omega,Nat.pow_succ,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (binary _ _)) (odd hk)

theorem rate (hW : 2≤W) (hp : p^2*47≤106*q^2) (hv : p≤2*q) :
    61*p^W ≤ 80*q^W*(half W true).length := by
  obtain ⟨k,hk,he⟩ : ∃ k, 0<k ∧ (W=2*k ∨ W=2*k+1) := ⟨W/2,by omega,by omega⟩
  rcases he with rfl|rfl
  · exact Nat.le_trans (Pigment.Orchid.scale hp k) (Nat.mul_le_mul_left _ (even hk))
  rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc]
  calc
    _ ≤ (80*q^(2*k)*count true k)*(2*q) :=
      Nat.mul_le_mul (Pigment.Orchid.scale hp k) hv
    _ = 80*q^(2*k)*q*(2*count true k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (odd hk)

theorem more (hW : 2≤W) : 2≤(half W true).length := by
  have ht := power hW
  have hp : 2^1≤2^((W+1)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans hp ht

theorem growing (hW : 2≤W) :
    61*1501^W ≤ 80*1000^W*(half W true).length :=
  rate hW (by decide) (by decide)

end LangtonsAnt.BlackCountBound.Sluice.Bridge
