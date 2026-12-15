import SluiceReflect

/-!
# The forbidden initial keys of a quiet chain

Reversal maps its final W-key to a starting key. If the latter
is known to force an event, so must the forward transition.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay
open Pigment.Ledger (First)

variable {s : State} {W j t : Nat}

theorem reversed_miss (s : State) (hW : 0<W) (j : Nat) :
    cacheMissBit (backwards s (j+W)) W W=true ↔ cacheEviction s W (j+W)≠[] := by
  have hm := missed (backwards s (j+W)) W 0
  rw [Nat.zero_add,run_zero] at hm
  rw [hm,evicted s hW,tint s (by omega : W≤j+W),Nat.add_sub_cancel]
  unfold Exposed
  rw [Bool.not_eq_true']
  apply and_congr_right
  intro _
  constructor
  · intro h k hk hu he
    have ht := h (j+W-k) (by omega)
    rw [pose s (by omega : j+W-k≤j+W),pose s (by omega : W≤j+W),
      Nat.add_sub_cancel,Nat.sub_sub_self hu] at ht
    exact ht he
  · intro h i hi he
    rw [pose s (by omega : i≤j+W),pose s (by omega : W≤j+W),Nat.add_sub_cancel] at he
    exact h _ (by omega) (by omega) he

theorem reversed_eviction (s : State) (hW : 0<W) (j : Nat) :
    cacheEviction (backwards s (j+W)) W W≠[] ↔ cacheMissBit s W (j+W)=true := by
  have he := evicted (backwards s (j+W)) hW 0
  rw [Nat.zero_add] at he
  rw [he,missed]
  unfold Exposed
  rw [tint s (Nat.zero_le _),Nat.sub_zero,Bool.not_eq_false',Nat.zero_add]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi hh
    have ht := h (W-i) (by omega) (by omega)
    rw [pose s (by omega : W-i≤j+W),pose s (Nat.zero_le _),Nat.sub_zero,
      show j+W-(W-i)=j+i by omega] at ht
    rw [←run_add,←run_add] at hh
    exact ht hh
  · intro h k hk hu hh
    have ht := h (W-k) (by omega)
    rw [←run_add,←run_add] at ht
    rw [pose s (by omega : k≤j+W),pose s (Nat.zero_le _),Nat.sub_zero,
      show j+W-k=j+(W-k) by omega] at hh
    exact ht hh

theorem before (hW : 0<W) (ht : W≤t)
    (h : reverseBits (readSuffix s W (t+1))∈holes W) :
    cacheMissBit s W t=true ∨ cacheEviction s W t≠[] := by
  rw [←key s ht] at h
  have h₁ := reversed_miss s hW (t-W)
  have h₂ := reversed_eviction s hW (t-W)
  rw [Nat.sub_add_cancel ht] at h₁ h₂
  rcases triggers hW (Nat.le_refl _) h with he|he
  · exact Or.inr (h₁.mp he)
  · exact Or.inl (h₂.mp he)

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
