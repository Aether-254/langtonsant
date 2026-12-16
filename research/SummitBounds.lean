import ArcPrice
import CovePrice
import LinearWordTube

namespace LangtonsAnt.Oblique.Summit
open Tilt

/-- The leading penalty differs in the two orientations. -/
def Price (a b W : Nat) : Prop :=
  16*min a b + (if a<b then 2 else 1)*delta a b ≤
    W + Nat.gcd (2*min a b) (delta a b)

variable {s : State} {a b T W : Nat} {B : Int}

theorem price (hi : Arc.Valid) (lo : Cove.Valid) (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    Price a b W := by
  unfold Price delta
  by_cases he : a < b
  · rw [ite_eq_left he,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    exact Arc.price hi h ha he hf
  · rw [ite_eq_right he,Nat.min_eq_right (by omega),Nat.max_eq_left (by omega),Nat.one_mul]
    exact Cove.price lo h hb (by omega) hf

theorem Price.rise (hp : Price a b W) (h : a < b) : 16*a + (b-a) ≤ W := by
  unfold Price delta at hp
  rw [ite_eq_left h,Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)] at hp
  have := Nat.gcd_le_right (2*a) (show 0 < b-a by omega)
  omega

theorem Price.slope (hp : Price a b W) (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) :
    16*min a b ≤ W ∧ delta a b ≤ W-14*min a b := by
  have hg := Nat.gcd_le_right (2*min a b) (show 0 < delta a b by unfold delta; omega)
  have hh := Nat.gcd_le_left (delta a b) (show 0 < 2*min a b by omega)
  unfold Price at hp
  split at hp <;> omega

theorem Price.equality (hp : Price a b W) (hn : a ≠ b) (hw : W ≤ 16*min a b) :
    b<a ∧ W=16*b ∧ a-b ∣ 2*b := by
  have he : b < a := by
    by_cases he : a < b
    · have := hp.rise he; omega
    omega
  unfold Price delta at hp
  rw [ite_eq_right (show ¬a<b by omega),Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)] at hp
  have := Nat.gcd_le_right (2*b) (show 0 < a-b by omega)
  have h : Nat.gcd (2*b) (a-b) = a-b := by omega
  exact ⟨he,by omega,h ▸ Nat.gcd_dvd_left (2*b) (a-b)⟩

/-- A proper gcd is at most half the difference. -/
theorem Price.away (hp : Price a b W) (hn : a ≠ b)
    (he : ¬(b<a ∧ a-b ∣ 2*b)) : 32*min a b + delta a b ≤ 2*W := by
  by_cases hab : a < b
  · have := hp.rise hab
    unfold delta
    omega
  have hn' : ¬a-b ∣ 2*b := fun h => he ⟨by omega,h⟩
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_right (2*b) (a-b)
  have h₂ : 2 ≤ k := by
    by_cases h₀ : k=0
    · rw [h₀,Nat.mul_zero] at hk; omega
    by_cases h₁ : k=1
    · rw [h₁,Nat.mul_one] at hk
      exact (hn' (by rw [hk]; exact Nat.gcd_dvd_left _ _)).elim
    omega
  have hh := Nat.mul_le_mul_left (Nat.gcd (2*b) (a-b)) h₂
  unfold Price delta at hp
  rw [ite_eq_right hab,Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)] at hp
  rw [←hk] at hh
  unfold delta
  omega

#print axioms price
#print axioms Price.equality
#print axioms Price.away
end LangtonsAnt.Oblique.Summit
