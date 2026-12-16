import CrownIsolation
import FasciaPrice
import FasciaDarkPrice

/-! Arithmetic separation of the two remaining directions below 44/3.
The ratios describe necessary conditions only, not actual trajectories. -/
namespace LangtonsAnt.Oblique.Fascia
open CrownIsolation

variable {a b W : Nat}

def Short (a b W : Nat) : Prop :=
  (∃ m, a=19*m ∧ b=17*m ∧ 248*m ≤ W) ∨
  (∃ m, a=9*m ∧ b=8*m ∧ 117*m ≤ W)

def Rim (a b W : Nat) : Prop :=
  (∃ m, a=17*m ∧ b=15*m ∧ W=220*m) ∨
  (∃ m, a=10*m ∧ b=9*m ∧ W=132*m) ∨
  (∃ m, a=37*m ∧ b=33*m ∧ W=484*m)

private theorem steep_core {c : Nat} (hc : 0 < c)
    (h₁ : 14*b+6*c ≤ W + Nat.gcd (2*b) c)
    (h₂ : 16*b ≤ W + 11*c + Nat.gcd (2*b) c) (hW : 3*W ≤ 44*b) :
    Short (b+c) b W ∨ Rim (b+c) b W := by
  have hd := Nat.gcd_dvd_left (2*b) c
  rcases splitDivisor hc (Nat.gcd_dvd_right (2*b) c) with h | h | h
  · rw [←h] at hd h₁ h₂
    by_cases h15 : 15*c < 2*b
    · have l16 := multiple_gap hd h15
      by_cases h16 : 16*c < 2*b
      · have l17 := multiple_gap hd h16
        by_cases h17 : 17*c < 2*b
        · have l18 := multiple_gap hd h17
          exact .inr (.inr (.inl ⟨c,by omega,by omega,by omega⟩))
        · exact .inl (.inl ⟨b-8*c,by omega,by omega,by omega⟩)
      · exact .inl (.inr ⟨c,by omega,by omega,by omega⟩)
    · exact .inr (.inl ⟨b-7*c,by omega,by omega,by omega⟩)
  · have hv : c ∣ 4*b := by
      obtain ⟨t,ht⟩ := hd
      exact ⟨t,by rw [h,Nat.mul_assoc,←ht];omega⟩
    by_cases h33 : 33*c < 4*b
    · have l34 := multiple_gap hv h33
      by_cases h34 : 34*c < 4*b
      · have := multiple_gap hv h34
        omega
      · exact .inl (.inl ⟨b-8*c,by omega,by omega,by omega⟩)
    · exact .inr (.inr (.inr ⟨b-8*c,by omega,by omega,by omega⟩))
  · exact .inl (.inl ⟨b-8*c,by omega,by omega,by omega⟩)

theorem steep_spectrum (hab : b < a) (hs : Dark.Price a b W)
    (hg : 16*b ≤ W + 11*(a-b) + Nat.gcd (2*b) (a-b)) (hw : 3*W ≤ 44*b) :
    Short a b W ∨ Rim a b W := by
  have hz : b+(a-b) = a := by omega
  have he : Nat.gcd (2*a) (a-b) = Nat.gcd (2*b) (a-b) := by
    simpa only [hz] using CrownIsolation.normalize b (a-b)
  have hc := Nat.gcd_le_right (2*b) (by omega : 0 < a-b)
  unfold Dark.Price at hs
  dsimp only at hs
  rw [he] at hs
  have hi := steep_core (by omega : 0 < a-b) (by omega) hg hw
  rwa [hz] at hi

theorem split_spectrum (hn : a ≠ b) (hs : a < b → Price a b W)
    (hd : b < a → Dark.Price a b W)
    (hg : 16*b ≤ W + (if a < b then 23 else 11)*(max a b-min a b) +
      Nat.gcd (2*b) (max a b-min a b)) (hw : 3*W ≤ 44*min a b) :
    Short a b W ∨ Rim a b W ∨ (∃ m, a=6*m ∧ b=7*m ∧ W=88*m) := by
  by_cases hab : a < b
  · rw [ite_eq_left hab,Nat.max_eq_right (Nat.le_of_lt hab),Nat.min_eq_left (Nat.le_of_lt hab)] at hg
    have := Nat.gcd_le_right (2*b) (by omega : 0 < b-a)
    exact .inr (.inr (((hs hab).combine hab (by omega)).2.2 (by omega)))
  · rw [ite_eq_right hab,Nat.max_eq_left (by omega),Nat.min_eq_right (by omega)] at hg
    rcases steep_spectrum (by omega : b < a) (hd (by omega)) hg (by omega) with hl | hr
    · exact .inl hl
    · exact .inr (.inl hr)

theorem short_only (hn : a ≠ b) (hs : a < b → Price a b W)
    (hd : b < a → Dark.Price a b W)
    (hg : 16*b ≤ W + (if a < b then 23 else 11)*(max a b-min a b) +
      Nat.gcd (2*b) (max a b-min a b)) (hw : 3*W < 44*min a b) : Short a b W := by
  rcases split_spectrum hn hs hd hg (by omega) with h | hr | ⟨m,h⟩
  · exact h
  · rcases hr with ⟨m,h⟩ | ⟨m,h⟩ | ⟨m,h⟩ <;> omega
  · omega

#print axioms split_spectrum
#print axioms short_only
end LangtonsAnt.Oblique.Fascia
