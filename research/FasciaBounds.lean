import FasciaSpectrum
import GapPrice
import LinearWordTube

namespace LangtonsAnt.Oblique.Fascia

variable {a b W : Nat}

/-- An arithmetic interface for the three independent finite detectors. -/
structure Bounds (a b W : Nat) : Prop where
  east : a < b → Price a b W
  south : b < a → Dark.Price a b W
  inward : Gap.Price a b W

theorem Bounds.shallow (h : Bounds a b W) (hab : a < b) :
    44*a ≤ 3*W ∧ (W ≤ 15*a → 4*(b-a) ≤ a) ∧
    (3*W ≤ 44*a → ∃ m : Nat, a = 6*m ∧ b = 7*m ∧ W = 88*m) := by
  have hg := h.inward.inward (by omega)
  rw [ite_eq_left hab] at hg
  unfold Tilt.delta at hg
  exact (h.east hab).combine hab (by omega)

theorem Bounds.steep (h : Bounds a b W) (hab : b < a) :
    248*b ≤ 17*W ∧ (W ≤ 15*b → 5*(a-b) ≤ b) ∧
    (17*W ≤ 248*b → ∃ m : Nat, a = 19*m ∧ b = 17*m ∧ W = 248*m) := by
  have hg := h.inward.inward (by omega)
  rw [ite_eq_right (by omega)] at hg
  unfold Tilt.delta at hg
  exact (h.south hab).combine hab (by omega)

theorem Bounds.gap (h : Bounds a b W) (hn : a ≠ b) :
    248*min a b ≤ 17*W ∧
    (17*W ≤ 248*min a b → ∃ m, a = 19*m ∧ b = 17*m ∧ W = 248*m) := by
  by_cases hab : a < b
  · have hs := h.shallow hab
    refine ⟨by omega,fun hw => ?_⟩
    obtain ⟨m,hm⟩ := hs.2.2 (by omega)
    omega
  · have hs := h.steep (by omega)
    exact ⟨by omega,fun hw => hs.2.2 (by omega)⟩

theorem Bounds.spectrum (h : Bounds a b W) (hn : a ≠ b) (hw : 3*W ≤ 44*min a b) :
    Short a b W ∨ Rim a b W ∨ (∃ m, a=6*m ∧ b=7*m ∧ W=88*m) :=
  split_spectrum hn h.east h.south h.inward hw

theorem Bounds.short (h : Bounds a b W) (hn : a ≠ b) (hw : 3*W < 44*min a b) :
    Short a b W := short_only hn h.east h.south h.inward hw

theorem Bounds.next (h : Bounds a b W) (hn : a ≠ b) (h19 : 17*a ≠ 19*b) :
    117*min a b ≤ 8*W ∧
    (8*W ≤ 117*min a b → ∃ m, a=9*m ∧ b=8*m ∧ W=117*m) := by
  by_cases hw : 3*W < 44*min a b
  · rcases h.short hn hw with ⟨m,hm⟩ | ⟨m,hm⟩
    · omega
    · exact ⟨by omega,fun _ => ⟨m,by omega,by omega,by omega⟩⟩
  · have hs := h.gap hn
    refine ⟨by omega,fun ht => ?_⟩
    obtain ⟨m,hm⟩ := hs.2 (by omega)
    omega

theorem Bounds.away (h : Bounds a b W) (hn : a ≠ b)
    (h19 : 17*a ≠ 19*b) (h9 : 8*a ≠ 9*b) : 44*min a b ≤ 3*W := by
  by_cases hw : 3*W < 44*min a b
  · rcases h.short hn hw with ⟨m,hm⟩ | ⟨m,hm⟩ <;> omega
  · omega

theorem Bounds.sectors (h : Bounds a b W) (hn : a ≠ b) (hw : W ≤ 15*min a b) :
    (a < b → a ≤ 8*(b-a) ∧ 4*(b-a) ≤ a) ∧
    (b < a → b ≤ 12*(a-b) ∧ 5*(a-b) ≤ b) := by
  have hg := h.inward.inward hn
  unfold Tilt.delta at hg
  constructor
  · intro hab
    rw [ite_eq_left hab] at hg
    exact ⟨by omega,(h.shallow hab).2.1 (by omega)⟩
  · intro hab
    rw [ite_eq_right (by omega)] at hg
    exact ⟨by omega,(h.steep hab).2.1 (by omega)⟩

-- Witnesses of sharpness for these costs alone, not of orbit existence.
example : Bounds 19 17 248 ∧ Bounds 9 8 117 ∧ Bounds 17 15 220 ∧
    Bounds 10 9 132 ∧ Bounds 37 33 484 ∧ Bounds 6 7 88 := by
  repeat' first | apply And.intro | apply Bounds.mk
  all_goals simp only [Price, Dark.Price, Gap.Price, Tilt.delta]
  all_goals decide +kernel

#print axioms Bounds.gap
#print axioms Bounds.next
#print axioms Bounds.away
#print axioms Bounds.spectrum

end LangtonsAnt.Oblique.Fascia
