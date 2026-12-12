import ShallowBound
import WingGeometry

/-!
# The surviving sector for normalized width thirteen

The costs of all the alignments use the same gcd. Its discreteness
slightly improves the linear estimates in the shallow sector and at
the steep end of the remaining range.
-/
namespace LangtonsAnt.Oblique.Tilt

def gap (a b : Nat) := Nat.gcd (2 * max a b) (delta a b)

theorem gap_le {a b : Nat} (hne : a ≠ b) : gap a b ≤ delta a b :=
  Nat.gcd_le_right _ (by unfold delta; omega)

theorem gap_small {a b : Nat} (h : delta a b < min a b) :
    3 * gap a b ≤ 2 * min a b ∨ a = b := by
  by_cases he : a = b
  · exact .inr he
  left
  have hg := gap_le he
  have hd : gap a b ∣ 2 * max a b := Nat.gcd_dvd_left _ _
  have hc : gap a b ∣ delta a b := Nat.gcd_dvd_right _ _
  have hh := Nat.dvd_sub hd (Nat.dvd_trans hc (Nat.dvd_mul_left _ 2))
  rw [show 2*max a b-2*delta a b=2*min a b by unfold delta; omega] at hh
  obtain ⟨k,hk⟩ := hh
  by_cases hl : 3 ≤ k
  · have hb := Nat.mul_le_mul_left (gap a b) hl
    rw [Nat.mul_comm _ 3] at hb
    omega
  · have hb := Nat.mul_le_mul_left (gap a b) (show k ≤ 2 by omega)
    rw [Nat.mul_comm _ 2] at hb
    omega

theorem gap_half {a b : Nat} (hne : a ≠ b) :
    gap a b = delta a b ∨ 2 * gap a b ≤ delta a b := by
  have hc : gap a b ∣ delta a b := Nat.gcd_dvd_right _ _
  have hd : 0 < delta a b := by unfold delta; omega
  obtain ⟨k,hk⟩ := hc
  by_cases hl : 2 ≤ k
  · have hb := Nat.mul_le_mul_left (gap a b) hl
    rw [Nat.mul_comm _ 2] at hb
    omega
  · left
    have hb := Nat.mul_le_mul_left (gap a b) (show k ≤ 1 by omega)
    rw [Nat.mul_one] at hb
    have hh := gap_le hne
    omega

structure Costs (a b W : Nat) : Prop where
  positive : 0 < a
  unequal : a ≠ b
  diagonal : 12 * max a b ≤ W + 10 * delta a b + gap a b
  aperture : 8 * max a b ≤ W + gap a b
  short : 14 * b ≤ W + 14 * delta a b + gap a b

variable {s : State} {a b W T : Nat} {B : Int}

theorem costs (det : EastDetector) (h : Tube s T a b B W)
    (ha : 0 < a) (hb : 0 < b) (hn : a ≠ b) (hf : FiniteSupport s.board) :
    Costs a b W := by
  have hh := east_bound det h ha hb hn hf
  unfold EastLower at hh
  rw [show Nat.gcd (2*b) (delta a b) = gap a b from by
    by_cases he : a ≤ b
    · rw [gap,Nat.max_eq_right he]
    · unfold gap
      apply Nat.dvd_antisymm
      · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
        rw [show 2*max a b = 2*b+2*delta a b by unfold delta; omega]
        exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.dvd_trans
          (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ 2))
      · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
        rw [show 2*b = 2*max a b-2*delta a b by unfold delta; omega]
        exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.dvd_trans
          (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_left _ 2))] at hh
  exact ⟨ha,hn,h.lower ha hb hf,h.eight_max ha hb hf,hh⟩

theorem Costs.shallow (h : Costs a b W) (hs : a < b) : 40 * a ≤ 3 * W := by
  have hg := gap_le h.unequal
  have hd := h.aperture
  have ht := h.short
  by_cases hl : delta a b < min a b
  · have hp := (gap_small hl).resolve_right h.unequal
    unfold delta at ht
    omega
  · unfold delta at hg hl
    omega

theorem Costs.uniform (h : Costs a b W) : 97 * min a b ≤ 8 * W := by
  have hg := gap_le h.unequal
  have hd := h.diagonal
  have ht := h.short
  unfold delta at hg hd ht
  have hn := h.unequal
  omega

theorem Costs.sector (h : Costs a b W) (hw : W ≤ 13 * min a b) :
    16*b ≤ 15*a ∧ 3*a ≤ 5*b := by
  have hn := h.unequal
  have ha := h.positive
  have hs : b < a := by
    by_cases he : a < b
    · have := h.shallow he
      omega
    · omega
  have hd := h.aperture
  have ht := h.short
  have hg := gap_le hn
  have hl : delta a b < min a b := by unfold delta at hg ⊢; omega
  have hp := (gap_small hl).resolve_right hn
  rcases gap_half hn with he | he <;> unfold delta at ht he hg <;> omega

theorem residual_iff (det : EastDetector) :
    Test.anyUnequal 13 = true ↔
    ∃ s : State, FiniteSupport s.board ∧ ∃ a b T : Nat, ∃ B : Int,
      0 < b ∧ 16*b ≤ 15*a ∧ 3*a ≤ 5*b ∧ Tube s T a b B (13*b) := by
  rw [Test.anyUnequal_iff]
  constructor
  · rintro ⟨s,hf,a,b,T,B,ha,hb,hn,ht⟩
    have hs := (costs det ht ha hb hn hf).sector (Nat.le_refl _)
    rw [Nat.min_eq_right (by omega : b ≤ a)] at ht
    exact ⟨s,hf,a,b,T,B,hb,hs.1,hs.2,ht⟩
  · rintro ⟨s,hf,a,b,T,B,hb,hl,hu,ht⟩
    exact ⟨s,hf,a,b,T,B,by omega,hb,by omega,by rwa [Nat.min_eq_right (by omega : b ≤ a)]⟩

end LangtonsAnt.Oblique.Tilt
