import RootInterpolation
import ProfileDeadline

/-!
# The exact affine intercept for every rational slope up to 100/11

There are only three nontrivial test corners. All three have actual
finite-support witnesses. In particular the formula is unchanged if
the universal quantifier is restricted to finite initial boards.
-/

namespace LangtonsAnt.RangePower.Root.Lines

variable {a b K m : Nat}

theorem needed (hw : Profile.Examples)
    (h : ∀ s, FiniteSupport s.board → ∀ p n, a*visits s n p ≤ b*n+K) :
    offset a b ≤ K := by
  obtain ⟨s,hc,hf,he⟩ := hw 4 (by decide)
  have ht := he 1 4 13 (by decide) (by decide)
  have hv := ht 13 (Nat.le_refl _)
  have hu := ht 1 (by decide)
  have h₁ := Nat.le_trans (Nat.mul_le_mul_left a (show 1 ≤ visits s 1 O by omega)) (h s hf O 1)
  have h₄ := Nat.le_trans (Nat.mul_le_mul_left a (show 4 ≤ visits s 13 O by omega)) (h s hf O 13)
  have h₈ := h (sample eightCells) (sample_finite _) O 45
  rw [eight_witness] at h₈
  exact offset_iff.mpr ⟨by omega,h₄,h₈⟩

theorem sufficient (hc : Profile.scan m 0 0 0 Profile.white=true)
    (ha : 11*a ≤ 100*b) (hk : offset a b ≤ K)
    (s : State) (p : Point) (n : Nat) : a*visits s n p ≤ b*n+K := by
  have h := (Profile.covered hc).ceiling s p n
  exact upper (e:=100) (f:=11) (Patch.visits_le_length s n p) (four_ceiling s p n)
    (line_eight s p n) (by decide) (by unfold Line;omega) (by omega) hk

theorem line_iff (hc : Profile.scan m 0 0 0 Profile.white=true)
    (hw : Profile.Examples) (ha : 11*a ≤ 100*b) :
    (∀ s p n, a*visits s n p ≤ b*n+K) ↔ offset a b ≤ K := by
  exact ⟨fun h => needed hw (fun s _ => h s),sufficient hc ha⟩

theorem finite_iff (hc : Profile.scan m 0 0 0 Profile.white=true)
    (hw : Profile.Examples) (ha : 11*a ≤ 100*b) :
    (∀ s, FiniteSupport s.board → ∀ p n, a*visits s n p ≤ b*n+K) ↔ offset a b ≤ K := by
  exact ⟨needed hw,fun hk s _ => sufficient hc ha hk s⟩

end LangtonsAnt.RangePower.Root.Lines
