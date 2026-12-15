import RibbonSliderDelta

/-!
# Taking a second bounded first difference

A single dynamic equation forces equal parity at distance 104.
After rescaling the difference by 2 and shifting by one, the
same dynamic equation still holds. Boundedness then forces
the rescaled difference to be anti-periodic around one.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

def half (z : Nat → Nat) (t : Nat) := (z (t+104)+2-z t)/2

structure Trail (z : Nat → Nat) : Prop where
  small : ∀ i, z i≤2
  walk : ∀ i<208, Step z i

variable {z : Nat → Nat} {i : Nat}

theorem Trail.value (h : Trail z) (hi : i<208) :
    z (i+104)+2=z i+2*half z i := by
  have hh := h.walk i hi
  have := h.small i
  unfold Step at hh
  unfold half
  omega

theorem Trail.up (h : Trail z) (hi : i≤104) :
    stencil z (i+104)+8=stencil z i+2*stencil (half z) i := by
  have := h.value (by omega : i<208)
  have := h.value (by omega : i+14<208)
  have := h.value (by omega : i+47<208)
  have := h.value (by omega : i+57<208)
  simp only [stencil,Nat.add_right_comm i 104]
  omega

theorem Trail.walk_half (h : Trail z) (hi : i<104) :
    Step (half z) i := by
  have h₁ := h.walk i (by omega)
  have h₂ := h.walk (i+104) (by omega)
  have := h.value (by omega : i<208)
  have := h.value (by omega : i+104<208)
  have := h.up (by omega : i≤104)
  have := h.up (by omega : i+1≤104)
  unfold Step at h₁ h₂ ⊢
  rw [Nat.add_right_comm i 104 1] at h₂
  omega

theorem Trail.half_bound (h : Trail z) (hi : i<208) : half z i≤2 := by
  have := h.value hi
  have := h.small (i+104)
  omega

theorem Trail.anti (h : Trail z) (hi : i<104) :
    half z (i+104)+half z i=2 := by
  have h₁ := h.walk_half hi
  unfold Step at h₁
  have := h.value (by omega : i<208)
  have := h.value (by omega : i+104<208)
  have := h.small i
  have := h.small (i+104+104)
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.value
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.up
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.walk_half
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.half_bound
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.anti
