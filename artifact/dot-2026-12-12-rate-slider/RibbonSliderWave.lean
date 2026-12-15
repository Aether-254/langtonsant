import RibbonSliderTrail

/-!
# The folded anti-periodic part satisfies a seven-tap equation modulo two

The row carries half z + 1 reduced modulo two.  Its vanishing
means the 104-step difference is zero.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

def wave (z : Nat → Nat) (i : Nat) := (half z (i%104)+1)%2

def seven (f : Nat → Nat) (i : Nat) :=
  f (i+1)+f (i+14)+f (i+15)+f (i+47)+f (i+48)+f (i+57)+f (i+58)

theorem wave_row (z : Nat → Nat) : Row (wave z) := by
  intro i
  simp only [wave,show (i+104)%104=i%104 by omega]

variable {z : Nat → Nat} {i : Nat}

theorem Trail.wave_eq (h : Trail z) (hi : i<208) :
    wave z i=(half z i+1)%2 := by
  unfold wave
  by_cases hh : i<104
  · rw [Nat.mod_eq_of_lt hh]
  have ha := h.anti (by omega : i-104<104)
  rw [Nat.sub_add_cancel (by omega : 104≤i)] at ha
  rw [show i%104=i-104 by omega]
  omega

theorem Trail.seven_even (h : Trail z) (hi : i<104) :
    seven (wave z) i%2=0 := by
  have hh := h.walk_half hi
  have ha := h.anti hi
  simp only [Step,stencil,Nat.add_assoc,Nat.reduceAdd] at hh
  unfold seven
  rw [h.wave_eq (by omega : i+1<208),h.wave_eq (by omega : i+14<208),
    h.wave_eq (by omega : i+15<208),h.wave_eq (by omega : i+47<208),
    h.wave_eq (by omega : i+48<208),h.wave_eq (by omega : i+57<208),
    h.wave_eq (by omega : i+58<208)]
  omega

theorem Trail.flat_at (h : Trail z) (hi : i<104) (hw : wave z i%2=0) :
    z (i+104)=z i := by
  have := h.value (by omega : i<208)
  have := h.half_bound (by omega : i<208)
  rw [h.wave_eq (by omega),Nat.mod_mod] at hw
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.wave_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.wave_eq
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.seven_even
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.flat_at
