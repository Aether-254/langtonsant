import RibbonSliderKey

/-!
# Flattening the anti-periodic part on the entire first block

209 equal sliding losses give exactly the 208 equations needed
by Trail. No periodic extension of either input is assumed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

variable {f g : Nat → Bool} {u z : Nat → Nat}

theorem even_total {n : Nat} (h : ∀ i<n, u i%2=0) :
    total u n%2=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [total]
    omega

theorem unit (u : Nat → Nat) (x : Nat) :
    total (fun j => image j*u (x+j)) 104%2=u x%2 := by
  have ht : total (fun j => image (1+j)*u (x+(1+j))) 103%2=0 := by
    apply even_total
    intro i hi
    rw [Nat.mul_mod,inverse _ (by omega),ite_eq_right (by omega),Nat.zero_mul]
  rw [show 104=1+103 by rfl,Lens.split,Nat.add_mod,ht]
  simp only [total,Nat.zero_add,Nat.add_zero,Nat.mod_mod]
  rw [Nat.mul_mod,inverse 0 (by decide),ite_eq_left rfl,Nat.one_mul,Nat.mod_mod]

theorem seven_row (hu : Row u) : Row (seven u) := by
  intro i
  simp only [seven,Nat.add_right_comm i 104,hu _]

theorem seven_injective (hu : Row u) (hh : ∀ i<104, seven u i%2=0) (x : Nat) :
    u x%2=0 := by
  rw [←unit u x,←apply_key hu]
  apply even_total
  intro i _
  rw [Nat.mul_mod,(seven_row hu).mod (x+i),hh _ (by omega),Nat.mul_zero]

theorem Trail.flat (h : Trail z) : ∀ i<104, z (i+104)=z i :=
  fun _ hi => h.flat_at hi (seven_injective (wave_row z) (fun _ => h.seven_even) _)

theorem same_trail (h : Same f g 209) : Trail (delta f g) :=
  ⟨delta_bound f g,fun i hi => step (h i (by omega)) (h (i+1) (by omega))⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.even_total
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.unit
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.seven_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.seven_injective
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.flat
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.same_trail
