import RibbonSliderShadow

/-!
# Exact sliding-loss kernel at all window counts from 209 onwards

For unrestricted binary words, equality of the sliding losses
is equivalent to a four-periodic balanced difference on the
entire observed prefix. The converse holds even for short data.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

variable {f g : Nat → Bool} {m t i : Nat}

theorem Shadow.box4 (h : Shadow f g m) (ht : t<m) :
    box (delta f g) t=4 := by
  induction t with
  | zero => exact h.initial
  | succ t ih =>
    have hh := ih (by omega)
    have hr : delta f g (t+4)=delta f g t := by
      rw [h.repeat4 (t+4) (by omega),h.repeat4 t (by omega),
        show (t+4)%4=t%4 by omega]
    simp only [box,Nat.add_assoc,Nat.reduceAdd] at hh ⊢
    omega

theorem shifted (f : Nat → Bool) (t : Nat) (hi : i<104) :
    hist (fun k => f (t+k)) 104 i=atom f (t+i) :=
  hist_initial _ hi

theorem Shadow.balanced (h : Shadow f g m) (ht : t<m) :
    Balanced (hist (fun k => f (t+k)) 104) (hist (fun k => g (t+k)) 104) := by
  constructor
  · have hh := h.box4 ht
    have := delta_eq f g t
    have := delta_eq f g (t+1)
    have := delta_eq f g (t+2)
    have := delta_eq f g (t+3)
    unfold box at hh
    unfold box
    rw [Nat.zero_add,Nat.zero_add,Nat.zero_add]
    simp only [shifted f t (by decide : 0<104),shifted g t (by decide : 0<104),
      shifted f t (by decide : 1<104),shifted g t (by decide : 1<104),
      shifted f t (by decide : 2<104),shifted g t (by decide : 2<104),
      shifted f t (by decide : 3<104),shifted g t (by decide : 3<104),Nat.add_zero]
    omega
  intro i
  have h₁ := delta_eq f g (t+((i+4)%104))
  have h₂ := delta_eq f g (t+i%104)
  rw [h.repeat4 _ (by omega),show (t+(i+4)%104)%4=(t+i%104)%4 by omega] at h₁
  rw [h.repeat4 _ (by omega)] at h₂
  rw [(row_hist _ _).mod (i+4),(row_hist _ _).mod i,
    (row_hist _ _).mod (i+4),(row_hist _ _).mod i]
  simp only [shifted f t (by omega : i%104<104),shifted g t (by omega : i%104<104),
    shifted f t (by omega : (i+4)%104<104),shifted g t (by omega : (i+4)%104<104)]
  omega

theorem Shadow.same (h : Shadow f g m) : Same f g m :=
  fun _ ht => (h.balanced ht).scores 0

theorem kernel_iff (hm : 209≤m) : Same f g m ↔ Shadow f g m :=
  ⟨shadow hm,Shadow.same⟩

theorem same_of_bits (hh : ∀ i<m+103, f i=g i) : Same f g m := by
  have hd (i : Nat) (hi : i<m+103) := (delta_one.mpr (hh i hi))
  apply Shadow.same
  refine ⟨?_,fun i hi => (hd i hi).trans (hd _ (by omega)).symm⟩
  unfold box
  rw [hd _ (by omega),hd _ (by omega),hd _ (by omega),hd _ (by omega)]

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Shadow.box4
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.shifted
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Shadow.balanced
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Shadow.same
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.kernel_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.same_of_bits
