import RibbonSliderCyclic

/-!
# Propagation across all covered input bits

For m sliding windows of length 104 exactly m+103 positions are
covered. Their ambiguous difference has period four and zero
four-sum before shifting it by one.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

structure Shadow (f g : Nat → Bool) (m : Nat) : Prop where
  initial : box (delta f g) 0=4
  repeat4 : ∀ i<m+103, delta f g i=delta f g (i%4)

variable {f g : Nat → Bool} {m i : Nat}

theorem hist_initial (f : Nat → Bool) (hi : i<104) :
    hist f 104 i=atom f i := by
  rw [hist_atom,Nat.mod_eq_of_lt hi]

theorem first_row (h : Balanced (hist f 104) (hist g 104)) (hi : i<104) :
    delta f g i=delta f g (i%4) := by
  have hh := h.same (i%4) (i/4)
  rw [Nat.mod_add_div,hist_initial f hi,hist_initial g hi,
    hist_initial f (by omega),hist_initial g (by omega)] at hh
  have := delta_eq f g i
  have := delta_eq f g (i%4)
  omega

theorem initial_sum (h : Balanced (hist f 104) (hist g 104)) :
    box (delta f g) 0=4 := by
  have hh := h.zero
  have := delta_eq f g 0
  have := delta_eq f g 1
  have := delta_eq f g 2
  have := delta_eq f g 3
  simp only [box,Nat.zero_add,hist_atom,Nat.reduceMod] at hh ⊢
  omega

theorem next_row (he : Step (delta f g) i)
    (hh : ∀ j<i+104, delta f g j=delta f g (j%4)) :
    delta f g (i+104)=delta f g ((i+104)%4) := by
  have hx (j k : Nat) (hj : j<104) (hk : k<104) (hc : j%4=k%4) :
      delta f g (i+j)=delta f g (i+k) := by
    rw [hh _ (by omega : i+j<i+104),hh _ (by omega : i+k<i+104),
      show (i+j)%4=(i+k)%4 by omega]
  have h₁ := hx 0 48 (by decide) (by decide) (by decide)
  have h₂ := hx 14 58 (by decide) (by decide) (by decide)
  have h₃ := hx 47 15 (by decide) (by decide) (by decide)
  have h₄ := hx 57 1 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at h₁
  simp only [Step,stencil,Nat.add_assoc,Nat.reduceAdd] at he
  rw [show (i+104)%4=i%4 by omega,←hh i (by omega)]
  omega

theorem shadow (hm : 209≤m) (h : Same f g m) : Shadow f g m := by
  have hb := balanced_inputs (f:=f) (g:=g) (fun i hi => h i (by omega))
  refine ⟨initial_sum hb,?_⟩
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases he : i<104
    · exact first_row hb he
    have hx : i=i-104+104 := by omega
    rw [hx]
    exact next_row (step (h _ (by omega)) (h _ (by omega)))
      (fun j hj => ih j (by omega) (by omega))

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.hist_initial
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.first_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.initial_sum
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.next_row
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.shadow
