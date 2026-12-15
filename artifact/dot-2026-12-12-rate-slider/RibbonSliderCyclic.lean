import RibbonSliderFlat

/-!
# Returning to the cyclic Hamming kernel

The first difference equation leaves one stencil constant.
Equality of the initial whole score, including its population
term, fixes that constant.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

open Signal Spectrum Lens

variable {f g : Nat → Bool} {z : Nat → Nat} {i : Nat}

theorem Trail.wrap (h : Trail z) (hi : i<208) :
    z i=z (i%104) := by
  by_cases hh : i<104
  · rw [Nat.mod_eq_of_lt hh]
  have ha := h.flat (i-104) (by omega)
  rw [Nat.sub_add_cancel (by omega : 104≤i)] at ha
  rwa [show i%104=i-104 by omega]

theorem Trail.constant (h : Trail z) (hi : i<104) :
    stencil z i=stencil z 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh := h.walk i (by omega)
    unfold Step at hh
    rw [h.flat i (by omega)] at hh
    exact (show stencil z (i+1)=stencil z i by omega).trans (ih (by omega))

theorem hist_atom (f : Nat → Bool) (i : Nat) :
    hist f 104 i=atom f (i%104) := by
  have hi := Nat.mod_lt i (by decide : 0<104)
  rw [(row_hist f 104).mod i,hist_short f (Nat.le_refl _) hi]
  simp [hi,atom]

theorem bridge (h : Trail (delta f g)) (hi : i<208) :
    delta f g i+hist g 104 i=hist f 104 i+1 := by
  rw [hist_atom,hist_atom,h.wrap hi,delta_eq]

theorem transfer (h : Trail (delta f g)) (hi : i<104) :
    stencil (delta f g) 0+stencil (hist g 104) i=stencil (hist f 104) i+4 := by
  rw [←h.constant hi]
  have := bridge h (by omega : i<208)
  have := bridge h (by omega : i+14<208)
  have := bridge h (by omega : i+47<208)
  have := bridge h (by omega : i+57<208)
  unfold stencil
  omega

theorem baseline (h : Same f g 209) : stencil (delta f g) 0=4 := by
  have ht := same_trail h
  have hh : total (fun i => stencil (delta f g) 0+stencil (hist g 104) i) 104=
      total (fun i => stencil (hist f 104) i+4) 104 :=
    bounded (fun _ => transfer ht)
  rw [total_add,total_add,total_const,total_const,sum_stencil (row_hist g 104),
    sum_stencil (row_hist f 104),hist_sum,hist_sum] at hh
  have hf := population f 104 (p:=0) (x:=0) (by decide)
  have hg := population g 104 (p:=0) (x:=0) (by decide)
  have he := h 0 (by decide)
  simp only [loss,Nat.zero_add] at he
  change Lens.cost f 104 0=Lens.cost g 104 0 at he
  rw [he] at hf
  have := transfer ht (by decide : 0<104)
  omega

theorem balanced_inputs (h : Same f g 209) :
    Balanced (hist f 104) (hist g 104) := by
  apply (stencil_iff (row_hist _ _) (row_hist _ _)).mp
  have hh (k : Nat → Bool) : Row (stencil (hist k 104)) := by
    intro j
    simp only [stencil,Nat.add_right_comm j 104,row_hist k 104 _]
  intro j
  rw [(hh f).mod j,(hh g).mod j]
  have ht := transfer (same_trail h) (Nat.mod_lt j (by decide : 0<104))
  rw [baseline h] at ht
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.wrap
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.Trail.constant
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.hist_atom
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.bridge
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.transfer
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.baseline
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Slider.balanced_inputs
