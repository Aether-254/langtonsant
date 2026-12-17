import FocusTwin

/-!
# One complete marker pair survives every four-residue cut
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

variable {j k r : Nat}

theorem whole_pair (hj : j<104) :
    (idx j 4<100 ∧ idx j 94<100) ∨ (idx j 37<100 ∧ idx j 47<100) := by
  unfold idx;omega

theorem echo (hj : j<104) (hr : r<104)
    (h : Same (view pulse .full j) (view pulse .full k) 100)
    (hg : pulse r=true) (hi : idx j r<100) :
    pulse ((104+k-j)+r)=true := by
  have e := h (idx j r) hi
  change pulse (j+idx j r)=pulse (k+idx j r) at e
  rw [pulse,pulse] at e
  have he := (idx_iff hj hr (show idx j r<104 by omega)).mpr rfl
  have hf : (k+idx j r)%104=(104+k-j+r)%104 := by unfold idx;omega
  simp only [he,hf] at e
  rw [pulse] at hg ⊢
  exact e.symm.trans (by simpa only [Nat.mod_eq_of_lt hr] using hg)

private theorem even_pin {d : Nat} (hu : pulse (d+4)=true) (hv : pulse (d+94)=true) :
    d%104=0 := by
  simp only [pulse,decide_eq_true_eq] at hu hv
  omega

private theorem odd_pin {d : Nat} (hu : pulse (d+37)=true) (hv : pulse (d+47)=true) :
    d%104=0 := by
  simp only [pulse,decide_eq_true_eq] at hu hv
  omega

theorem full_unique (hj : j<104) (hk : k<104)
    (h : Same (view pulse .full j) (view pulse .full k) 100) : j=k := by
  rcases whole_pair hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hd := even_pin (echo hj (by decide) h (by decide) h₁)
      (echo hj (by decide) h (by decide) h₂)
    omega
  have hd := odd_pin (echo hj (by decide) h (by decide) h₁)
    (echo hj (by decide) h (by decide) h₂)
  omega

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.whole_pair
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.echo
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.full_unique
