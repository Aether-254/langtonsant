import RibbonLensConvolve

/-!
# Exact ambiguity and injectivity when one row has holes

A difference in the kernel is four-periodic and sums to zero on
the first four slots. A zero in *each* of the four classes of
just one nonnegative row already suffices for uniqueness.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

variable {f g : Nat → Nat}

structure Balanced (f g : Nat → Nat) : Prop where
  zero : box f 0=box g 0
  four : ∀ i, f (i+4)+g i=g (i+4)+f i

def Holes (f : Nat → Nat) := ∀ r<4, ∃ k, f (r+4*k)=0

theorem balanced (h : ∀ i, box f i=box g i) : Balanced f g := by
  refine ⟨h 0,?_⟩
  intro i
  have ha := h i
  have hb := h (i+1)
  simp only [box,Nat.add_assoc,Nat.reduceAdd] at ha hb
  omega

theorem Balanced.boxes (h : Balanced f g) (i : Nat) : box f i=box g i := by
  induction i with
  | zero => exact h.zero
  | succ i ih =>
    have hh := h.four i
    simp only [box,Nat.add_assoc,Nat.reduceAdd] at ih ⊢
    omega

theorem Balanced.same (h : Balanced f g) (i k : Nat) :
    f (i+4*k)+g i=g (i+4*k)+f i := by
  induction k with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have := h.four (i+4*k)
    omega

theorem Balanced.stencils (h : Balanced f g) (i : Nat) :
    stencil f i=stencil g i := by
  have ha := h.same (i+2) 3
  have hb := h.same (i+3) 11
  have hc := h.same (i+1) 14
  have hd := h.boxes i
  simp only [Nat.add_assoc,box,Nat.reduceAdd,Nat.reduceMul] at ha hb hc hd
  unfold stencil
  omega

theorem stencil_iff (hf : Row f) (hg : Row g) :
    (∀ i, stencil f i=stencil g i) ↔ Balanced f g :=
  ⟨fun he => balanced (kernel hf hg he),Balanced.stencils⟩

theorem Balanced.upper (h : Balanced f g) (hf : Holes f) (i : Nat) : f i≤g i := by
  obtain ⟨k,hk⟩ := hf (i%4) (by omega)
  have hx := h.same (i%4) k
  have hy := h.same (i%4) (i/4)
  rw [Nat.mod_add_div] at hy
  omega

theorem Balanced.unique (h : Balanced f g) (hf : Holes f) : f=g := by
  funext i
  have hx := h.boxes i
  have := h.upper hf i
  have := h.upper hf (i+1)
  have := h.upper hf (i+2)
  have := h.upper hf (i+3)
  unfold box at hx
  omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.balanced
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Balanced.boxes
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Balanced.same
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Balanced.stencils
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.stencil_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Balanced.upper
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.Balanced.unique
