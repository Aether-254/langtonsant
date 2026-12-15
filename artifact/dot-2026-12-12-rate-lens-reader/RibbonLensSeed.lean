import RibbonLensBox

/-!
# Sixteen possible initializations

The four starting histogram values lie in {0,1}.  The rest of
a binary panel follows by telescoping once those four are set.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

def digit (k r : Nat) := k / 2^r % 2

def encode4 (h : Nat → Nat) := h 0+2*h 1+4*h 2+8*h 3

def candidate (n : Nat) (a : Array Nat) (k : Nat) :=
  Array.ofFn (fun i : Fin n =>
    let r := i.val%4
    let j := i.val/4
    decide (side a r j < side a (r+1) j+digit k r))

def word (v : Array Bool) (i : Nat) := (v[i]?).getD false

theorem encoded {h : Nat → Nat} (hh : ∀ r<4, h r≤1) :
    encode4 h<16 ∧ ∀ r<4, digit (encode4 h) r=h r := by
  have := hh 0 (by decide)
  have := hh 1 (by decide)
  have := hh 2 (by decide)
  have := hh 3 (by decide)
  unfold encode4 digit
  refine ⟨by omega,?_⟩
  intro r hr
  have : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> simp only [Nat.reducePow] <;> omega

variable {n : Nat} (f : Nat → Bool)

theorem four_card (hn : n≤104) :
    encode4 (hist f n)<16 ∧ ∀ r<4, digit (encode4 (hist f n)) r=hist f n r := by
  apply encoded
  intro r hr
  rw [hist_short f hn (by omega : r<104)]
  split <;> omega

theorem bit_card (hn : n≤104) {i : Nat} (hi : i<n) :
    word (candidate n (boxes n (card f n)) (encode4 (hist f n))) i=f i := by
  have hx := telescope f hn (i%4) (i/4)
  rw [Nat.mod_add_div,hist_short f hn (by omega : i<104)] at hx
  simp only [word,candidate,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,
    (four_card f hn).2 (i%4) (by omega)]
  cases he : f i <;> simp [he,hi] at hx ⊢ <;> omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.encoded
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.four_card
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.bit_card
