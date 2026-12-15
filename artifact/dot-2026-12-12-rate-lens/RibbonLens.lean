import RibbonLensPhysical

/-!
# The arbitrary binary-word boundary

For arbitrary words the first 100 phase scores suffice through
length 101. At length 102 even all 104 phase scores can collide.
The counterexample need not and cannot be an enclosed ant panel.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

open Signal Spectrum

variable {f g : Nat → Bool} {n : Nat}

theorem arbitrary101 (hn : n≤101) (he : ∀ p<100, cost f n p=cost g n p) :
    ∀ i<n, f i=g i := by
  have h := (prefix100 (by omega : n≤520)).mp he
  have h₁ (r : Nat) (ha : 1≤r) (hb : r<4) : hist f n r=hist g n r := by
    have hr := h.same r 25
    rw [hist_short f (by omega) (by omega : r+4*25<104),
      hist_short g (by omega) (by omega : r+4*25<104)] at hr
    rw [ite_eq_right (by omega),ite_eq_right (by omega)] at hr
    omega
  have h₂ : hist f n 0=hist g n 0 := by
    have hz := h.zero
    simp only [box,Nat.zero_add] at hz
    have := h₁ 1 (by decide) (by decide)
    have := h₁ 2 (by decide) (by decide)
    have := h₁ 3 (by decide) (by decide)
    omega
  intro i hi
  have h₃ : hist f n (i%4)=hist g n (i%4) := by
    by_cases hr : i%4=0
    · rwa [hr]
    exact h₁ _ (by omega) (by omega)
  have hx := h.same (i%4) (i/4)
  rw [Nat.mod_add_div,h₃] at hx
  have hm := Nat.add_right_cancel hx
  rw [hist_short f (by omega) (by omega : i<104),
    hist_short g (by omega) (by omega : i<104)] at hm
  cases h₄ : f i <;> cases h₅ : g i <;> simp [h₄,h₅,hi] at hm <;> rfl

def ticks (r i : Nat) := decide (i%4=r)

theorem rail_hist {r : Nat} (hr : r≤1) (i : Nat) :
    hist (ticks r) 102 i=if i%4=r then 1 else 0 := by
  rw [(row_hist (ticks r) 102).mod i,hist_short _ (by decide) (by omega : i%104<104)]
  simp only [ticks,decide_eq_true_eq]
  split <;> split <;> omega

theorem collision :
    ticks 0 0≠ticks 1 0 ∧ ∀ p, cost (ticks 0) 102 p=cost (ticks 1) 102 p := by
  refine ⟨by decide,?_⟩
  apply Balanced.scores
  constructor
  · simp only [box,rail_hist (by decide : 0≤1),rail_hist (Nat.le_refl 1)]
    decide
  intro i
  simp only [rail_hist (by decide : 0≤1),rail_hist (Nat.le_refl 1),
    show (i+4)%4=i%4 by omega]
  exact Nat.add_comm _ _

end LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.arbitrary101
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.rail_hist
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Gain.Spectrum.Lens.collision
