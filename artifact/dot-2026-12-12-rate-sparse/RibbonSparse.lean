import RibbonNeedles

/-!
# Decoding under the parity grammar

Only the fixed probes are consumed. Unqueried bits follow from the
three successive-gap rules; no adaptive choice of probes is needed.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe

variable {f : Nat → Prop} {i : Nat}

theorem Match.initial (h : Match f) (g : Grammar f) (hi : i<47) (hp : i%2=1) :
    ¬f i := by
  apply firstB g (h.mark (by decide) (by unfold beat;omega)) _ hi hp
  intro j hj hq
  apply h.dark (by omega) _ (by unfold beat;omega)
  rw [extra,decide_eq_true_eq]
  exact .inl ⟨hj,hq⟩

theorem Match.final (h : Match f) (g : Grammar f) (ht : 430<i) (hi : i<464)
    (hp : i%2=0) : ¬f i := by
  have ha := h.aPair g (k:=4) (by decide)
  apply lastA g ha _ ht hi hp
  exact ⟨h.dark (by decide) (by decide) (by unfold beat;omega),
    h.dark (by decide) (by decide) (by unfold beat;omega)⟩

theorem Match.even (h : Match f) (g : Grammar f) (hi : i<464) (hp : i%2=0)
    (hn : ¬beat i) : ¬f i := by
  by_cases ht : 430<i
  · exact h.final g ht hi hp
  unfold beat at hn
  by_cases h₁ : i<104*(i/104)+14
  · exact (h.aPair g (k:=i/104) (by omega)).clear i (by omega) h₁ (by omega)
  exact (h.aGap g (k:=i/104) (by omega)).clear i (by omega) (by omega) (by omega)

theorem Match.odd (h : Match f) (g : Grammar f) (hi : i<464) (hp : i%2=1)
    (hn : ¬beat i) : ¬f i := by
  by_cases ht : i<47
  · exact h.initial g ht hp
  unfold beat at hn
  by_cases h₁ : i<57+104*((i-47)/104)
  · exact (h.bPair g (k:=(i-47)/104) (by omega)).clear i (by omega) h₁ (by omega)
  exact (h.bGap g (k:=(i-47)/104) (by omega)).clear i (by omega) (by omega) (by omega)

theorem Match.decode (h : Match f) (g : Grammar f) :
    ∀ i<464, f i ↔ beat i := by
  intro i hi
  refine ⟨fun hf => ?_, h.mark hi⟩
  by_cases hn : beat i
  · exact hn
  by_cases hp : i%2=0
  · exact (h.even g hi hp hn hf).elim
  exact (h.odd g hi (by omega) hn hf).elim

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.initial
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.final
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.even
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.odd
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.Match.decode
