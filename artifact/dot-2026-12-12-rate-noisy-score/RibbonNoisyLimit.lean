import RibbonDecodeCycle
import RibbonNoisyProbe

/-!
# Eventual positive recognition despite independently corrupted windows.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

variable {s : State} {a b c d : Int} {n e : Nat}

/-- On a true standard tail, every sufficiently late sample within the
noise budget recovers its own phase. Standard behavior
may precede the historical rectangle catching up, hence "sufficiently". -/
theorem inspect_late (proof : Plans) (hs : InkRectangle s a b c d)
    (hh : ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v) :
    ∃ U, ∀ t≥U, ∃ p<104,
      (∀ i, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
      ∀ (w : Nat → Option Bool) (n e : Nat),
        loss w (observed s a b c d t) n≤e → 260*(2*e+holes w n)+3361≤n →
        inspect w n e=some p := by
  obtain ⟨_,_,_,h⟩ := hh
  obtain ⟨U,hu⟩ := signal_of_standard h a b c d
  refine ⟨U,?_⟩
  intro t ht
  let p := (t%104+114-U%104)%104
  have hl : p<104 := by unfold p;omega
  have he (i : Nat) : record s a b c d (t+i)=true ↔ beat (p+i) := by
    rw [hu.at_time (by omega),standardPulse,beat];unfold p;omega
  refine ⟨p,hl,he,?_⟩
  intro w n e hw hb
  exact inspect_exact proof hs hw hb hl (zero_errors.mpr (fun i _ => he i))

/-- If each window can be supplied within budget, then eventually
the one-sided indicator is correct. There is no effective cutoff for
accepting a negative result. -/
theorem inspect_limit (proof : Plans) (hs : InkRectangle s a b c d)
    (w : Nat → Nat → Option Bool)
    (hw : ∀ t, loss (w t) (observed s a b c d t) n≤e)
    (hb : ∀ t, 260*(2*e+holes (w t) n)+3361≤n) :
    ∃ U, ∀ t≥U, (∃ p, inspect (w t) n e=some p) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
  have ha (t : Nat) (h : ∃ p, inspect (w t) n e=some p) :
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v := by
    obtain ⟨_,h⟩ := h
    obtain ⟨_,_,_,_,_,_,v,hv,_,hh⟩ := inspect_sound proof hs (hw t) h
    exact ⟨_,v,hv,hh⟩
  by_cases hh : ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v
  · obtain ⟨U,h⟩ := inspect_late proof hs hh
    refine ⟨U,?_⟩
    intro t ht
    obtain ⟨p,_,_,he⟩ := h t ht
    exact ⟨ha t,fun _ => ⟨p,he (w t) n e (hw t) (hb t)⟩⟩
  exact ⟨0,fun t _ => ⟨ha t,fun h => (hh h).elim⟩⟩

end LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.inspect_late
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.PeriodScore.inspect_limit
