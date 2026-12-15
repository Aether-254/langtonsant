import RibbonSlopeStart

/-!
# Conditional physical timing of the repaired pin

Plans, and not merely an abstract parity condition, supplies the
infinite standard continuation. The required 452 departures run
through offset 451 (not through offset 452).
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Charges

variable {s : State} {a b c d : Int} {t p n : Nat}

theorem Fixed.forever (h : Fixed s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    ∀ i, record s a b c d (t+i)=true ↔ beat i := by
  intro i
  by_cases hi : i<47
  · exact h.early i hi
  exact h.panel.future proof hs hw i (by omega)

theorem Fixed.phase (h : Fixed s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) :
    PulseFrom s a b c d (t+10) := by
  intro i
  rw [Nat.add_assoc,h.forever proof hs hw,standardPulse,beat]
  omega

theorem Pin.tail (h : Pin s a b c d t p n) (proof : Plans)
    (hs : InkRectangle s a b c d) :
    ∃ r, r+452≤n ∧ (p+r)%104=0 ∧
      (∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+r+417) 104 v ∧
        StandardHighwayFrom s (t+r+426) v := by
  obtain ⟨r,hr,hp,hw,h⟩ := h
  refine ⟨r,hr,hp,?_,_,Paint.drift_ok _,h.panel.physical proof hs hw⟩
  intro i hi
  rw [show t+i=t+r+(i-r) by omega,h.forever proof hs hw,beat,beat]
  omega

theorem wide_rate (proof : Plans) (hs : InkRectangle s a b c d)
    (hp : p%104=14) (hw : WideAt s a b c d t)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v) (n : Nat) :
    n≤260*errors s a b c d t p n+553 := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨_,_,_,_,v,hv,_,hh⟩ := (protect_wide (n:=n) hs hp hw (by omega)).tail proof hs
  exact hn ⟨_,v,hv,hh⟩

theorem tail (proof : Plans) (hs : InkRectangle s a b c d)
    (hn : 260*errors s a b c d t p n+3361≤n) :
    ∃ r, r+452≤260*errors s a b c d t p n+3361 ∧ (p+r)%104=0 ∧
      (∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+r+417) 104 v ∧
        StandardHighwayFrom s (t+r+426) v :=
  (protect_prefix hs hn).tail proof hs

end LangtonsAnt.FinitePassage.Span.Ribbon.Charges

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.Fixed.forever
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.Fixed.phase
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.Pin.tail
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.wide_rate
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Charges.tail
