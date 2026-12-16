import RibbonPlans
import RibbonRawBare

/-!
# The compact tests and exact continuation with finite premises discharged

The tests sample departure ticks. For the compact test, t+451 is
the last queried departure, so positions through t+452 suffice.
The sufficient test does not itself force a hit on every orbit.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

theorem plans_verified : Plans := Paint.Plates.plans

namespace Certified

variable {s : State} {a b c d : Int} {t : Nat}

theorem branch (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : BasePanel s a b c d t) :
    Paint.Portal (Paint.view (run s (t+417))) ∨ record s a b c d (t+426)=true ∨
      record s a b c d (t+451)=true :=
  h.branch plans_verified hs hw

theorem terminal (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : EndPanel s a b c d t) :
    (∀ i≥47, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  ⟨h.future plans_verified hs hw,_,Paint.drift_ok _,h.physical plans_verified hs hw⟩

theorem contiguous (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : ∀ i<452, record s a b c d (t+i)=true ↔ beat i) :
    (∀ i, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v := by
  have he : EndPanel s a b c d t := by
    refine ⟨fun i hi => h i (by rw [panelBase,decide_eq_true_eq] at hi;omega),?_,?_⟩
    · rw [Bool.eq_false_iff,Ne,h 426 (by decide)];unfold beat;decide
    rw [Bool.eq_false_iff,Ne,h 451 (by decide)];unfold beat;decide
  obtain ⟨hp,hh⟩ := terminal hs hw he
  refine ⟨?_,hh⟩
  intro i
  by_cases hi : i<452
  · exact h i hi
  exact hp i (by omega)

theorem compact (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : Probe.checkEnd (Probe.bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  Probe.compact_sound plans_verified hs hw h

theorem compact_iff (hs : InkRectangle s a b c d) :
    (∃ t, Broad s a b c d t ∧ Probe.checkEnd (Probe.bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  Probe.compact_iff_standard plans_verified hs

theorem bare (hs : InkRectangle s a b c d)
    (h : Probe.bare (Probe.bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+1874+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+2291) 104 v ∧ StandardHighwayFrom s (t+2300) v :=
  Probe.bare_sound plans_verified hs h

theorem bare_iff (hs : InkRectangle s a b c d) :
    (∃ t, Probe.bare (Probe.bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  Probe.bare_iff_standard plans_verified hs

end Certified

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.plans_verified
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.branch
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.terminal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.contiguous
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.compact
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.compact_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.bare
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.bare_iff
