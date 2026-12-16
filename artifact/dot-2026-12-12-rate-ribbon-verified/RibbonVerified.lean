import RibbonCertificate
import RibbonHundred

/-!
# Unconditional finite record classifiers

The two directed route certificates are now supplied, not hypotheses.
InkRectangle is about the initial board; each queried bit reports a
historical enclosure expansion at its departure tick.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

theorem routes_verified : Routes := ⟨Paint.Plates.negative,Paint.Plates.positive⟩

theorem verified : Eight := Paint.Plates.checked

namespace Certified
variable {s : State} {a b c d : Int} {t p n : Nat}

theorem signal (hs : InkRectangle s a b c d) :
    StandardSignal s a b c d ↔ ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  iff_standard verified hs

theorem aligned (hs : InkRectangle s a b c d) (h : PulseFrom s a b c d t) :
    ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+104*23) v :=
  standard23 routes_verified h hs

theorem short (hs : InkRectangle s a b c d) (hw : Broad s a b c d t)
    (h : Shorter s a b c d t) :
    (∀ i, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  ⟨h.forever routes_verified hs hw,_,Paint.drift_ok _,h.physical routes_verified hs hw⟩

theorem short_iff (hs : InkRectangle s a b c d) :
    (∃ t, Broad s a b c d t ∧ Shorter s a b c d t) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  shorter_iff routes_verified hs

theorem sparse (hs : InkRectangle s a b c d) (hw : Probe.Ready s a b c d t)
    (h : Probe.watch (Probe.bits s a b c d t)=true) :
    (∀ i, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  short hs hw.broad ((Probe.recover hs hw).mp h)

theorem sparse_iff (hs : InkRectangle s a b c d) :
    (∃ t, Probe.Ready s a b c d t ∧ Probe.watch (Probe.bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  Probe.iff_standard routes_verified hs

theorem hundred (hs : InkRectangle s a b c d) (hw : Probe.Ready s a b c d t)
    (h : Probe.scan (Probe.bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+417) 104 v ∧ StandardHighwayFrom s (t+426) v :=
  Probe.scan_sound routes_verified hs hw h

theorem hundred_iff (hs : InkRectangle s a b c d) :
    (∃ t, Probe.Ready s a b c d t ∧ Probe.scan (Probe.bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  Probe.scan_iff_standard routes_verified hs

theorem plain (hs : InkRectangle s a b c d)
    (h : Probe.plain (Probe.bits s a b c d t)=true) :
    (∀ i≥47, record s a b c d (t+2394+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ HighwayFrom s (t+2811) 104 v ∧ StandardHighwayFrom s (t+2820) v :=
  Probe.plain_sound routes_verified hs h

theorem plain_iff (hs : InkRectangle s a b c d) :
    (∃ t, Probe.plain (Probe.bits s a b c d t)=true) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  Probe.plain_iff_standard routes_verified hs

theorem warmed (hs : InkRectangle s a b c d) (h : Warmed s a b c d t) :
    (∀ i, record s a b c d (t+i)=true ↔ standardPulse (92+i)) ∧
      ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+2300) v :=
  ⟨h.forever routes_verified hs,h.standard routes_verified hs⟩

theorem no_guard (hs : InkRectangle s a b c d) :
    (∃ t, Warmed s a b c d t) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  warmed_iff routes_verified hs

theorem guarded_one (hs : InkRectangle s a b c d) (hw : WideAt s a b c d t)
    (h : errors s a b c d t 14 611≤1) :
    (∀ i, record s a b c d (t+90+i)=true ↔ beat i) ∧
      ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+516) v :=
  guarded h hs hw routes_verified

theorem hamming (hs : InkRectangle s a b c d) (hn : budget (errors s a b c d t p n)≤n) :
    ∃ r, r+464≤budget (errors s a b c d t p n) ∧ (p+r)%104=0 ∧
      (∀ i≥r, record s a b c d (t+i)=true ↔ beat (p+i)) ∧
      ∃ v, DiagonalDrift v ∧ StandardHighwayFrom s (t+r+426) v :=
  budget_tail routes_verified hs hn

theorem hamming_iff (hs : InkRectangle s a b c d) :
    (∃ t p n, budget (errors s a b c d t p n)≤n) ↔
      ∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v :=
  budget_iff hs routes_verified

theorem rates (hs : InkRectangle s a b c d)
    (hn : ¬∃ T v, DiagonalDrift v ∧ StandardHighwayFrom s T v) (t p n : Nat) :
    n≤min (312*errors s a b c d t p n+3017) (520*errors s a b c d t p n+2440) :=
  two_rates hs routes_verified hn t p n

end Certified
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.routes_verified
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.verified
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.signal
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.aligned
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.short
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.short_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.sparse
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.sparse_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.warmed
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.no_guard
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.guarded_one
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.hamming
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.hamming_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.rates
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.hundred
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.hundred_iff
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.plain
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Certified.plain_iff
