import ClassCounter
import RibbonCertificate

/-!
# The scan characterizes *physical* standardness on any exact mask suffix
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

variable {l : List Bool} {v : View} {T j : Nat}

/-- A positive result names the phase of the mask at T, not a claim
    that the reads have already locked at T. This bound uses the
    certified 29-block route on the next aligned origin. -/
theorem forced (hv : v.Legit) (h : Pattern v T l) (he : scan l=some j) :
    ∃ u, DiagonalDrift u ∧ StandardHighwayFrom v.s (T+(104-j)+104*29) u := by
  obtain ⟨hj,hr⟩ := scan_exact.mp he
  exact Span.Ribbon.standard Span.Ribbon.Paint.Plates.checked (restored h hr hj) hv

theorem physical (hv : v.Legit) (hl : 0<l.length) (h : Pattern v T l) :
    Standard l ↔ EventuallyStandard v.s :=
  (signal hl h).trans (Span.Ribbon.iff_standard Span.Ribbon.Paint.Plates.checked hv)

theorem individual (hv : v.Legit) (hl : 0<l.length) (h : Pattern v T l) :
    bad l=true ↔ ¬EventuallyStandard v.s := by
  rw [bad_iff,physical hv hl h]
  exact and_iff_right ⟨hl,v,T,hv,h⟩

theorem obstruction :
    bad l=true ↔ 0<l.length ∧ ∃ v T, View.Legit v ∧ Pattern v T l ∧
      ¬EventuallyStandard v.s := by
  constructor
  · intro h
    obtain ⟨hl,v,T,hv,ha⟩ := (bad_iff.mp h).1
    exact ⟨hl,v,T,hv,ha,(individual hv hl ha).mp h⟩
  rintro ⟨hl,v,T,hv,ha,hn⟩
  exact (individual hv hl ha).mpr hn

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.forced
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.physical
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.individual
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.obstruction
