import PulseCertificate
import PulseWarm

/-!
# Twenty-one record-free steps in every sufficiently long interval

All four historical sides are monitored simultaneously. The
finite checker rules out one specific blank-corner train, rather
than testing the full 50,216-step interval by simulation.
-/
namespace LangtonsAnt.FinitePassage
open Span

theorem Pulse.no_corner : Pulse.NoCorner := Pulse.Certified.forbidden Pulse.checked

namespace Span

theorem quiet_twenty_one_count {s : State} {a b c d : Int}
    (h : InkRectangle s a b c d) (T N : Nat) :
    N ≤ 254*quietCount s a b c d T 21 N + 50195 :=
  Pulse.uniform_count Pulse.no_corner h T N

theorem quiet_twenty_one {s : State} {a b c d : Int}
    (h : InkRectangle s a b c d) (T : Nat) :
    ∃ j<50196, events s a b c d (T+j) 21=[] :=
  Pulse.uniform_pause Pulse.no_corner h T

/-- All 22 observed poses in a quiet 21-step subinterval lie in
the closed enclosure as it was at the start of that subinterval. -/
theorem finite_enclosed_twenty_one {s : State} (hf : FiniteSupport s.board) :
    ∃ R : Nat, SeedBox s R ∧ ∀ T : Nat, ∃ j<50196,
      ∀ i≤21, Enclosed s (-R) R (-R) R (T+j) (run s (T+j+i)).pos := by
  obtain ⟨R,h⟩ := seed_box hf
  refine ⟨R,h,fun T => ?_⟩
  obtain ⟨j,hj,he⟩ := quiet_twenty_one h.rectangle.ink T
  exact ⟨j,hj,quiet_iff_enclosed.mp he⟩

end Span
end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.Pulse.no_corner
#print axioms LangtonsAnt.FinitePassage.Span.quiet_twenty_one_count
#print axioms LangtonsAnt.FinitePassage.Span.quiet_twenty_one
#print axioms LangtonsAnt.FinitePassage.Span.finite_enclosed_twenty_one
