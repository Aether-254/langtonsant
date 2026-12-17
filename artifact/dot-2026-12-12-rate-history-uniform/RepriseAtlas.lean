import RepriseCriterion
import WheelStandard

/-!
# The same 313 standard words under approximate matching and recurrence
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

open Wheel

variable {s : State} {v : Point} {w : Nat → Bool} {T : Nat}

theorem standard_iff (h : StandardHighwayFrom s T v) :
    Uniform w ∧ Near s w ↔ w∈atlas :=
  (member_translating ⟨T,104,v,by decide,h.1⟩).symm.trans (standard h)

theorem standard_lengths (h : StandardHighwayFrom s T v)
    (hu : Uniform w) (ha : Near s w) (ho : Nonempty w) (q : Nat) :
    Cycle w q ↔ 104∣q := by
  have hn : w≠silent := by
    intro he
    obtain ⟨i,hb⟩ := ho
    rw [he] at hb
    contradiction
  exact periods ((standard_iff h).mp ⟨hu,ha⟩) hn q

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.standard_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Reprise.standard_lengths
