import RapidSolver
import ClassAccepted

/-!
# Certified standard fast path: exact answers on all binary inputs
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

set_option Elab.async false

open Track.Spindle

theorem lock : Lock :=
  fun _ _ _ _ hv ha he => forced hv ha he

variable {l w : List Bool} {j z k : Nat}

theorem exact_name (h : scan l=some j) : Joint l w ↔ w=name j :=
  label_iff lock h

theorem exact_key (h : scan l=some j) :
    Accept (shrink l) z k ↔ z=key j ∧ k=1 :=
  sole lock h

theorem outputs (h : scan l=some j) :
    Run.stream l=some (key j,1) ∧ Run.reads l=[name j] :=
  ⟨streamed lock h,roster lock h⟩

theorem certified (l : List Bool) :
    stream l=Run.stream l ∧ names l=Run.reads l :=
  same lock l

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.lock
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.exact_name
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.exact_key
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.outputs
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Rapid.certified
