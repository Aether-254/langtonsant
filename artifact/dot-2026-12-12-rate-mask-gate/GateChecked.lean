import GateBoundary
import ClassBridge

/-!
# Verified direct consistency gate, including the unrestricted fallback
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

set_option Elab.async false

private theorem lock : Rapid.Lock :=
  fun _ _ _ _ hv ha he => forced hv ha he

theorem exact_check (P : Nat) (f : Nat → Bool) :
    check P f=checkConsistentWord P f :=
  equivalent lock P f

theorem decides {P j : Nat} {f : Nat → Bool} (hs : scan (project (input P f))=some j) :
    checkConsistentWord P f=true ↔ ∀ i<P, f i=certifiedColor (j+i) :=
  diagnose lock hs

theorem iff_spelling {w : List Bool} {j : Nat} :
    checkConsistentWord w.length (atBit w)=true ∧ scan (project w)=some j ↔
      j<104 ∧ 0<w.length ∧ 104∣w.length ∧ w=turns w.length j :=
  complete lock

theorem classification : ConsistentWordsAreStandard ↔ Geometry :=
  masks.trans geometry.symm

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.exact_check
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.decides
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.iff_spelling
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.classification
