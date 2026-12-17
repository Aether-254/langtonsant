import OrbitClass
import RibbonPlans

/-!
# Checked cyclic-contact criteria: no remaining panel premise
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified

open Span.Ribbon
set_option Elab.async false

variable {l w : List Bool} {r j T : Nat} {v : View}

theorem signature (h : hit l r=true) :
    Joint l w ↔ scan l=some (phase r) ∧ w=Rapid.name (phase r) :=
  Orbit.joint Paint.Plates.plans h

theorem mask (h : hit l r=true) :
    Occurs l ↔ scan l=some (phase r) :=
  Orbit.occurrence Paint.Plates.plans h

theorem avoid (ho : Occurs l) (hn : ¬Standard l) (r : Nat) :
    hit l r=false :=
  Orbit.avoidance Paint.Plates.plans ho hn r

theorem contacts (ho : Occurs l) (h : hit l j=true) :
    hit l r=true ↔ r%104=j%104 :=
  Orbit.residue Paint.Plates.plans ho h

theorem possible_exact : possible l=true ↔ Occurs l :=
  Orbit.possible_iff Paint.Plates.plans

theorem literal (h : hit (Gate.project w) r=true) :
    checkConsistentWord w.length (atBit w)=true ↔
      0<w.length ∧ 104∣w.length ∧ w=Gate.turns w.length (phase r) :=
  Orbit.word Paint.Plates.plans h

theorem test_exact (P : Nat) (f : Nat → Bool) :
    test P f=checkConsistentWord P f :=
  Orbit.test_eq Paint.Plates.plans P f

theorem timed (hv : v.Legit) (h : Pattern v T l) (he : scan l=some j) :
    let t := T+wait92 j
    ∃ u, DiagonalDrift u ∧ HighwayFrom v.s (t+2291) 104 u ∧
      StandardHighwayFrom v.s (t+2300) u :=
  Orbit.onset Paint.Plates.plans hv h he

theorem deadline (hv : v.Legit) (hl : 0<l.length)
    (h : Pattern v T l) (hh : hit l r=true) :
    ∃ U u, U≤T+2394 ∧ DiagonalDrift u ∧ HighwayFrom v.s U 104 u ∧
      StandardHighwayFrom v.s (U+9) u :=
  Orbit.deadline Paint.Plates.plans hv hl h hh

theorem by_masks : ConsistentWordsAreStandard ↔ Unavoidable :=
  Orbit.reduction Paint.Plates.plans

theorem by_words : ConsistentWordsAreStandard ↔ Geometric :=
  Orbit.geometric Paint.Plates.plans

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.signature
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.mask
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.avoid
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.contacts
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.possible_exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.literal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.test_exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.timed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.deadline
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.by_masks
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Orbit.Certified.by_words
