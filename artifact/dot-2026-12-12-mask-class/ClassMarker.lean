import ClassSpelling

/-!
# Direct standard-phase recognizer on every finite binary list
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

/-- The two marked offsets that should be 33 apart, read within the
    first 104 slots. Only a nomination, not evidence for acceptance. -/
def marker (l : List Bool) (j : Nat) :=
  atBit l ((108-j)%104) && atBit l ((141-j)%104)

/-- Recover a phase candidate with a fixed-size probe, then compare
    one entire literal spelling. No root, orbit or graph enumeration. -/
def scan (l : List Bool) : Option Nat :=
  if 0<l.length ∧ 104∣l.length then
    match (List.range 104).find? (marker l) with
    | none => none
    | some j => if l=spelling l.length j then some j else none
  else none

variable {l : List Bool} {j k : Nat}

theorem marker_exact (hj : j<104) (he : shrink l=reroot base j) (hk : k<104) :
    marker l k=true ↔ k=j := by
  rw [marker,coord he,coord he,Bool.and_eq_true,expected,expected,
    decide_eq_true_iff,decide_eq_true_iff]
  omega

theorem found (hj : j<104) (he : shrink l=reroot base j) :
    (List.range 104).find? (marker l)=some j := by
  have ha := (List.find?_isSome (xs:=List.range 104) (p:=marker l)).mpr
    ⟨j,List.mem_range.mpr hj,(marker_exact hj he hj).mpr rfl⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp ha
  have hu := List.mem_range.mp (List.mem_of_find?_eq_some hk)
  exact hk.trans (congrArg some ((marker_exact hj he hu).mp (List.find?_some hk)))

theorem scan_exact :
    scan l=some j ↔ j<104 ∧ shrink l=reroot base j := by
  constructor
  · intro hs
    unfold scan at hs
    split at hs
    · rename_i h
      split at hs
      · contradiction
      rename_i k hk
      split at hs
      · rename_i he
        cases hs
        exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hk),
          literal.mpr ⟨h.1,h.2,he⟩⟩
      contradiction
    contradiction
  rintro ⟨hj,he⟩
  rw [scan,ite_eq_left ⟨positive he,multiple he⟩,found hj he]
  exact ite_eq_left (spell he)

theorem scans (l : List Bool) : (scan l).isSome=true ↔ Standard l := by
  simp only [Option.isSome_iff_exists,scan_exact,Standard]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.marker_exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.found
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.scan_exact
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.scans
