import GateScreen

/-!
# Drop-in gate for arbitrary functions sampled on their first P positions
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

def input (P : Nat) (f : Nat → Bool) := (List.range P).map f

def check (P : Nat) (f : Nat → Bool) := screen (input P f)

variable {P j : Nat} {f : Nat → Bool}

theorem length (P : Nat) (f : Nat → Bool) : (input P f).length=P := by simp [input]

theorem sample (i : Nat) (hi : i<P) :
    atBit (input P f) i=f i := by
  rw [atBit,length,Nat.mod_eq_of_lt hi,input,List.getElem?_map,List.getElem?_range hi]
  rfl

theorem respects (P : Nat) (f : Nat → Bool) :
    checkConsistentWord (input P f).length (atBit (input P f))=checkConsistentWord P f := by
  apply Bool.eq_iff_iff.mpr
  rw [length,checkConsistentWord_iff,checkConsistentWord_iff]
  exact ⟨fun h => h.congr sample,fun h => h.congr (fun _ hi => (sample _ hi).symm)⟩

theorem equivalent (proof : Rapid.Lock) (P : Nat) (f : Nat → Bool) :
    check P f=checkConsistentWord P f :=
  (same proof _).trans (respects P f)

theorem literal_iff :
    input P f=turns P j ↔ ∀ i<P, f i=certifiedColor (j+i) := by
  constructor
  · intro h i hi
    have he := congrArg (fun xs : List Bool => xs[i]?) h
    simp only [input,turns,List.getElem?_map,List.getElem?_range hi,Option.map_some,
      Option.some.injEq] at he
    exact he
  intro h
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

theorem diagnose (proof : Rapid.Lock) (hs : scan (project (input P f))=some j) :
    checkConsistentWord P f=true ↔ ∀ i<P, f i=certifiedColor (j+i) := by
  rw [←respects P f,compare proof hs,length,literal_iff]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.sample
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.respects
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.equivalent
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.literal_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.diagnose
