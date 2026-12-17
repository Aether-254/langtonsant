import ClassPhase

/-!
# Literal spelling, including repetitions; no primitive-root computation
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

def expected (i : Nat) : Bool :=
  decide (i%104=4 ∨ i%104=37 ∨ i%104=47 ∨ i%104=94)

def spelling (n j : Nat) := (List.range n).map (fun i => expected (j+i))

variable {l : List Bool} {j n : Nat}

theorem bit (i : Nat) : atBit base i=expected i := by
  apply Bool.eq_iff_iff.mpr
  rw [pulse,expected,decide_eq_true_iff];rfl

theorem size_spelling (n j : Nat) : (spelling n j).length=n := by simp [spelling]

theorem coord (h : shrink l=reroot base j) (i : Nat) :
    atBit l i=expected (j+i) := by
  rw [←shrink_bits l,h,reroot_bits prime.1]
  exact bit _

theorem positive (h : shrink l=reroot base j) : 0<l.length := by
  rw [←shrink_size,h,phase_size,size];decide

theorem multiple (h : shrink l=reroot base j) : 104∣l.length := by
  have hd := root_dvd (positive h)
  rwa [←shrink_length (positive h),h,phase_size,size] at hd

theorem spell (h : shrink l=reroot base j) : l=spelling l.length j := by
  refine List.ext_getElem (size_spelling _ _).symm (fun i hi hi' => ?_)
  have hb := coord h i
  rw [atBit,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi] at hb
  unfold spelling at hi' ⊢
  rw [List.getElem_map,List.getElem_range]
  exact hb

theorem decode (hn : 0<n) (hd : 104∣n) (j : Nat) :
    shrink (spelling n j)=reroot base j := by
  have hp : 0<(spelling n j).length := by rwa [size_spelling]
  apply Gauge.literal (shrink_primitive hp) (prime.rerooted _)
  rw [shrink_bits,reroot_bits prime.1]
  funext i
  have hi : i%n<(spelling n j).length := by rw [size_spelling];exact Nat.mod_lt _ hn
  rw [atBit,size_spelling,List.getElem?_eq_getElem hi]
  change (spelling n j)[i%n]=atBit base (j+i)
  unfold spelling at hi ⊢
  rw [List.getElem_map,List.getElem_range,bit]
  have he : (j+i%n)%104=(j+i)%104 := by
    rw [←Nat.add_mod_mod j (i%n),Nat.mod_mod_of_dvd _ hd,Nat.add_mod_mod]
  simp only [expected,he]

theorem literal :
    shrink l=reroot base j ↔ 0<l.length ∧ 104∣l.length ∧ l=spelling l.length j := by
  refine ⟨fun h => ⟨positive h,multiple h,spell h⟩,?_⟩
  rintro ⟨hn,hd,he⟩
  exact (congrArg shrink he).trans (decode hn hd j)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.bit
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.size_spelling
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.coord
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.positive
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.multiple
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.spell
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.decode
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.literal
