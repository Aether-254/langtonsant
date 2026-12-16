import BookTest

/-!
# Executable phase, period and first-seed interfaces
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

variable (b : Book) {l w : List Bool} {P r k : Nat}

def readWords (l : List Bool) := (b.scan l).map (shortAt (shrink l))
def times (l : List Bool) := (b.scan l).map fun z => tick (half (shrink l).length) z.2

theorem readWords_eq (l : List Bool) : b.readWords l=b.words l := by
  rw [readWords,b.scan_eq];rfl

theorem times_eq (l : List Bool) : b.times l=b.periods l := by
  rw [times,b.scan_eq,periods,words,List.map_map]
  apply List.map_congr_left
  rintro ⟨r,k⟩ _
  simp only [Function.comp_apply,shortAt,phase_size,panel_size]

theorem readWords_iff : w∈b.readWords l ↔ Joint l w := by
  rw [b.readWords_eq,b.words_iff]

theorem times_iff : P∈b.times l ↔ OccursWith l P := by
  rw [b.times_eq,b.periods_iff]

theorem find_iff (l : List Bool) : (b.find l).isSome=true ↔ Occurs l := by
  rw [b.find_eq,←b.occurs_iff,periods,words]
  generalize b.stock (shrink l)=xs
  cases xs <;> simp

theorem find_mem (h : b.find l=some (r,k)) : (r,k)∈b.stock (shrink l) := by
  rw [b.find_eq] at h
  generalize b.stock (shrink l)=xs at *
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.head?_cons,Option.some.injEq] at h
    exact h ▸ List.mem_cons_self

theorem witness (h : (r,k)∈b.scan l) :
    let m := shrink l
    let p := half m.length
    let f := seed p (fee m) r
    let P := tick p k
    let w := vector f.toState 0 P
    0<k ∧ k≤b.ceiling m ∧ (∃ z<b.card m, b.decode m z=r) ∧
      0<l.length ∧ (boxed f).Legit ∧ Pattern (boxed f) (P+(2*p-anchor m-1)) l ∧
      HighwayFrom f.toState 0 P w ∧ RootWord.LeastReadPeriod P (readColor f.toState) ∧
      Minimal f.toState P := by
  rw [b.scan_eq] at h
  obtain ⟨hp,hz⟩ := stock_iff.mp h
  exact ⟨(pool_sound hp).2.1,b.all_hits hp,hz,pool_witness hp⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.readWords_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.times_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.readWords_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.times_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.find_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.find_mem
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.witness
