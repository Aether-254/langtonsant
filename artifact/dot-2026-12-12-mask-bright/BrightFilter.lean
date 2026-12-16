import BrightMarks

/-!
# Subtracting only new, distinct positions from the causal transcript
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

def live (m : List Bool) := Causal.visible (half m.length) (fee m)
def extra (m : List Bool) := (live m).filter (fun i => (fixed m).contains i)
def remain (m : List Bool) := free (fixed m) (live m)
def saving (m : List Bool) := (extra m).length
def exponent (m : List Bool) := (remain m).length
def card (m : List Bool) := 2^exponent m

theorem filter_distinct {xs : List Nat} (h : xs.Nodup) (f : Nat → Bool) :
    (xs.filter f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    obtain ⟨hn,hh⟩ := List.nodup_cons.mp h
    rw [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hi => hn (List.mem_filter.mp hi).1,ih hh⟩
    exact ih hh

theorem extra_nodup (m : List Bool) : (extra m).Nodup :=
  filter_distinct (filter_distinct List.nodup_range _) _

theorem fixed_nodup (m : List Bool) : (fixed m).Nodup :=
  filter_distinct List.nodup_range _

theorem split_length (hs xs : List Nat) :
    (free hs xs).length+(xs.filter (fun i => hs.contains i)).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold free at *
    by_cases h : i∈hs <;> simp [h] at ih ⊢ <;> omega

variable {m : List Bool} {i : Nat}

theorem extra_iff :
    i∈extra m ↔ i<panelSize m ∧ i∉Causal.holesAll (half m.length) (fee m) ∧
      ∃ j, mark m j=true ∧ (i=j ∨ i=j+1) := by
  simp only [extra,live,Causal.visible,free,List.mem_filter,List.contains_iff_mem,
    List.mem_range,fixed_iff]
  simp [panelSize,and_assoc,and_left_comm,and_comm]

theorem length_eq (m : List Bool) :
    exponent m+saving m=Causal.bits (half m.length) (fee m) := by
  have h := split_length (fixed m) (live m)
  rw [←Causal.visible_size]
  exact h

theorem factor (m : List Bool) : card m*2^saving m=Causal.book.card m := by
  rw [card,←Nat.pow_add,length_eq]
  rfl

theorem no_more (m : List Bool) : card m≤Causal.book.card m := by
  rw [←factor]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.filter_distinct
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.extra_nodup
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.fixed_nodup
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.split_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.extra_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.length_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.factor
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.no_more
