import RunBound

/-!
# Executable first solution, period roster and ordered read roster
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

open Punch.Bright

def entry (m : List Bool) (z : Nat) : Option (Nat × Nat) :=
  (graph m z).map fun k => (z,k)

def rows (l : List Bool) :=
  let m := shrink l
  (List.range (card m)).filterMap (entry m)

def solve (l : List Bool) :=
  let m := shrink l
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (card m)).findSome? (entry m)
  else none

def periods (l : List Bool) :=
  (rows l).map fun q => tick (half (shrink l).length) q.2

def output (m : List Bool) (q : Nat × Nat) := shortAt m (decode m q.1,q.2)

def reads (l : List Bool) := (rows l).map (output (shrink l))

variable {l m w : List Bool} {z k P : Nat}

theorem entry_iff {y : Nat} : entry (shrink l) z=some (y,k) ↔ z=y ∧ Accept (shrink l) z k := by
  simp only [entry,Option.map_eq_some_iff,graph_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨j,h,hz,rfl⟩;exact ⟨hz,h⟩
  rintro ⟨rfl,h⟩;exact ⟨_,h,rfl,rfl⟩

theorem rows_iff : (z,k)∈rows l ↔ Accept (shrink l) z k := by
  rw [rows,List.mem_filterMap]
  constructor
  · rintro ⟨y,_,he⟩
    obtain ⟨rfl,h⟩ := entry_iff.mp he
    exact h
  exact fun h => ⟨z,List.mem_range.mpr h.bounds.1,entry_iff.mpr ⟨rfl,h⟩⟩

theorem solve_head (l : List Bool) : solve l=(rows l).head? := by
  unfold solve
  dsimp only
  split
  · exact List.head?_filterMap.symm
  next h =>
    have he : rows l=[] := by
      cases hs : rows l with
      | nil => rfl
      | cons q xs =>
        obtain ⟨r,k⟩ := q
        have hx : (r,k)∈rows l := by rw [hs];exact List.mem_cons_self
        obtain ⟨hm,hp,hq,_⟩ := pool_iff.mp (rows_iff.mp hx).pool
        rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
        exact (h ⟨⟨hm,hp⟩,hq⟩).elim
    rw [he];rfl

theorem solve_iff : (solve l).isSome=true ↔ Occurs l := by
  rw [solve_head,Spindle.occurs_iff]
  simp only [←rows_iff]
  cases rows l with
  | nil => simp
  | cons q xs =>
    obtain ⟨z,k⟩ := q
    exact ⟨fun _ => ⟨z,k,List.mem_cons_self⟩,fun _ => rfl⟩

theorem solve_valid (h : solve l=some (z,k)) : Accept (shrink l) z k := by
  rw [solve_head] at h
  rw [←rows_iff]
  generalize rows l=xs at *
  cases xs with
  | nil => contradiction
  | cons q xs =>
    rw [List.head?_cons,Option.some.injEq] at h
    exact h ▸ List.mem_cons_self

theorem periods_iff : P∈periods l ↔ OccursWith l P := by
  rw [periods,List.mem_map,with_iff]
  constructor
  · rintro ⟨⟨z,k⟩,h,rfl⟩;exact ⟨z,k,rows_iff.mp h,rfl⟩
  rintro ⟨z,k,h,rfl⟩
  exact ⟨(z,k),rows_iff.mpr h,rfl⟩

theorem output_eq (h : Accept m z k) : output m (z,k)=label m z k :=
  (word_short h.pool).symm

theorem reads_iff : w∈reads l ↔ Joint l w := by
  rw [reads,List.mem_map,joint_iff]
  constructor
  · rintro ⟨⟨z,k⟩,h,rfl⟩
    exact ⟨z,k,rows_iff.mp h,(output_eq (rows_iff.mp h)).symm⟩
  rintro ⟨z,k,h,rfl⟩
  exact ⟨(z,k),rows_iff.mpr h,output_eq h⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.entry_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.rows_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.solve_head
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.solve_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.solve_valid
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.periods_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.output_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Spindle.Run.reads_iff
