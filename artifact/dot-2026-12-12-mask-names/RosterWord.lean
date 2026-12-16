import RosterDecide

/-!
# Literal ordered read words at a named departure time
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

open RootWord

def Timed (s : State) (T : Nat) (w : List Bool) :=
  ∀ i, readColor s (T+i)=atBit w i

variable {s t : State} {T U P E : Nat} {w : List Bool} {f : Nat → Bool}

theorem read_at (s : State) (T n : Nat) :
    readColor (run s T) n=readColor s (T+n) := by
  unfold readColor
  rw [run_add]

theorem aligned_self (s : State) (T : Nat) : Aligned s (run s T) T :=
  fun i => (read_at s T i).symm

theorem shifted_least (h : LeastReadPeriod P f) (T : Nat) :
    LeastReadPeriod P (fun n => f (T+n)) := by
  refine ⟨h.1,fun n => by dsimp only;rw [←Nat.add_assoc,h.2.1 (T+n)],?_⟩
  intro R hr he
  apply h.2.2 R hr
  apply RootTail.period_of_eventual_period h.1 h.2.1 (N:=T)
  intro n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc]
  exact he i

theorem Timed.minimal (h : Timed s T w) (hw : Primitive w) : Minimal s w.length := by
  have he : readColor (run s T)=atBit w := funext fun n => (read_at _ _ _).trans (h n)
  apply ((aligned_self s T).minimal _).mpr
  apply Check.minimal
  rw [he]
  exact hw

theorem Timed.block (h : Timed s T w) : panel (run s T) w.length=w := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n<w.length
  · rw [panel,List.getElem?_map,List.getElem?_range hn]
    have he := h n
    rw [atBit,Nat.mod_eq_of_lt hn,List.getElem?_eq_getElem hn] at he
    rw [List.getElem?_eq_getElem hn,Option.map_some,read_at,he]
    rfl
  rw [List.getElem?_eq_none (by rw [panel_size];omega),List.getElem?_eq_none (by omega)]

theorem Timed.rotate (h : Timed s T w) (d : Direction) :
    Timed (rotateState d s) T w := fun n => (rotate_readColor _ _ _).trans (h n)

theorem Timed.move (h : Timed s T w) (hw : 0<w.length) (j : Nat) :
    Timed s (T+j) (reroot w j) := by
  intro i
  rw [Nat.add_assoc,h,atBit,atBit,phase_bit hw]

theorem Timed.sync (h : Timed s T w) (ha : Aligned s t U)
    (he : ∃ j, U+E=T+w.length*j) : Timed t E w := by
  obtain ⟨j,hj⟩ := he
  intro i
  rw [←ha,←Nat.add_assoc,hj,Nat.add_right_comm T _ i,Nat.add_assoc,h]
  exact (cyclic w).mul j i

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.read_at
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.aligned_self
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.shifted_least
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Timed.minimal
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Timed.block
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Timed.rotate
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Timed.move
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Timed.sync
