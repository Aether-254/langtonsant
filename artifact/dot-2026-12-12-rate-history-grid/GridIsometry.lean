import GridSplit
import HistoryCount

/-!
# The exact isometry for *untagged* record windows
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

/-- Departure bits T through T+n−1. -/
def readout (s : State) (p : Box) (T n : Nat) : List Bool :=
  (List.range n).map (fun i => bit s p (T+i))

/-- For equal-length words this is ordinary Hamming distance. Missing
entries, if any, are compared as a distinct letter. -/
def hamming (u v : List Bool) : Nat :=
  ((List.range (max u.length v.length)).filter (fun i => u[i]? != v[i]?)).length

variable {s : State} {p q z : Box} {T n : Nat}

theorem readout_length (s : State) (p : Box) (T n : Nat) :
    (readout s p T n).length=n := by
  simp [readout]

theorem hamming_eq (s : State) (p q : Box) (T n : Nat) :
    hamming (readout s p T n) (readout s q T n)=(defects s p q T n).length := by
  unfold hamming defects
  rw [readout_length,readout_length,Nat.max_self]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have h := List.mem_range.mp hi
  simp [readout,List.getElem?_range h]
  cases bit s p (T+i) <;> cases bit s q (T+i) <;> rfl

theorem same_iff (s : State) (p q : Box) (T n : Nat) :
    readout s p T n=readout s q T n ↔ (defects s p q T n).length=0 := by
  rw [List.length_eq_zero_iff,defects,List.filter_eq_nil_iff,
    readout,readout,List.map_inj_left]
  simp

theorem isometry (s : State) (hp : Covers p z) (hq : Covers q z) (T n : Nat) :
    hamming (readout s p T n) (readout s q T n)=
      gap (effective s z T n p) (effective s z T n q) := by
  rw [hamming_eq,defects_eq s hp hq]

theorem congruent (s : State) (hp : Covers p z) (hq : Covers q z) (T n : Nat) :
    readout s p T n=readout s q T n ↔ effective s z T n p=effective s z T n q := by
  rw [same_iff,defects_eq s hp hq,gap_zero]

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.readout_length
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.hamming_eq
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.same_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.isometry
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.congruent
