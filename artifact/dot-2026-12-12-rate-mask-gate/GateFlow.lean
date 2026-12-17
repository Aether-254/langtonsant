import RapidShift
import AuditBlock

/-!
# Two sequential laps without random read indexing or historical tick lists
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

open Span Gauge

def strip (a : Stencil.Trace) : Stencil.Trace := { a with marks:=[] }

def flash (a : Stencil.Trace) (b : Bool) :=
  Stencil.beyond a (move a.pos (turn b a.dir))

def step (a : Stencil.Trace) (b : Bool) := strip (Stencil.advance a 0 b)

/-- First pass, ignoring the marks altogether. -/
def load : List Bool → Stencil.Trace → Stencil.Trace
  | [],a => a
  | b::bs,a => load bs (step a b)

/-- Second pass: prepend a bit on each iteration and reverse only once. -/
def gather : List Bool → Stencil.Trace → List Bool → List Bool
  | [],_,acc => acc.reverse
  | b::bs,a,acc => gather bs (step a b) (flash a b::acc)

def project (w : List Bool) := gather w (load w (Stencil.origin .east)) []

/-- A contiguous piece of the cyclic read stream, beginning at n. -/
def Piece (w xs : List Bool) (n : Nat) :=
  ∀ i, i<xs.length → xs[i]?.getD false=atBit w (n+i)

variable {w xs : List Bool} {b : Bool} {n : Nat}

theorem Piece.split (h : Piece w (b::xs) n) : b=atBit w n ∧ Piece w xs (n+1) := by
  refine ⟨h 0 (by simp),?_⟩
  intro i hi
  have hp := h (i+1) (by simpa)
  rw [List.getElem?_cons_succ,show n+(i+1)=n+1+i by omega] at hp
  exact hp

theorem origin (w : List Bool) : Piece w w 0 := by
  intro i hi
  rw [atBit,Nat.zero_add,Nat.mod_eq_of_lt hi]

theorem again (w : List Bool) : Piece w w w.length := by
  intro i hi
  rw [Nat.add_comm,cyclic]
  exact (origin w i hi).trans (by rw [Nat.zero_add])

theorem advance (w : List Bool) (n : Nat) :
    step (strip (follow w n)) (atBit w n)=strip (follow w (n+1)) := rfl

theorem front (w : List Bool) (n : Nat) :
    flash (strip (follow w n)) (atBit w n)=sight w n := rfl

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.Piece.split
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.origin
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.again
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.advance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.front
