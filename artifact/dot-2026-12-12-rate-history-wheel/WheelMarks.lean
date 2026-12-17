import WheelLanguage

/-!
# Unique ordered marker pairs of the three standard families
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

/-- Reference phases measured from the standard read alignment. -/
def pulse (i : Nat) : Bool :=
  decide (i%104=4 ∨ i%104=37 ∨ i%104=47 ∨ i%104=94)

def cue : Mode → Nat
  | .full => 4
  | .even => 94
  | .odd => 37

def lag : Mode → Nat
  | .full => 33
  | .even => 14
  | .odd => 10

def Pair (w : Nat → Bool) (d i : Nat) : Prop := w i=true ∧ w (i+d)=true

theorem period : Cycle pulse 104 := by
  intro i
  rw [pulse,pulse,show (i+104)%104=i%104 by omega]

theorem even_marks (j i : Nat) :
    view pulse .even j i=true ↔ (j+i)%104=4 ∨ (j+i)%104=94 := by
  simp only [view,layer,slice,Bool.and_eq_true,pulse,decide_eq_true_eq]
  omega

theorem odd_marks (j i : Nat) :
    view pulse .odd j i=true ↔ (j+i)%104=37 ∨ (j+i)%104=47 := by
  simp only [view,layer,slice,Bool.and_eq_true,pulse,decide_eq_true_eq]
  omega

theorem marker (m : Mode) (j i : Nat) :
    Pair (view pulse m j) (lag m) i ↔ (j+i)%104=cue m := by
  cases m
  · change pulse (j+i)=true ∧ pulse (j+(i+33))=true ↔ (j+i)%104=4
    rw [pulse,pulse,decide_eq_true_eq,decide_eq_true_eq]
    omega
  · simp only [Pair,lag,cue,even_marks]
    omega
  simp only [Pair,lag,cue,odd_marks]
  omega

theorem choose_marker (m : Mode) {j : Nat} (hj : j<104) :
    Pair (view pulse m j) (lag m) (104+cue m-j) := by
  rw [marker]
  have : cue m<104 := by cases m <;> decide
  omega

theorem marked (m : Mode) (j : Nat) (hj : j<104) : Nonempty (view pulse m j) :=
  ⟨_,(choose_marker m hj).1⟩

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.period
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.even_marks
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.odd_marks
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.marker
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.choose_marker
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.marked
