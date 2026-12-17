import FitRecord

/-!
# Erase a finite list of observations with the least possible padding
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

/-- Maximum level among baseline marks requested to read zero on d.
Nonrecords impose no condition. -/
def peak (s : State) (z : Box) (d : Direction) : List Nat → Int
  | [] => wall z d
  | i::is => if bit s z i=true ∧ side s i=d then
      max (entry s i) (peak s z d is) else peak s z d is

def pad (s : State) (z : Box) (off : List Nat) : Box :=
  ⟨-peak s z .west off,peak s z .east off,-peak s z .south off,peak s z .north off⟩

variable {s : State} {z p : Box} {off : List Nat}

theorem wall_pad (s : State) (z : Box) (off : List Nat) (d : Direction) :
    wall (pad s z off) d=peak s z d off := by
  cases d <;> simp [wall,pad]

theorem peak_le (s : State) (z : Box) (d : Direction) (off : List Nat) (q : Int) :
    peak s z d off≤q ↔ wall z d≤q ∧
      ∀ i ∈ off, bit s z i=true → side s i=d → entry s i≤q := by
  induction off with
  | nil => simp [peak]
  | cons i is ih =>
    rw [peak,List.forall_mem_cons]
    by_cases h : bit s z i=true ∧ side s i=d
    · rw [ite_eq_left h,Int.max_le,ih]
      simp only [h.1,h.2,forall_const]
      exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩
    rw [ite_eq_right h,ih]
    exact ⟨fun ⟨a,b⟩ => ⟨a,(fun h₁ h₂ => False.elim (h ⟨h₁,h₂⟩)),b⟩,
      fun ⟨a,_,b⟩ => ⟨a,b⟩⟩

theorem pad_iff : Covers p (pad s z off) ↔
    Covers p z ∧ ∀ i ∈ off, bit s p i=false := by
  simp only [covers_iff,wall_pad,peak_le]
  constructor
  · intro h
    have g := covers_iff.mpr (fun d => (h d).1)
    exact ⟨fun d => (h d).1,fun i hi => (erase s g i).mpr
      (fun hb => (h (side s i)).2 i hi hb rfl)⟩
  rintro ⟨g,h⟩ d
  refine ⟨g d,?_⟩
  rintro i hi hb rfl
  exact (erase s (covers_iff.mpr g) i).mp (h i hi) hb

theorem padded (s : State) (z : Box) (off : List Nat) :
    Covers (pad s z off) z ∧ ∀ i ∈ off, bit s (pad s z off) i=false :=
  pad_iff.mp (Grid.covers_self _)

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.wall_pad
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.peak_le
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.pad_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.padded
