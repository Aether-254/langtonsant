import RibbonPredict

/-!
# A two-bit directional change tag on historical rectangles
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

/-- Signed historical fronts. West and south are negatives of the lower coordinates. -/
abbrev Survey := Direction → Int

def survey (s : State) (a b c d : Int) (t : Nat) : Survey :=
  fun q => front s a b c d q t

namespace Survey

def stamp (f : Survey) : Fin 4 :=
  let v := (f .west+2*f .north+3*f .south)%4
  ⟨v.toNat, by dsimp [v];omega⟩

def code : Direction → Nat
  | .east => 0
  | .west => 1
  | .north => 2
  | .south => 3

def decode : Nat → Direction
  | 0 => .east
  | 1 => .west
  | 2 => .north
  | _ => .south

theorem decode_code (q : Direction) : decode (code q)=q := by cases q <;> rfl

/-- The new frame and two bits from the previous frame suffice at a marked step. -/
def bearing (f : Survey) (tag : Fin 4) : Direction :=
  decode ((f.stamp.val+4-tag.val)%4)

variable {s : State} {a b c d : Int} {t : Nat}

theorem advance (h : record s a b c d t=true) (q : Direction) :
    survey s a b c d (t+1) q=survey s a b c d t q+
      (if (run s (t+1)).dir=q then 1 else 0) := by
  unfold survey
  rw [front_step]
  by_cases he : (run s (t+1)).dir=q
  · rw [ite_eq_left he]
    obtain ⟨r,hr⟩ := mark.mp h
    have er : r=q := (grows hr).symm.trans he
    subst r
    have hh : (run s (t+1)).pos=move (run s t).pos q := by rw [←he];rfl
    have ha : along q (run s (t+1)).pos=along q (run s t).pos+1 := by
      rw [hh]
      cases q <;> simp only [move,along] <;> omega
    have := front_head s a b c d q t
    omega
  have hn : ¬ front s a b c d q t < along q (run s (t+1)).pos := fun z => he (grows z)
  rw [ite_eq_right he]
  omega

theorem direction (h : record s a b c d t=true) :
    (survey s a b c d (t+1)).bearing (survey s a b c d t).stamp=(run s (t+1)).dir := by
  rw [bearing,←decode_code (run s (t+1)).dir]
  apply congrArg decode
  simp only [stamp,advance h]
  cases (run s (t+1)).dir <;> simp [code] <;> omega

end Survey

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.decode_code
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.advance
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.direction
