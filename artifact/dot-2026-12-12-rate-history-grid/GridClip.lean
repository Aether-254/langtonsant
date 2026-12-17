import HistoryHull

/-!
# Clipping to the four integer intervals between nested front tuples
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

/-- A tuple between the inner and outer historical rectangles. -/
def Cell (a b p : Box) : Prop := Covers p a ∧ Covers b p

/-- West and south are ordered in the opposite direction from east
    and north. The outer rectangle b contains the inner rectangle a. -/
def clip (a b p : Box) : Box :=
  ⟨max (min p.a a.a) b.a,min (max p.b a.b) b.b,
    max (min p.c a.c) b.c,min (max p.d a.d) b.d⟩

variable {a b p q : Box}

theorem clipped (h : Covers b a) (p : Box) : Cell a b (clip a b p) := by
  dsimp only [Cell,Covers,clip] at *
  omega

theorem fixed (h : Cell a b p) : clip a b p=p := by
  cases p
  dsimp only [Cell,Covers] at h
  simp only [clip,Box.mk.injEq]
  omega

theorem split (x y t : Int) :
    (x-y).natAbs=(min x t-min y t).natAbs+(max x t-max y t).natAbs := by
  omega

theorem lower {x y : Int} (h : y≤x) (u v : Int) :
    (min u x-min v x).natAbs =
      (max (min u x) y-max (min v x) y).natAbs+(min u y-min v y).natAbs := by
  rw [split _ _ y,show min (min u x) y=min u y by omega,
    show min (min v x) y=min v y by omega,Nat.add_comm]

theorem upper {x y : Int} (h : x≤y) (u v : Int) :
    (max u x-max v x).natAbs =
      (min (max u x) y-min (max v x) y).natAbs+(max u y-max v y).natAbs := by
  rw [split _ _ y,show max (max u x) y=max u y by omega,
    show max (max v x) y=max v y by omega]

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.clipped
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.fixed
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.split
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.lower
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.upper
