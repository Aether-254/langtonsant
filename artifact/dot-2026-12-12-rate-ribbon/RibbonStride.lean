import RibbonWindow

/-!
# Compass displacement and parity on a timed interval

In two ticks exactly one unit is spent on each compass axis.
The phase of the first step fixes the asymmetric rounding for
an odd number of ticks.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

def stride (d h : Direction) (n : Nat) : Nat :=
  if d.horizontal=h.horizontal then n/2 else (n+1)/2

def Reach (x y : Int) (m : Nat) : Prop :=
  x-(m:Int)≤y ∧ y≤x+(m:Int) ∧ (y-x-(m:Int))%2=0

theorem one_move (p : Point) (d h : Direction) (c : Bool) :
    Reach (along d p) (along d (move p (turn c h))) (stride d h 1) := by
  cases d <;> cases h <;> cases c <;>
    simp [Reach,stride,along,move,turn,Direction.horizontal,Direction.right,Direction.left] <;>
    omega

theorem two_moves (p : Point) (d h : Direction) (c : Bool) :
    along d (move (move p h) (turn c h))=along d p+1 ∨
    along d (move (move p h) (turn c h))=along d p-1 := by
  cases d <;> cases h <;> cases c <;>
    simp [along,move,turn,Direction.right,Direction.left] <;> omega

theorem step_axis (s : State) : (step s).dir.horizontal= !s.dir.horizontal := by
  change (turn (s.board s.pos) s.dir).horizontal=_
  cases s.board s.pos <;> cases s.dir <;> rfl

theorem axis (s : State) (n : Nat) :
    (run s n).dir.horizontal=if n%2=0 then s.dir.horizontal else !s.dir.horizontal := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,step_axis,ih]
    split <;> split <;> first | omega | rfl | exact Bool.not_not _

theorem travel (d : Direction) (s : State) : ∀ n : Nat,
    Reach (along d s.pos) (along d (run s n).pos) (stride d s.dir n)
  | 0 => by simp [Reach,stride]
  | 1 => one_move s.pos d s.dir (s.board s.pos)
  | n+2 => by
    have ih := travel d s n
    have hi : stride d s.dir (n+2)=stride d s.dir n+1 := by
      unfold stride;split <;> omega
    have hh :
        along d (run s (n+2)).pos=along d (run s n).pos+1 ∨
        along d (run s (n+2)).pos=along d (run s n).pos-1 :=
      two_moves (run s n).pos d (run s (n+1)).dir (readColor s (n+1))
    rw [hi]
    unfold Reach at *
    omega

theorem transverse_unit {d e : Direction} {p q : Point} (he : e.horizontal≠d.horizontal)
    (h : Entry.side d p q=1) :
    along e q=along e p+1 ∨ along e q=along e p-1 := by
  cases e <;> cases d <;>
    simp [Direction.horizontal,Entry.side,along] at * <;> omega

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.axis
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.travel
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.transverse_unit
