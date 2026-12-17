import HistoryEdge

/-!
# Projection to one signed axis of the actual ant
-/
namespace LangtonsAnt.FinitePassage.Span.History

def axis (s : State) (a b c d : Int) (t : Nat) :=
  apart (westEnd s a t) (eastEnd s b t) (westEnd s c t) (eastEnd s d t)

theorem low_step (s : State) (a : Int) (t : Nat) :
    westEnd s a (t+1)=min (westEnd s a t) (run s (t+1)).pos.1 := by
  unfold westEnd;rw [edge];omega

theorem high_step (s : State) (b : Int) (t : Nat) :
    eastEnd s b (t+1)=max (eastEnd s b t) (run s (t+1)).pos.1 := by
  unfold eastEnd;rw [edge]

theorem axis_step (s : State) (a b c d : Int) (t : Nat) :
    axis s a b c d t = axis s a b c d (t+1)+
      charge (newColumn s a b t) (newColumn s c d t) := by
  unfold axis newColumn
  rw [low_step,high_step,low_step,high_step]
  apply step (head s a b t) (head s c d t)
  change (run s t).pos.1-1≤(move (run s t).pos (run s (t+1)).dir).1 ∧
    (move (run s t).pos (run s (t+1)).dir).1≤(run s t).pos.1+1
  cases (run s (t+1)).dir <;> simp [move] <;> omega

theorem still {s : State} {t : Nat} (h : (run s (t+1)).pos.1=(run s t).pos.1) (a b : Int) :
    newColumn s a b t=false := by
  have hh := head s a b t
  rw [newColumn,decide_eq_false_iff_not,h]
  omega

theorem resting (s : State) (t : Nat) :
    (∀ a b, newColumn s a b t=false) ∨
    (∀ a b, newColumn (rotateState .east s) a b t=false) := by
  have hs : (run s (t+1)).pos.1=(run s t).pos.1 ∨
      (run s (t+1)).pos.2=(run s t).pos.2 := by
    change (move (run s t).pos (run s (t+1)).dir).1=_ ∨
      (move (run s t).pos (run s (t+1)).dir).2=_
    cases (run s (t+1)).dir <;> simp [move]
  rcases hs with hx|hy
  · exact .inl (still hx)
  right;apply still
  rw [rotate_run,rotate_run];exact hy

end LangtonsAnt.FinitePassage.Span.History

#print axioms LangtonsAnt.FinitePassage.Span.History.low_step
#print axioms LangtonsAnt.FinitePassage.Span.History.high_step
#print axioms LangtonsAnt.FinitePassage.Span.History.axis_step
#print axioms LangtonsAnt.FinitePassage.Span.History.still
#print axioms LangtonsAnt.FinitePassage.Span.History.resting
