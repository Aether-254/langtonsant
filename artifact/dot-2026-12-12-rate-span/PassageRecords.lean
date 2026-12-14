import PassageHull

/-!
# Counting first entries beyond any of the four historical edges

A tick is recorded exactly when its arrival enlarges one side of the
rectangle. The two axes cannot enlarge simultaneously. Consequently the
number of recorded ticks is the exact increase in the sum of both spans.
-/
namespace LangtonsAnt.FinitePassage.Span
open DiagonalStrip

def newColumn (s : State) (a b : Int) (t : Nat) : Bool :=
  decide ((run s (t+1)).pos.1 < westEnd s a t ∨ eastEnd s b t < (run s (t+1)).pos.1)

def heightSpan (s : State) (c d : Int) (t : Nat) : Nat :=
  width (rotateState .east s) c d t

def extent (s : State) (a b c d : Int) (t : Nat) : Nat :=
  width s a b t + heightSpan s c d t

def record (s : State) (a b c d : Int) (t : Nat) : Bool :=
  newColumn s a b t || newColumn (rotateState .east s) c d t

/-- Offsets of record steps, counting departures at times T,…,T+N−1;
the observed arrivals are at times T+1,…,T+N. -/
def events (s : State) (a b c d : Int) (T N : Nat) : List Nat :=
  (List.range N).filter (fun j => record s a b c d (T+j))

theorem width_step (s : State) (a b : Int) (t : Nat) :
    width s a b (t+1) = width s a b t + if newColumn s a b t then 1 else 0 := by
  have hh := head s a b t
  have ht := x_step_bounds s t
  unfold width newColumn
  have he : eastEnd s b (t+1)=max (eastEnd s b t) (run s (t+1)).pos.1 := by
    unfold eastEnd;rw [edge]
  have hw : westEnd s a (t+1)= -max (-westEnd s a t) (-(run s (t+1)).pos.1) := by
    unfold westEnd;rw [edge,Int.neg_neg]
  rw [he,hw]
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem unchanged (s : State) (a b : Int) (t : Nat)
    (h : (run s (t+1)).pos.1=(run s t).pos.1) : newColumn s a b t=false := by
  have hh := head s a b t
  unfold newColumn
  rw [decide_eq_false_iff_not]
  omega

theorem one_axis (s : State) (a b c d : Int) (t : Nat) :
    newColumn s a b t=false ∨ newColumn (rotateState .east s) c d t=false := by
  have hs : (run s (t+1)).pos.1=(run s t).pos.1 ∨
      (run s (t+1)).pos.2=(run s t).pos.2 := by
    change (move (run s t).pos (run s (t+1)).dir).1=_ ∨
      (move (run s t).pos (run s (t+1)).dir).2=_
    cases (run s (t+1)).dir <;> simp [move]
  rcases hs with hx | hy
  · exact Or.inl (unchanged s a b t hx)
  right; apply unchanged
  rw [rotate_run,rotate_run];exact hy

theorem extent_step (s : State) (a b c d : Int) (t : Nat) :
    extent s a b c d (t+1) = extent s a b c d t + if record s a b c d t then 1 else 0 := by
  unfold extent heightSpan record
  rw [width_step,width_step]
  rcases one_axis s a b c d t with h|h <;> simp [h] <;> omega

theorem event_change (s : State) (a b c d : Int) (T N : Nat) :
    extent s a b c d (T+N) = extent s a b c d T + (events s a b c d T N).length := by
  induction N with
  | zero => simp [events]
  | succ n ih =>
    rw [←Nat.add_assoc T n 1,extent_step,ih]
    unfold events
    rw [List.range_succ,List.filter_append,List.length_append]
    cases h : record s a b c d (T+n) <;> simp [h,Nat.add_assoc]

end LangtonsAnt.FinitePassage.Span

#print axioms LangtonsAnt.FinitePassage.Span.width_step
#print axioms LangtonsAnt.FinitePassage.Span.one_axis
#print axioms LangtonsAnt.FinitePassage.Span.extent_step
#print axioms LangtonsAnt.FinitePassage.Span.event_change
