import GridClip

/-!
# What the observer can see is exactly the clipped gap
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

variable {s : State} {p q a b z : Box} {T n : Nat}

theorem split_gap (h : Covers b a) (p q : Box) :
    gap (hull p a) (hull q a)=
      gap (clip a b p) (clip a b q)+gap (hull p b) (hull q b) := by
  dsimp only [gap,apart,hull,clip]
  rw [lower h.1.1,upper h.1.2,lower h.2.1,upper h.2.2]
  ac_rfl

/-- Retain just the threshold distances crossed by this window. -/
def effective (s : State) (z : Box) (T n : Nat) (p : Box) : Box :=
  clip (fronts s z T) (fronts s z (T+n)) p

def Panel (s : State) (z : Box) (T n : Nat) (p : Box) : Prop :=
  Cell (fronts s z T) (fronts s z (T+n)) p

theorem effective_panel (s : State) (z : Box) (T n : Nat) (p : Box) :
    Panel s z T n (effective s z T n p) :=
  clipped (growing s z (Nat.le_add_right T n)) p

theorem Panel.covers (h : Panel s z T n p) : Covers p z :=
  h.1.trans (expands s z T)

theorem Panel.canonical (h : Panel s z T n p) : effective s z T n p=p :=
  fixed h

theorem defects_eq (s : State) (hp : Covers p z) (hq : Covers q z) (T n : Nat) :
    (defects s p q T n).length=gap (effective s z T n p) (effective s z T n q) := by
  have h := window s p q T n
  unfold distance at h
  simp only [rewatch s hp,rewatch s hq] at h
  rw [split_gap (growing s z (Nat.le_add_right T n))] at h
  exact Nat.add_right_cancel h

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.split_gap
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.effective_panel
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Panel.covers
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.Panel.canonical
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.defects_eq
