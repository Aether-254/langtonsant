import GridInk

/-!
# Directional coordinates for threshold constraints
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

/-- Increasing a signed wall coordinate enlarges its rectangle. -/
def wall (p : Box) : Direction → Int
  | .north => p.d
  | .east => p.b
  | .south => -p.c
  | .west => -p.a

/-- Direction of the displacement on departure t, i.e. the new heading. -/
def side (s : State) (t : Nat) := (run s (t+1)).dir

/-- Signed level of the arrival in the direction of that step. -/
def entry (s : State) (t : Nat) := wall (Grid.point (run s (t+1)).pos) (side s t)

variable {s : State} {z p q : Box} {t u : Nat}

theorem covers_iff : Covers p q ↔ ∀ d, wall q d≤wall p d := by
  unfold Covers
  constructor
  · intro h d;cases d <;> dsimp only [wall] <;> omega
  intro h
  have hN := h .north
  have hE := h .east
  have hS := h .south
  have hW := h .west
  dsimp only [wall] at hN hE hS hW
  omega

theorem wall_hull (p q : Box) (d : Direction) :
    wall (hull p q) d=max (wall p d) (wall q d) := by
  cases d <;> dsimp only [wall,hull] <;> omega

theorem contains (s : State) (z : Box) (u : Nat) :
    Covers (fronts s z u) (Grid.point (run s u).pos) := by
  have hy := head (rotateState .east s) z.c z.d u
  rw [rotate_run] at hy
  exact ⟨head s z.a z.b u,hy⟩

theorem paid (z : Box) (h : t<u) : entry s t≤wall (fronts s z u) (side s t) :=
  covers_iff.mp ((growing s z h).trans (contains s z (t+1))) _

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.covers_iff
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.wall_hull
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.contains
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.paid
