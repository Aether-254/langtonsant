import FitWall

/-!
# A baseline record imposes one scalar inequality
-/
namespace LangtonsAnt.FinitePassage.Span.History.Fit

variable {s : State} {z p q : Box} {i j t : Nat}

theorem mark (s : State) (z : Box) (t : Nat) :
    bit s z t=true ↔ wall (fronts s z t) (side s t)<entry s t := by
  have hx := head s z.a z.b t
  have hy := head (rotateState .east s) z.c z.d t
  rw [rotate_run] at hy
  change westEnd (rotateState .east s) z.c t≤(run s t).pos.2 ∧
      (run s t).pos.2≤eastEnd (rotateState .east s) z.d t at hy
  have hm : (run s (t+1)).pos=move (run s t).pos (run s (t+1)).dir := rfl
  simp only [bit,record,newColumn,Bool.or_eq_true,decide_eq_true_eq,rotate_run,
    entry,side,Grid.point,fronts]
  change ((move (run s t).pos (run s (t+1)).dir).1 < _ ∨
      _ < (move (run s t).pos (run s (t+1)).dir).1) ∨
      ((move (run s t).pos (run s (t+1)).dir).2 < _ ∨
      _ < (move (run s t).pos (run s (t+1)).dir).2) ↔ _
  rw [hm]
  cases (run s (t+1)).dir <;> dsimp only [move,wall] <;> omega

theorem keep (s : State) (h : Covers p z) (t : Nat) :
    bit s p t=true ↔ bit s z t=true ∧ wall p (side s t)<entry s t := by
  rw [mark,mark,rewatch s h,wall_hull]
  omega

theorem erase (s : State) (h : Covers p z) (t : Nat) :
    bit s p t=false ↔ (bit s z t=true → entry s t≤wall p (side s t)) := by
  rw [←Bool.not_eq_true,keep s h]
  cases bit s z t <;> simp

theorem untouched (h : Covers p z) (e : bit s z t=false) : bit s p t=false :=
  (erase s h t).mpr (by simp [e])

theorem ordered (hi : bit s z i=true) (hj : bit s z j=true)
    (d : side s i=side s j) : entry s i<entry s j ↔ i<j := by
  rw [mark] at hi hj
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with g|g|g
    · exact g
    · subst j;omega
    have hh : entry s j≤wall (fronts s z i) (side s j) := paid z g
    rw [d] at hi
    omega
  intro h
  have hh : entry s i≤wall (fronts s z j) (side s i) := paid z h
  rw [d] at hh
  omega

end LangtonsAnt.FinitePassage.Span.History.Fit

#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.mark
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.keep
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.erase
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.untouched
#print axioms LangtonsAnt.FinitePassage.Span.History.Fit.ordered
