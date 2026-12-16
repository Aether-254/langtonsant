import EdgePump

/-! The two raw endpoint levels have zero credit: a horizontal or
vertical edge towards the interior there has zero traversals. -/
namespace LangtonsAnt.Oblique.Flow
open DiagonalStrip

variable {s : State} {A B Y : Int} {a b W T : Nat} {L : Int}

theorem moved (s : State) (i : Nat) :
    0 < count s (run s i).pos (run s (i+1)).pos (i+1) := by
  rw [count_succ,ite_eq_left (show uses s (run s i).pos (run s (i+1)).pos i from .inl ⟨rfl,rfl⟩)]
  omega

theorem Window.trim (w : Window s A B Y 16) (ha : Y%2=axisParity s) :
    Sill s (A+1) (B-1) Y := by
  have := w.west
  refine ⟨⟨by omega,fun p h k => w.white p (by omega) (by omega),?_⟩,ha⟩
  intro i hl hr
  have h := w.span i (by omega) (by omega)
  have hstep := x_step_bounds s i
  have hnext := w.span (i+1) (by omega) (by omega)
  have hpos := moved s i
  have hm : (run s (i+1)).pos=move (run s i).pos (run s (i+1)).dir := rfl
  rw [hm] at hnext hpos
  by_cases hlo : weight (run s i).pos = Y
  · have hu : upperColor s (run s i).pos = true := by
      unfold upperColor;exact decide_eq_true (by omega)
    have hh := w.edge false 0 (run s i).pos (i+1) (by omega) (by omega)
      (by simp only [depth,Bool.false_eq_true,ite_false];omega)
    rw [hu] at hh
    change count s _ (move _ .north) (i+1) ≤ 0 ∧ count s _ (move _ .east) (i+1) ≤ 0 at hh
    cases hd : (run s (i+1)).dir <;> rw [hd] at hnext hpos <;>
      first | omega | (simp only [weight,move] at hlo hnext;omega)
  by_cases hup : weight (run s i).pos = Y+16
  · have hu : upperColor s (run s i).pos = true := by
      unfold upperColor;exact decide_eq_true (by omega)
    have hh := w.edge true 0 (run s i).pos (i+1) (by omega) (by omega)
      (by simp only [depth,ite_true];omega)
    rw [hu] at hh
    change count s _ (move _ .south) (i+1) ≤ 0 ∧ count s _ (move _ .west) (i+1) ≤ 0 at hh
    cases hd : (run s (i+1)).dir <;> rw [hd] at hnext hpos <;>
      first | omega | (simp only [weight,move] at hup hnext;omega)
  omega

def reachFor (rate : Nat → Nat) : Nat := limitFor rate + 16
def reachLength := reachFor costAt

theorem Window.short_for {rate : Nat → Nat} (w : Window s A B Y 16)
    (hc : Controls rate) (ha : Y%2=axisParity s)
    (f : ∀ p : Point, A ≤ p.1 → s.board p=false) (he : EscapesEast s)
    (h : Tube s T a b L W) (hn : a ≠ b) : B < A+(reachFor rate:Int) := by
  have := (w.trim ha).short_for hc (fun p hp => f p (by omega)) he h hn
  unfold reachFor
  omega

theorem Window.short (w : Window s A B Y 16) (hb : Budgets) (ha : Y%2=axisParity s)
    (f : ∀ p : Point, A ≤ p.1 → s.board p=false) (he : EscapesEast s)
    (h : Tube s T a b L W) (hn : a ≠ b) : B < A+(reachLength:Int) :=
  w.short_for hb.controls ha f he h hn

#print axioms Window.trim
#print axioms Window.short
end LangtonsAnt.Oblique.Flow
