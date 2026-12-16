import KeelLift

/-!
# A delayed launch confined to a diagonal half-plane

The head enters facing east on the line x+y=0. Stay in x+y≥0
up to a west-facing seed. Turn that seed by a half turn: a complete
live strip whose weight ceiling is ≤0 proves x+y≥0 forever.
-/
namespace LangtonsAnt.Pigment.Kite
open Fourteen Seal
set_option maxHeartbeats 750000
variable {s : State} {g f : FiniteState} {n : Nat}

def before (f : FiniteState) : Nat → Bool
  | 0 => true
  | n+1 => before f n && decide (0≤weight (f.run n).pos)

theorem safe (h : before f n=true) :
    ∀ j<n, 0≤weight (run f.toState j).pos := by
  induction n with
  | zero => intro j b;omega
  | succ n ih =>
    rw [before,Bool.and_eq_true,decide_eq_true_eq] at h
    intro j b
    by_cases e : j=n
    · rw [e,←FiniteState.toState_run]
      exact h.2
    exact ih h.1 _ (by omega)

def latch (g : FiniteState) : Bool :=
  let v := g.rotate .south
  decide (weight v.pos≤ -8) && decide (v.dir=.east) && paint v.pos.1 v.pos.2 v.black

theorem entered (h : latch g=true) :
    Track (rotateState .south g.toState) ∧ weight (rotateState .south g.toState).pos≤ -8 := by
  rw [←FiniteState.toState_rotate]
  simp only [latch,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨track_of_seed h.1.2 ?_,h.1.1⟩
  have a : Field (g.rotate .south).toState.board (g.rotate .south).pos.1
      (g.rotate .south).pos.2 (g.rotate .south).black :=
    fun _ _ _ _ => decide_eq_true_iff
  exact (paint_iff a).mp h.2

theorem stays (m : Track (rotateState .south s))
    (y : weight (rotateState .south s).pos≤ -8) (k : Nat) :
    0≤weight (run s k).pos := by
  have c := (seed_stays m.heading m.matches k).2.2.1
  rw [rotate_run] at c
  simp only [weight,rotateState,rotatePoint] at y c ⊢
  omega

theorem protected_run (a : before f n=true) (b : latch (f.run n)=true) :
    ∀ i, 0≤weight (run f.toState i).pos := by
  have h := entered b
  rw [FiniteState.toState_run] at h
  intro i
  by_cases l : i<n
  · exact safe a i l
  obtain ⟨k,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt l)
  rw [run_add]
  exact stays h.1 h.2 k

theorem signal (h : latch (f.run n)=true) :
    Fuse.Signal (run f.toState n) 0 := by
  have a := (entered h).1
  rw [FiniteState.toState_run] at a
  intro j
  have e := a.reads j
  rw [rotate_readColor] at e
  exact e.trans (congrArg hue (Nat.zero_add j).symm)

#print axioms safe
#print axioms entered
#print axioms stays
#print axioms protected_run
#print axioms signal
end LangtonsAnt.Pigment.Kite
