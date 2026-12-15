import DockOutcome
import DockTail

/-!
# A finite launch check and a bound for all subsequent queries

The incoming heading is east. During the transient stay on or to the
right of the vertical line x=0. At the end turn the whole frame clockwise:
the seal then has heading east. Its live half-strip is bounded *above*
by its y-origin plus three, hence bounded on the left in original
coordinates. No information from x<0 is needed for its continuation.
-/
namespace LangtonsAnt.Pigment.Keel
open Fourteen Dock Seal
set_option maxHeartbeats 800000
variable {s : State} {g f : FiniteState} {n : Nat} {X Y : Int} {p : Point}

def before (f : FiniteState) : Nat → Bool
  | 0 => true
  | n+1 => before f n && decide (0≤(f.run n).pos.1)

theorem safe (h : before f n=true) :
    ∀ j<n, 0≤(run f.toState j).pos.1 := by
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
  let v := g.rotate .east
  decide (v.pos.2≤ -3) && decide (v.dir=.east) && paint v.pos.1 v.pos.2 v.black

theorem entered (h : latch g=true) :
    Track (rotateState .east g.toState) ∧ (rotateState .east g.toState).pos.2≤ -3 := by
  rw [←FiniteState.toState_rotate]
  simp only [latch,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨track_of_seed h.1.2 ?_,h.1.1⟩
  have a : Field (g.rotate .east).toState.board (g.rotate .east).pos.1
      (g.rotate .east).pos.2 (g.rotate .east).black :=
    fun _ _ _ _ => decide_eq_true_iff
  exact (paint_iff a).mp h.2

theorem ceiling (a : SeedLive X (X+Y-2) p) : p.2≤Y+3 := by
  obtain ⟨x,b,t,u⟩ := a
  have k := rise (j:=(weight p-(X+Y-2)).toNat) (by omega)
  unfold weight at k u
  omega

theorem stays (m : Track (rotateState .east s))
    (y : (rotateState .east s).pos.2≤ -3) (k : Nat) : 0≤(run s k).pos.1 := by
  have c := seed_stays m.heading m.matches k
  rw [rotate_run] at c
  have z := ceiling (X:=s.pos.2) (Y:= -s.pos.1) c
  change -s.pos.1≤ -3 at y
  change -(run s k).pos.1≤ -s.pos.1+3 at z
  omega

theorem protected_run (a : before f n=true) (b : latch (f.run n)=true) :
    ∀ i, 0≤(run f.toState i).pos.1 := by
  have h := entered b
  rw [FiniteState.toState_run] at h
  intro i
  by_cases l : i<n
  · exact safe a i l
  obtain ⟨k,rfl⟩ := Nat.le.dest (Nat.le_of_not_lt l)
  rw [run_add]
  exact stays h.1 h.2 k

theorem accepted (b : latch (f.run n)=true) :
    StandardHighwayFrom f.toState (n+102) (2,2) := by
  have h := entered b
  rw [FiniteState.toState_run] at h
  exact Graft.exact_anchor h.1

#print axioms safe
#print axioms entered
#print axioms ceiling
#print axioms stays
#print axioms protected_run
#print axioms accepted
end LangtonsAnt.Pigment.Keel
