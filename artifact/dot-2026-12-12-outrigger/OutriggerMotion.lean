import BallastModel
import FinNorth
import WakeBelow

/-!
# Exact horizontal cost including a one-step overshoot

Measure twice the horizontal chart coordinate less one unit
for a horizontal arrival. This clock can advance at most one
per step, and advances exactly one for a step due east.
-/
namespace LangtonsAnt.Pigment.Ballast
open Palette Inlet Tack
open Cairn (chart)
open Wake (tax)
set_option maxHeartbeats 820000
variable {f : FiniteState} {s : State} {r : Direction} {o p q : Point}
  {K n i j t u v d : Nat} {H : Int}

def pulse (s : State) (r : Direction) (i : Nat) :=
  2*X r (run s i).pos-tax (run (chart s r) i).dir

theorem coordinate (s : State) (r : Direction) (i : Nat) :
    (run (chart s r) i).pos.1=X r (run s i).pos := by
  rw [chart,rotate_run];rfl

theorem toll (s : State) (r : Direction) (i : Nat) :
    2*X r (run s i).pos-1≤pulse s r i ∧ pulse s r i≤2*X r (run s i).pos := by
  unfold pulse tax;split <;> omega

theorem pulse_travel (s : State) (r : Direction) (l : t≤v) :
    pulse s r v-pulse s r t≤(v:Int)-t := by
  have h := Wake.travel (run (chart s r) t) (v-t)
  rw [←run_add,show t+(v-t)=v by omega,coordinate,coordinate] at h
  unfold pulse;omega

theorem east (h : High f u r p) :
    pulse f.toState r u=2*X r p-1 := by
  rw [pulse,h.site.endAt,FinReach.direction h];rfl

theorem last_step (a : High f (v+1) r p) :
    pulse f.toState r (v+1)=pulse f.toState r v+1 := by
  have h := FinReach.direction a
  have m := turn_into (chart f.toState r) v
  rw [h] at m
  have q : ∀ b d, turn b d=.east → tax d=0 := by intro b d;cases b <;> cases d <;> decide
  have w := move_into (chart f.toState r) v
  rw [h] at w
  rw [pulse,pulse,←coordinate,←coordinate,←w,h,q _ _ m]
  simp only [move,show tax .east=1 by rfl]
  omega

#print axioms coordinate
#print axioms toll
#print axioms pulse_travel
#print axioms east
#print axioms last_step
end LangtonsAnt.Pigment.Ballast
