import CapstanFront

/-!
# Disjoint outward steps in both directions

The same time cannot pay both outward bills. An exact
signed-distance and heading-phase identity charges the two
sides jointly and retains the final inward correction.
-/
namespace LangtonsAnt.Foreland.Capstan
open Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def phase (s : State) : Nat := if s.dir.horizontal then 1 else 0

theorem separate (u v c : Int) : press u v c+press (-u) (-v) (-c)≤1 := by
  unfold press;split <;> split <;> omega

theorem nonoverlap (s : State) (n : Nat) :
    tick s s.pos.1 n + tick (back s) (back s).pos.1 n ≤ 1 := by
  rw [tick,tick,reversed,reversed]
  exact separate _ _ _

theorem horizontal (u v c : Int) (w : v=u+1 ∨ v=u-1) :
    4*(press u v c+press (-u) (-v) (-c))+2*(u-c).natAbs =
      2+2*(v-c).natAbs := by
  unfold press;split <;> split <;> omega

theorem step_clock (s : State) (c : Int) :
    4*(press s.pos.1 (step s).pos.1 c + press (-s.pos.1) (-(step s).pos.1) (-c)) +
      2*(s.pos.1-c).natAbs + phase s =
    1+2*((step s).pos.1-c).natAbs + phase (step s) := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp only [phase,step,turn,hc,hd,Direction.horizontal,Direction.left,
      Direction.right,move,Bool.false_eq_true,↓reduceIte] <;>
    first
    | (have h := horizontal s.pos.1 (s.pos.1+1) c (.inl rfl);omega)
    | (have h := horizontal s.pos.1 (s.pos.1-1) c (.inr rfl);omega)
    | (simp [press] <;> omega)

theorem joint (s : State) (N : Nat) :
    4*(flux s s.pos.1 N+flux (back s) (back s).pos.1 N) + phase s =
    N+2*(x s N-s.pos.1).natAbs + phase (run s N) := by
  induction N with
  | zero => simp [flux,x]
  | succ n ih =>
    have z := step_clock (run s n) s.pos.1
    rw [←run_succ] at z
    rw [flux,flux,tick,tick,reversed,reversed]
    rw [show (back s).pos.1= -s.pos.1 by rfl] at *
    unfold x at *
    omega

#print axioms separate
#print axioms nonoverlap
#print axioms horizontal
#print axioms step_clock
#print axioms joint
end LangtonsAnt.Foreland.Capstan
