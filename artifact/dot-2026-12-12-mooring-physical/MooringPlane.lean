import MooringEquality

/-!
# Cancel both axis phases on the same orbit

Rotate the very same board and trajectory through one
quarter turn to price north/south as well as east/west.
The two phase units cancel exactly.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def turnSide (s : State) := rotateState .east s
def along (s : State) (N i j : Nat) :=
  invoice s N (gain s i)+invoice (back s) N (gain (back s) j)

theorem opposite (s : State) : phase s+phase (turnSide s)=1 := by
  cases hd : s.dir <;>
    simp [phase,turnSide,rotateState,rotateDir,hd,Direction.horizontal,Direction.right]

theorem vertical (s : State) (N : Nat) :
    (x (turnSide s) N-(turnSide s).pos.1).natAbs=((run s N).pos.2-s.pos.2).natAbs := by
  rw [turnSide,x,rotate_run];rfl

theorem plane (a : FreshBill) {l : Nat} (p : i≤N) (q : j≤N) (t : k≤N) (u : l≤N) :
    2*(along s N i j+along (turnSide s) N k l) ≤
      N+((run s N).pos.1-s.pos.1).natAbs+((run s N).pos.2-s.pos.2).natAbs := by
  have e := simultaneous (s:=s) a p q
  have f := simultaneous (s:=turnSide s) a t u
  have x₀ := opposite s
  have x₁ := opposite (run s N)
  rw [vertical,show run (turnSide s) N=turnSide (run s N) from rotate_run .east s N] at f
  unfold along
  change _≤N+(x s N-s.pos.1).natAbs+_
  omega

#print axioms opposite
#print axioms vertical
#print axioms plane
end LangtonsAnt.Foreland.Mooring
