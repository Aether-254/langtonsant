import ForelandAxis
import ForelandRestart

/-!
# Erase the strictly eastern half-plane after a cut

Only the initial colors at sites of the actual query prefix
are needed. A query in the head column itself is retained,
including one on the first update after a restart.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

def x (s : State) (i : Nat) := (run s i).pos.1

def shadow (s : State) : State :=
  { s with board := fun p => if p.1≤s.pos.1 then s.board p else false }

theorem ink (z : Below Prod.fst s N) (l : i<N) :
    (shadow s).board (run s i).pos=s.board (run s i).pos := by
  change (if (run s i).pos.1≤s.pos.1 then _ else false)=_
  split
  · rfl
  next h =>
    cases v : s.board (run s i).pos with
    | false => rfl
    | true => exact False.elim (h (z _ l v))

theorem copy (z : Below Prod.fst s N) (l : i≤N) :
    (run (shadow s) i).pos=(run s i).pos ∧
    (run (shadow s) i).dir=(run s i).dir ∧
    ∀ k<N, (run (shadow s) i).board (run s k).pos=(run s i).board (run s k).pos := by
  induction i with
  | zero => exact ⟨rfl,rfl,fun _ h => ink z h⟩
  | succ i ih =>
    obtain ⟨p,d,w⟩ := ih (by omega)
    simp only [run_succ,step,p,d,w i l,true_and]
    intro k v
    rw [flip,flip,w _ v]

theorem clean (u : EastClock) (z : Below Prod.fst s N) :
    42*(x s N-s.pos.1)≤(N:Int)+321 := by
  have g := u (u:=shadow s) (X:=s.pos.1+1) (by change s.pos.1<_ ;omega)
    (fun p l => by simp [shadow,show ¬p.1≤s.pos.1 by omega]) N
  rw [(copy z (Nat.le_refl _)).1] at g
  unfold x;omega

#print axioms ink
#print axioms copy
#print axioms clean
end LangtonsAnt.Foreland.Plimsoll
