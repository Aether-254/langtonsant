import StaircaseLocks

/-!
# No cell is reread on a maximal southeast run

The x−y projection rises by exactly one at every step.
This makes the initial and dynamic reads equal on the whole
prefix and forces a north-facing launch under the minimum cap.
-/
namespace LangtonsAnt.Foreland.Staircase
open Plimsoll Capstan Mooring
set_option maxHeartbeats 800000
variable {s : State} {r n j k : Nat} {p : Point}

def level (p : Point) : Int := p.1-p.2

theorem level_step (s : State) : level (step s).pos≤level s.pos+1 := by
  change level (move s.pos (turn (s.board s.pos) s.dir)) ≤ _
  cases turn (s.board s.pos) s.dir <;> simp [move,level] <;> omega

theorem level_run (s : State) (n : Nat) :
    level (run s n).pos≤level s.pos+n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z := level_step (run s n)
    rw [run_succ]
    omega

theorem fresh (z : level (run s k).pos=level s.pos+k) :
    (run s k).board (run s k).pos=s.board (run s k).pos := by
  apply board_unchanged_of_avoids
  intro j l e
  have p := level_run s j
  rw [e] at p
  omega

theorem Finish.arrives (h : Finish s r) (q : k≤2*r) :
    level (run s k).pos=level s.pos+k := by
  have l := level_run (run s k) (2*r-k)
  rw [←run_add,Nat.add_sub_of_le q,h] at l
  have p := level_run s k
  simp only [atEven,level] at l p ⊢
  omega

theorem Finish.forward (h : Finish s r) (q : k<2*r) :
    let d := turn (s.board (run s k).pos) (run s k).dir
    d=.east ∨ d=.south := by
  have y := h.arrives (show k+1≤2*r from q)
  have e := h.arrives (Nat.le_of_lt q)
  rw [run_succ] at y
  change level (move (run s k).pos (turn ((run s k).board (run s k).pos) (run s k).dir)) =
    level s.pos+((k+1 : Nat) : Int) at y
  rw [fresh e] at y
  dsimp only
  cases z : turn (s.board (run s k).pos) (run s k).dir <;>
    simp only [z,level,move] at e y <;> first | exact .inl rfl | exact .inr rfl | omega

theorem Finish.pale (h : Finish s r) (v : (active s (2*r)).length≤r-1)
    (q : k<2*r) (a : (run s k).pos.1=s.pos.1) :
    s.board (run s k).pos=false := by
  cases z : s.board (run s k).pos with
  | false => rfl
  | true =>
    have e := h.off_start v (active_iff.mpr ⟨⟨k,q,rfl⟩,z⟩)
    omega

theorem Finish.launch (h : Finish s r) (v : (active s (2*r)).length≤r-1)
    (e : 0<r) : s.dir=.north := by
  have u : s.board s.pos=false := h.pale v (show 0<2*r by omega) rfl
  have g := h.forward (show 0<2*r by omega)
  rw [run_zero,u] at g
  cases d : s.dir with
  | north => rfl
  | south => simp [d,turn,Direction.right] at g
  | west => simp [d,turn,Direction.right] at g
  | east =>
    have f := h.forward (show 1<2*r by omega)
    have a : (run s 1).pos.1=s.pos.1 := by
      simp [step,u,d,turn,Direction.right,move]
    have w := h.pale v (show 1<2*r by omega) a
    dsimp only at f
    rw [w] at f
    simp [step,u,d,turn,Direction.right] at f

#print axioms level_step
#print axioms level_run
#print axioms fresh
#print axioms Finish.arrives
#print axioms Finish.forward
#print axioms Finish.pale
#print axioms Finish.launch
end LangtonsAnt.Foreland.Staircase
