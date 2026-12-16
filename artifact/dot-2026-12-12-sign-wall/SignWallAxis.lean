import SignWallStride

/-!
# Signed-coordinate motion at half speed

In 2k consecutive transitions, or any shorter interval,
each coordinate changes by at most k. The same bound works
for the negative coordinate. Signed axes let a single maximum
principle handle all four sides.
-/

namespace LangtonsAnt.SignTrace.Wall

def axis (x plus : Bool) (p : Point) : Int :=
  let z := if x then p.1 else p.2
  if plus then z else -z

def level (x plus : Bool) (s : State) (i : Nat) :=
  axis x plus (run s i).pos

theorem adds (x plus : Bool) (p q : Point) :
    axis x plus (addPoint p q)=axis x plus p+axis x plus q := by
  cases x <;> cases plus <;> simp [axis,addPoint] <;> omega

theorem one (x plus : Bool) (s : State) (a : Nat) :
    level x plus s (a+1)≤level x plus s a+1 ∧
      level x plus s a≤level x plus s (a+1)+1 := by
  have hh : (run s (a+1)).pos=move (run s a).pos (run s (a+1)).dir := rfl
  unfold level
  rw [hh]
  cases (run s (a+1)).dir <;> cases x <;> cases plus <;> simp [axis,move] <;> omega

theorem pair (x plus : Bool) (s : State) (a : Nat) :
    level x plus s (a+2)≤level x plus s a+1 ∧
      level x plus s a≤level x plus s (a+2)+1 := by
  have hh : (run s (a+2)).pos=
      move (move (run s a).pos (run s (a+1)).dir)
        (turn (readColor s (a+1)) (run s (a+1)).dir) := rfl
  unfold level
  rw [hh]
  cases (run s (a+1)).dir <;> cases readColor s (a+1) <;>
    cases x <;> cases plus <;>
    simp [axis,move,turn,Direction.left,Direction.right] <;> omega

variable {a b k : Nat}

theorem travel (x plus : Bool) (s : State) (ha : a≤b) (hb : b≤a+2*k) :
    level x plus s b≤level x plus s a+k ∧ level x plus s a≤level x plus s b+k := by
  induction k generalizing b with
  | zero => rw [show b=a by omega];simp
  | succ k ih =>
    by_cases hc : b≤a+2*k
    · have := ih ha hc
      omega
    have := ih (b:=a+2*k) (by omega) (by omega)
    rcases (show b=a+2*k+1 ∨ b=a+2*k+2 by omega) with rfl|rfl
    · have := one x plus s (a+2*k)
      omega
    have := pair x plus s (a+2*k)
    omega

theorem near (x plus : Bool) (s : State) (hab : a≤b+2*k) (hba : b≤a+2*k) :
    level x plus s a≤level x plus s b+k := by
  by_cases h : a≤b
  · exact (travel x plus s h hba).2
  exact (travel x plus s (by omega : b≤a) hab).1

end LangtonsAnt.SignTrace.Wall
