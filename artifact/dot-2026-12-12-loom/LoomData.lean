import LoomRow

/-!
# A self-checking forbidden family

All lower words have positive even length. For every complete tile
history with that lower word, the upper word contains a forbidden
factor. Exhausting the search fuel is failure, not success.
Separately, every binary word of length 22 has a forbidden factor.
The two local facts are independent of any geometric interpretation.
-/
namespace LangtonsAnt.Loom

def banned : List Bits := [
  [false,false,true,true],
  [true,true,false,false],
  [true,true,true,true],
  [false,false,true,false,true,false],
  [false,false,true,false,true,true],
  [false,true,false,true,false,false],
  [false,true,false,true,false,true],
  [false,true,false,true,true,true],
  [true,false,true,false,true,false],
  [true,false,true,false,true,true],
  [true,true,false,true,false,false],
  [true,true,false,true,false,true],
  [true,true,false,true,true,true],
  [true,true,true,false,true,false],
  [true,true,true,false,true,true],
  [false,false,false,false,false,false,false,false],
  [false,false,false,false,false,true,false,false],
  [false,false,false,false,false,true,false,true],
  [false,false,false,true,false,false,false,true],
  [false,false,true,false,false,false,false,false],
  [false,true,false,true,true,false,true,false],
  [false,true,false,true,true,false,true,true],
  [true,false,false,false,false,false,false,true],
  [true,false,false,false,true,false,false,false],
  [true,false,true,false,false,false,false,false],
  [true,false,true,false,false,true,false,true],
  [true,true,false,true,true,false,true,false],
  [true,true,false,true,true,false,true,true],
  [false,false,false,false,true,false,false,true,false,true],
  [false,false,false,true,false,false,true,false,false,true],
  [false,false,true,false,false,false,false,true,false,true],
  [false,false,true,false,false,true,false,false,true,false],
  [false,true,false,false,true,false,false,true,false,false],
  [true,false,false,true,false,false,true,false,false,false],
  [true,false,true,false,false,false,false,true,false,false],
  [true,false,true,false,false,false,false,true,false,true],
  [true,false,true,false,false,true,false,false,false,false],
  [false,false,false,false,true,false,false,true,false,false,false,false],
  [false,false,true,false,false,false,true,false,false,true,false,true],
  [true,false,false,true,false,false,false,false,true,false,false,true],
  [true,false,true,false,false,false,true,false,false,true,false,true],
  [true,false,true,false,false,true,false,false,false,true,false,false],
  [true,false,true,false,false,true,false,false,false,true,false,true],
  [false,false,false,false,true,false,false,false,false,true,false,false,false,false],
  [false,false,false,false,true,false,false,false,false,true,false,false,true,false],
  [false,false,false,false,true,false,false,true,false,false,false,true,false,false],
  [false,false,false,false,true,false,false,true,false,false,false,true,false,true],
  [false,false,true,false,false,false,true,false,false,true,false,false,false,false],
  [false,true,false,false,true,false,false,false,false,true,false,false,false,false],
  [true,false,true,false,false,false,true,false,false,true,false,false,false,false],
  [false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,true],
  [false,false,true,false,false,false,false,true,false,false,true,false,false,false,true,false],
  [false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false],
  [false,false,true,false,false,false,true,false,false,true,false,false,false,true,false,true],
  [false,true,false,false,false,true,false,false,true,false,false,false,false,true,false,false],
  [true,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false],
  [true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,false],
  [true,false,true,false,false,false,true,false,false,true,false,false,false,true,false,true]]

def clause (u : Bits) : Bool :=
  (decide (0 < u.length) && u.length % 2 == 0) && check banned 24 u

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem lift_checked : banned.all clause = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem cover_checked : cover banned 22 [] = true := by decide +kernel

theorem shape {u : Bits} (hu : u ∈ banned) :
    0 < u.length ∧ u.length % 2 = 0 ∧ check banned 24 u = true := by
  have h := List.all_eq_true.mp lift_checked u hu
  simp only [clause,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem forced {r : Tile} {u v : Bits} (hu : u ∈ banned) (h : Lift r false u v) :
    Bad banned v := check_sound h (shape hu).2.2

end LangtonsAnt.Loom
