import ReefFace

/-! # Local arithmetic for the two far faces that lie under a double input -/
namespace LangtonsAnt.OddTransit.Reef
open RankPorts (laneOK)
open RankPorts.Peek (laneMin bit)

theorem double_input {a b : Nat} (h : laneOK true 2 0 a b=true) :
    1 ≤ a ∧ a ≤ 2 ∧ b=a+2 := by
  simp [laneOK] at h
  omega

theorem double_output {a b : Nat} (h : laneOK true 0 2 a b=true) :
    1 ≤ b ∧ b ≤ 2 ∧ a=b+2 := by
  simp [laneOK] at h
  omega

theorem single_input {a b : Nat} (h : laneOK true 1 0 a b=true) :
    a ≤ 1 ∧ b=a+1 := by
  simp [laneOK] at h
  omega

theorem single_output {a b : Nat} (h : laneOK true 0 1 a b=true) :
    b ≤ 1 ∧ a=b+1 := by
  simp [laneOK] at h
  omega

theorem pair_input {a b : Nat} (h : laneOK true 1 1 a b=true) :
    2 ≤ a ∧ a=b := by
  simp [laneOK] at h
  omega

theorem no_input {a b : Nat} (h : laneOK true 0 0 a b=true) :
    a=0 ∧ b=0 := by
  simp [laneOK] at h
  omega

theorem cost_big {x y : Nat} (hx : 3 ≤ x) (hu : x ≤ 4) (hy : 1 ≤ y) (hv : y ≤ 2) :
    7 ≤ laneMin false x y + 3*y ∧ 7 ≤ laneMin false y x + 3*y := by
  have ha : x=3 ∨ x=4 := by omega
  have hb : y=1 ∨ y=2 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

end LangtonsAnt.OddTransit.Reef
