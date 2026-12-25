import MovingJoint
import MovingJointFinite

#check @MovingJoint.moving_joint
#check @MovingJoint.really_moves
#check @MovingJoint.lap_turns
#check @MovingJoint.finite_pass
#check @MovingJointFinite.all_laps
#check @MovingJointFinite.joint
#check @MovingJointFinite.joint_column
#check @MovingJointFinite.never_periodic
#check @MovingJointFinite.no_highway
#print axioms MovingJoint.moving_joint
#print axioms MovingJoint.really_moves
#print axioms MovingJoint.lap_turns
#print axioms MovingJoint.finite_pass
#print axioms MovingJointFinite.all_laps
#print axioms MovingJointFinite.joint
#print axioms MovingJointFinite.joint_column
#print axioms MovingJointFinite.never_periodic
#print axioms MovingJointFinite.no_highway
#print axioms MovingJointFinite.lStart_finite
#print axioms MovingJointFinite.cells_count

/-! Negative controls: the checks fail on wrong data. -/
section
set_option maxRecDepth 100000
open Langton WallMemory
/-- laps 0, 1, 2, 3 fit at the square (-2, 0); without lap 1 lap 2 does not -/
example : good false (MovingJoint.lapv 0 (-2) 0 ++ (MovingJoint.lapv 1 (-2) 0 ++ (MovingJoint.lapv 2 (-2) 0 ++
    MovingJoint.lapv 3 (-2) 0))) = true ∧
    good false (MovingJoint.lapv 0 (-2) 0 ++ MovingJoint.lapv 2 (-2) 0) = false := by decide +kernel
/-- the strip is not empty: at (-4, -1) lap 0 differs from both clean walls -/
example : MovingJoint.lapv 0 (-4) (-1) ≠ WallMemory.lapv clean 0 (-4) (-1) ∧
    MovingJoint.lapv 0 (-4) (-1) ≠ WallMemory.lapv clean 0 1 0 := by decide +kernel
end
section
open LSpiral MovingJointFinite
set_option maxRecDepth 100000
/-- one more black square, at (1, 0) -/
example : LSpiral.simW shape (laps lap 0 4) (LSpiral.flipN B0 19585) 19584 0 0 (fun _ _ _ _ => true) = false := by decide +kernel
/-- lap 1 in place of lap 0 -/
example : LSpiral.simW shape (lap 1) B0 19584 0 0 (fun _ _ _ _ => true) = false := by decide +kernel
/-- cuts of the fold map at the wrong place -/
example : { shape with lx := -30, hx := -17 }.ok = false := by decide +kernel
/-- a wrong board after the double lap -/
example : ¬ ∀ i, i < 8 → chkC shape B14 B14 vis (33 * i) 33 = true := by decide +kernel
end
