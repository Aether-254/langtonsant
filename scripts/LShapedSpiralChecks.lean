import LShapedSpiral
import LShapedSpiralT
import LShapedSpiralPlus

#check @LSpiral.L27.all_laps
#check @LSpiral.L27.outline
#check @LSpiral.L27.never_periodic
#check @LSpiral.L27.no_highway
#check @LSpiral.T.all_laps
#check @LSpiral.T.no_highway
#check @LSpiral.Plus.all_laps
#check @LSpiral.Plus.no_highway
#print axioms LSpiral.L27.all_laps
#print axioms LSpiral.L27.outline
#print axioms LSpiral.L27.never_periodic
#print axioms LSpiral.L27.lStart_finite
#print axioms LSpiral.L27.no_highway
#print axioms LSpiral.L27.cells_count
#print axioms LSpiral.T.all_laps
#print axioms LSpiral.T.turns
#print axioms LSpiral.T.never_periodic
#print axioms LSpiral.T.lStart_finite
#print axioms LSpiral.T.no_highway
#print axioms LSpiral.T.cells_count
#print axioms LSpiral.Plus.all_laps
#print axioms LSpiral.Plus.turns
#print axioms LSpiral.Plus.never_periodic
#print axioms LSpiral.Plus.lStart_finite
#print axioms LSpiral.Plus.no_highway
#print axioms LSpiral.Plus.cells_count

/-! Negative controls: the checks fail on wrong data. -/
section
open LSpiral LSpiral.L27
set_option maxRecDepth 100000
/-- one more black square, at (1, 0) -/
example : LSpiral.simW shape (laps lap 0 3) (flipN B0 25729) 25728 0 0 (fun _ _ _ _ => true) = false := by decide +kernel
/-- lap 1 in place of lap 0 -/
example : LSpiral.simW shape (lap 1) B0 25728 0 0 (fun _ _ _ _ => true) = false := by decide +kernel
/-- cuts of the fold map at the wrong place -/
example : { shape with lx := -30, hx := -17 }.ok = false := by decide +kernel
/-- a wrong board after the double lap -/
example : ¬ ∀ i, i < 8 → chkC shape B10 B10 vis (33 * i) 33 = true := by decide +kernel
end
