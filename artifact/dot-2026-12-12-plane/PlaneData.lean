import PlaneGate

/-!
# Launch certificates

Grid index 351 represents the launch; adding x+20*y gives the
index at displacement (x,y) inside the computational chart.
-/
namespace LangtonsAnt.Pigment.Plane
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem testPlus : verified plus 1 0 ∧ verified plus 11 1 ∧ verified plus 73 2 := by
  decide +kernel

theorem testMinus : verified minus 3 0 ∧ verified minus 23 1 ∧ verified minus 75 2 := by
  decide +kernel

theorem testWest : verified west 253 2 := by decide +kernel
theorem testEast : verified east 253 2 := by decide +kernel
theorem testLow : verified low 253 2 := by decide +kernel
theorem testHigh : verified high 253 2 := by decide +kernel
theorem testSw : verified sw 253 2 := by decide +kernel
theorem testSe : verified se 253 2 := by decide +kernel
theorem testNw : verified nw 253 2 := by decide +kernel
theorem testNe : verified ne 253 2 := by decide +kernel

theorem holdPlus : stays plus 1 [] ∧ stays plus 11 [351] ∧ stays plus 73 [351,352] := by
  decide +kernel

theorem holdMinus : stays minus 3 [] ∧ stays minus 23 [331] ∧ stays minus 75 [331,311] := by
  decide +kernel

theorem holdSum : stays reverseSum 253 [350,327] := by decide +kernel

#print axioms testPlus
#print axioms testMinus
#print axioms testWest
#print axioms testEast
#print axioms testLow
#print axioms testHigh
#print axioms testSw
#print axioms testSe
#print axioms testNw
#print axioms testNe
#print axioms holdPlus
#print axioms holdMinus
#print axioms holdSum
end LangtonsAnt.Pigment.Plane
