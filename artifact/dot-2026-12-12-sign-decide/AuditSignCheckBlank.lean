import SignCheckBlank

namespace LangtonsAnt.SignTrace.AffineCheck

example (f : FiniteState) (T P : Nat) (d : Int) :
    test f T P d=true ↔ Affine f.toState T P d := test_iff

example (f : FiniteState) (T P : Nat) :
    solve f T P=none ↔ ¬∃ d, Affine f.toState T P d := rejected

example (f : FiniteState) (T : Nat) : test f T 0 0=true := by
  rw [test_iff,at_zero]

example (f : FiniteState) (T P : Nat) : test f T P (-1)=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hh := test_iff.mp h
  by_cases hp : P=0
  · rw [hp,at_zero] at hh
    omega
  have := bounds (by omega) hh
  omega

example : solve finiteBlank 12080 104=some 12 := by
  exact blank_yes (Nat.le_refl _) 1

#print axioms shifted
#print axioms stride
#print axioms blocks
#print axioms future
#print axioms touches_exact
#print axioms clear_iff
#print axioms only
#print axioms geometry_iff
#print axioms measured
#print axioms balance
#print axioms compare_bits
#print axioms step
#print axioms propagate
#print axioms inspect_iff
#print axioms verify_iff
#print axioms valid
#print axioms complete
#print axioms arithmetic
#print axioms testAt_iff
#print axioms test_iff
#print axioms unique
#print axioms solve_iff
#print axioms rejected
#print axioms scale
#print axioms later
#print axioms blank_step
#print axioms blank_yes
#print axioms blank_no
#print axioms blank_result

end LangtonsAnt.SignTrace.AffineCheck
