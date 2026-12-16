import SignTraceHighway

namespace LangtonsAnt.SignTrace

example {s : State} {P : Nat} (hf : FiniteSupport s.board) :
    (∃ T d, Affine s T P d) ↔ ∃ U v, HighwayFrom s U P v :=
  affine_translation hf

example {s : State} {T P : Nat} {d : Int} (hf : FiniteSupport s.board)
    (hp : 0<P) (h : Affine s T P d) : 8≤d :=
  growth hf hp h

#print axioms initial
#print axioms difference
#print axioms equal
#print axioms sum
#print axioms affine_iff
#print axioms increments
#print axioms finite_reference
#print axioms finite_increments
#print axioms translates
#print axioms affine_translation
#print axioms sync
#print axioms growth
#print axioms no_periodic_size
#print axioms diagonal

end LangtonsAnt.SignTrace
