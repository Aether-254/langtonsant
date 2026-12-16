import SignTraceAffine

namespace LangtonsAnt.SignTrace.AffineCheck

example {f : FiniteState} {T P : Nat} {d : Int} (hp : 0<P) :
    Guard f T (cut f T P) P d ↔ Affine f.toState T P d :=
  exact_cut hp

example {s : State} {T : Nat} {d : Int} : Affine s T 0 d ↔ d=0 := at_zero

#print axioms contains
#print axioms starts
#print axioms reference
#print axioms position
#print axioms forced
#print axioms aligned
#print axioms through
#print axioms bound
#print axioms bounds
#print axioms at_zero
#print axioms net
#print axioms sufficient
#print axioms necessary
#print axioms exact_cut

end LangtonsAnt.SignTrace.AffineCheck
