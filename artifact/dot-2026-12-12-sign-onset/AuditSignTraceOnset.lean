import SignTraceOnset

namespace LangtonsAnt.SignTrace.Onset

example {s : State} {R : Board} {u a L p : Nat} {v : Point}
    (h : Clocks s R u a L p v) :
    (u=0 ∧ a=0 ∧ L=0) ∨ (u=a ∧ L<u) ∨ (u=L ∧ a<u) ∨ (a=L ∧ u<a) :=
  shape h

example {s : State} {u a L p T P : Nat} {v : Point}
    (h : Clocks s s.board u a L p v) :
    (∃ d, Affine s T P d) ↔ P=0 ∨ a≤T ∧ p∣P :=
  allowed h

#print axioms pull
#print axioms base
#print axioms least
#print axioms unique
#print axioms change
#print axioms physical
#print axioms observed
#print axioms join_of
#print axioms reverse
#print axioms bound
#print axioms compare
#print axioms defect
#print axioms mismatch
#print axioms binary
#print axioms no_triple
#print axioms trichotomy
#print axioms white
#print axioms cofinal
#print axioms clocks
#print axioms exists_clocks
#print axioms determined
#print axioms contact
#print axioms last
#print axioms absent
#print axioms shape
#print axioms comparison
#print axioms of_affine
#print axioms allowed
#print axioms criterion
#print axioms primitive
#print axioms earliest
#print axioms floor
#print axioms classification

end LangtonsAnt.SignTrace.Onset
