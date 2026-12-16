import SignTraceTransfer

namespace LangtonsAnt.SignTrace

example {s : State} {R Q : Board} {c : Bool} {X : List Point} {P : Nat}
    (h : Apart R Q X c) :
    Eventual (signal R s) P ↔ Eventual (signal Q s) P :=
  same_period h

example {s : State} {R : Board} {P T : Nat} (X : List Point)
    (h : Repeats (signal R s) T P) (hp : 0<P) :
    ∃ I : List Nat, I.length≤2*P*X.length ∧
      ∀ i, i∈I ↔ T≤i ∧ (run s i).pos∈X :=
  contacts h hp X

#print axioms turned
#print axioms next
#print axioms follow
#print axioms direction
#print axioms same_pose
#print axioms reads
#print axioms reverse
#print axioms outside
#print axioms multiples
#print axioms phases
#print axioms trapped
#print axioms injective
#print axioms length_cards
#print axioms covered
#print axioms inverse
#print axioms contacts
#print axioms tail
#print axioms exceptions
#print axioms transfer
#print axioms consequent
#print axioms same_period
#print axioms to_reads
#print axioms finite
#print axioms least

end LangtonsAnt.SignTrace
