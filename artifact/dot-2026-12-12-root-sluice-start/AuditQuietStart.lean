import QuietStart

namespace LangtonsAnt.BlackCountBound.Sluice.Start

example (W a n : Nat) (hW : 0<W) :
    (∃ s : State, Lexicon.mark s W a n=0) ↔ n≤peak W a :=
  complete hW

example (W n : Nat) (hW : 0<W) :
    Lexicon.mark blank W 0 n=0 ↔ n≤peak W 0 :=
  blank_iff hW

example (W a : Nat) (hW : 0<W) : peak W a≤Exact.Q W :=
  uniform hW a

example (s : State) (W a n : Nat) (hW : 0<W) :
    (((n+credit W a)/Exact.price W : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n :=
  credited s hW a n

example (W d : Nat) (hW : 0<W) (hd : 0<d) :
    All W d ↔ Exact.Q W+1≤d :=
  all_optimal hW hd

example (W a c : Nat) (hW : 0<W) :
    Population W a (Exact.price W) c ↔ c≤Exact.Q W-peak W a :=
  population_credit hW

#print axioms includes
#print axioms bit
#print axioms predict
#print axioms empty
#print axioms stored
#print axioms reached
#print axioms free
#print axioms quiet
#print axioms forcing
#print axioms finish
#print axioms completed
#print axioms legal
#print axioms at_most
#print axioms lasting
#print axioms fixed
#print axioms possible
#print axioms early
#print axioms filled
#print axioms available
#print axioms dominates
#print axioms attains
#print axioms upper
#print axioms early_witness
#print axioms first
#print axioms blank_iff
#print axioms uncovered
#print axioms earlier
#print axioms shift
#print axioms inherits
#print axioms mono_early
#print axioms mono
#print axioms uniform
#print axioms bounded
#print axioms suffix
#print axioms rebase
#print axioms lift_stored
#print axioms witness
#print axioms complete
#print axioms finite
#print axioms terminal
#print axioms blank_end
#print axioms blocks
#print axioms quotient
#print axioms event_bound
#print axioms invoice
#print axioms sufficient
#print axioms necessary
#print axioms optimal
#print axioms exact_credit
#print axioms credited
#print axioms all_optimal
#print axioms signed_iff
#print axioms signed
#print axioms accounted_iff
#print axioms population_optimal
#print axioms population_credit
#print axioms board
#print axioms first_live
#print axioms prefix_bound

end LangtonsAnt.BlackCountBound.Sluice.Start
