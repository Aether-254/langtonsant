import QuietXor

namespace LangtonsAnt.BlackCountBound.Sluice.XorArea

open HueArea (count)
open Tubes (area)

example {s : State} {p : Point} {n : Nat} :
    p∈support s n ↔ s.board p≠(run s n).board p := support_mem

example {s : State} {b : Bool} {n K : Nat} {L : List Int}
    (hd : L.Nodup) (hc : ∀ X∈L, Loans.Cross s b X n ∧ Loans.depth s b X n≤K) :
    Tubes.weight s b n L≤area (count s (points s b n L)) (n-(2*K+4)) (n+2*K+6)+
      8*debt s b n L :=
  ledger hd hc

example {s : State} {b up : Bool} {n K : Nat} (h : crossed s b up n K) :
    4*K*(K+1)≤area (count s (focus s b up n K)) (n-2*K) (n+2*K+2) :=
  short h

example {s : State} {b up : Bool} {n K : Nat} (h : crossed s b up n K) :
    4*K*(K+3)≤area (count s (focus s b up n K)) (n-(2*K+4)) (n+2*K+6)+
      8*loss s b up n K :=
  extended h

example (f : FiniteState) {b up : Bool} {n K : Nat} (h : crossed f.toState b up n K) :
    4*K*(K+3)≤area (count f.toState (focus f.toState b up n K))
      (n-(2*K+4)) (n+2*K+6)+8*min f.black.length (f.run n).black.length :=
  finite f h

#print axioms support_mem
#print axioms nodup
#print axioms member
#print axioms values
#print axioms balance
#print axioms pick
#print axioms pair
#print axioms disjoint
#print axioms restrict
#print axioms singleton
#print axioms baseline
#print axioms homogeneous
#print axioms nonempty
#print axioms only_mixed
#print axioms charge
#print axioms mixed_le
#print axioms flat
#print axioms unique_points
#print axioms commute
#print axioms partition
#print axioms split
#print axioms debt_le
#print axioms plain
#print axioms ledger
#print axioms full
#print axioms eligible
#print axioms series
#print axioms short
#print axioms extended
#print axioms no_loss
#print axioms monochrome
#print axioms hamming
#print axioms deficit
#print axioms finite

end LangtonsAnt.BlackCountBound.Sluice.XorArea
