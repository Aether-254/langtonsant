import QuietHueBallot

namespace LangtonsAnt.BlackCountBound.Sluice.HueBallot

open RankUnion (origin)
open HueDecode (Clock Counts counts)
open XorArea (support)

example (o : Clock) (A B : Counts) (a n K : Nat) :
    Covers o A B a n K ↔ budget o A B a n≤K :=
  relaxed_minimum

example (o : Clock) (A B : Counts) (a n v : Nat) (hv : v<budget o A B a n) :
    encode o B (read o A B a n v) a n=v :=
  inverse_code hv

example (s : State) (a n : Nat) :
    ∃ v<size s a n, ∀ i, a≤i → i≤a+n →
      answer (origin s) (counts s a) (counts s (a+n)) a n v i=(support s i).length :=
  exact_code s a n

example (s : State) {a n i : Nat} (ha : a≤i) (hz : i≤a+n) :
    read (origin s) (counts s a) (counts s (a+n)) a n (message s a n) i=counts s i :=
  decoding s ha hz

example {a n K : Nat} (h : ∀ o A B, budget o A B a n≤K) :
    HueEight.Capacity a (a+n) K := capacity h

#print axioms inverse
#print axioms occupied
#print axioms clock_range
#print axioms tick
#print axioms prepend
#print axioms sizes
#print axioms partition
#print axioms product_zero
#print axioms product_add
#print axioms cost_zero
#print axioms target
#print axioms weight_put
#print axioms weight_step
#print axioms bill
#print axioms along
#print axioms update
#print axioms physical
#print axioms total
#print axioms Legal.tail
#print axioms Legal.head
#print axioms fits
#print axioms recovers
#print axioms build
#print axioms start
#print axioms early
#print axioms late
#print axioms suffix
#print axioms materialize
#print axioms changes
#print axioms separated
#print axioms distinct
#print axioms inverse_code
#print axioms enough
#print axioms requires
#print axioms relaxed_minimum
#print axioms range
#print axioms positive
#print axioms decoding
#print axioms correct
#print axioms exact_code
#print axioms no_message
#print axioms capacity

end LangtonsAnt.BlackCountBound.Sluice.HueBallot
