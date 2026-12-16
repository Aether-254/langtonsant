import QuietHuePascal

namespace LangtonsAnt.BlackCountBound.Sluice.HuePascal

open RankUnion (origin)
open HueDecode (Clock Counts counts)
open XorArea (support)

example (x y m d : Nat) (h : x+m=y+2*d) :
    HueBallot.ways x y m+choose m (y+d+1)=choose m d :=
  reflection h

example (o : Clock) (A B : Counts) (a n : Nat) :
    HueBallot.budget o A B a n≤cap n := estimate o A B a n

example (o : Clock) (a n K : Nat) :
    (∀ A B, HueBallot.Covers o A B a n K) ↔ cap n≤K :=
  optimal o a n K

example (s : State) (a n : Nat) :
    ∃ v<cap n, ∀ i, a≤i → i≤a+n →
      HueBallot.answer (origin s) (counts s a) (counts s (a+n)) a n v i=
        (support s i).length := code s a n

example (a n : Nat) : HueEight.Capacity a (a+n) (cap n) := capacity a n

#print axioms left
#print axioms beyond
#print axioms right
#print axioms mirror
#print axioms rising
#print axioms ascending
#print axioms maximum
#print axioms descents
#print axioms feasible
#print axioms admissible
#print axioms uphill
#print axioms reflection
#print axioms exact_ways
#print axioms binomial
#print axioms uniform
#print axioms maximal
#print axioms factor
#print axioms grouped
#print axioms braid
#print axioms monotone
#print axioms observed
#print axioms bounded
#print axioms ceiling
#print axioms estimate
#print axioms attained
#print axioms optimal
#print axioms code
#print axioms capacity

end LangtonsAnt.BlackCountBound.Sluice.HuePascal
