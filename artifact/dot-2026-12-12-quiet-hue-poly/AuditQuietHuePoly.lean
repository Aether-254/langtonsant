import QuietHuePoly

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly

open RankUnion (origin)
open HueDecode (Clock counts)
open XorArea (support)

example (n : Nat) : (7*n+16)^2*HuePascal.cap n≤324*2^n := smooth n

example (n : Nat) :
    4*2^n≤(n+4)^2*HuePascal.cap n ∧ (n+2)^2*HuePascal.cap n≤7*2^n :=
  sandwich n

example (s : State) (a n : Nat) :
    ∃ v<2^bits n, ∀ i, a≤i → i≤a+n →
      HueBallot.answer (origin s) (counts s a) (counts s (a+n)) a n v i=
        (support s i).length := code s a n

example (a n : Nat) : HueEight.Capacity a (a+n) (2^bits n) := capacity a n

example {o : Clock} {a n b : Nat} (h : ∀ A B, HueBallot.Covers o A B a n (2^b)) :
    n-2*depth n≤b ∧ bits n≤b+3 := near h

#print axioms raise
#print axioms balance
#print axioms advance
#print axioms doubles
#print axioms recycle
#print axioms auxiliary
#print axioms transfer
#print axioms even
#print axioms odd
#print axioms scalar
#print axioms reverse_step
#print axioms even_floor
#print axioms odd_floor
#print axioms floor
#print axioms one_extra
#print axioms two_extra
#print axioms three_extra
#print axioms blended
#print axioms weight_product
#print axioms pair
#print axioms mean
#print axioms mean_product
#print axioms allowance_product
#print axioms combine
#print axioms repeated
#print axioms constant
#print axioms powers
#print axioms compare
#print axioms top
#print axioms bottom
#print axioms root
#print axioms square
#print axioms fourth
#print axioms smooth
#print axioms upper
#print axioms lower
#print axioms sandwich
#print axioms dyadic
#print axioms sufficient
#print axioms allocation
#print axioms code
#print axioms capacity
#print axioms rounding
#print axioms threshold
#print axioms needed
#print axioms relaxed
#print axioms near

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
