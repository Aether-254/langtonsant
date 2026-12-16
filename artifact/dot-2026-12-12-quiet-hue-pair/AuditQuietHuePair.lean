import QuietHuePair

namespace LangtonsAnt.BlackCountBound.Sluice.HuePair

open HueMarks (cost)
open XorArea (support)

example (n k : Nat) :
    7^n*(multiplier n*size n k)^2≤16^n*7^k := two_endpoint n k

example (k : Nat) : size 0 k=1 := empty k

example {n k b : Nat} (hn : 0<n) (h : 7*k+5*b≤2*n) :
    b+1≤n ∧ n-1-b+(b+1)=n := no_truncation hn h

example {n k b : Nat} (h : 7*k+5*b≤2*n) : Joint n k (2^(n-1-b)) := bracket h

example (n : Nat) : Joint n (n/4) (2^(n-1-n/20)) := quarter n

example {s : State} {a n k b : Nat} (h : 7*k+5*b≤2*n)
    (hs : cost s a+cost s (a+n)≤k) :
    ∃ v<2^(n-1-b), (∀ i, i≤n → answer (cost s a) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) := all_queries h hs

#print axioms relative
#print axioms equal
#print axioms pair_bit
#print axioms pair_list
#print axioms coupled
#print axioms queried
#print axioms odd_count
#print axioms account
#print axioms parts
#print axioms width
#print axioms used
#print axioms select
#print axioms merge
#print axioms admissible
#print axioms more_odd
#print axioms more_even
#print axioms exact_toll
#print axioms price
#print axioms annotated
#print axioms stored
#print axioms fits
#print axioms retrieved
#print axioms shared
#print axioms odd_factor
#print axioms even_factor
#print axioms square_price
#print axioms pad
#print axioms local_price
#print axioms balanced
#print axioms kraft
#print axioms peak_price
#print axioms gathering
#print axioms ceiling
#print axioms two_endpoint
#print axioms seventh
#print axioms factor
#print axioms saving
#print axioms empty
#print axioms no_truncation
#print axioms allocation
#print axioms compressed
#print axioms generic
#print axioms bracket
#print axioms coupled_bits
#print axioms quarter
#print axioms identical
#print axioms all_queries

end LangtonsAnt.BlackCountBound.Sluice.HuePair
