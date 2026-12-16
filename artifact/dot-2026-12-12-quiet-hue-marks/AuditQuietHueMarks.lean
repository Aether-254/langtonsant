import QuietHueMarks

namespace LangtonsAnt.BlackCountBound.Sluice.HueMarks

open Pigment.Ledger (tape)
open HuePascal (choose)
open XorArea (support)

example (s : State) (n j : Nat) :
    firstAt (tape s n) j=true ↔
      j<n ∧ ∀ i, i<j → (run s i).pos≠(run s j).pos :=
  first (recovery s n) (Pigment.Prism.width (physical _ _))

example (s : State) (n j : Nat) :
    lastAt (tape s n) j=true ↔
      j<n ∧ ∀ i, i<n → j<i → (run s i).pos≠(run s j).pos :=
  last (recovery s n) (Pigment.Prism.width (physical _ _))

example {s : State} {a n k : Nat} {right : Bool} (h : cost s (a+anchor right n)≤k) :
    ∃ v<size n k,
      (∀ i, i≤n → answer right (cost s (a+anchor right n)) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate right n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) := shared h

example (s : State) (a n : Nat) :
    let A := cost s a
    let B := cost s (a+n)
    ∃ v<size n (min A B), ∀ i, i≤n → decode A B n (min A B) v i=cost s (a+i) :=
  small s a n

example (n k : Nat) :
    Limited n k (14*17^n*((List.range (k+1)).map (choose n)).sum / 10^n) :=
  capped n k

#print axioms physical
#print axioms recovery
#print axioms listed
#print axioms first
#print axioms last
#print axioms discovered
#print axioms aligned
#print axioms entry_eq
#print axioms length
#print axioms sparse
#print axioms parity
#print axioms progress
#print axioms timeline
#print axioms membership
#print axioms sign
#print axioms step_total
#print axioms integrate
#print axioms recover
#print axioms reverse_mem
#print axioms mask_mem
#print axioms admitted
#print axioms stored
#print axioms row_length
#print axioms price
#print axioms per_row
#print axioms budget
#print axioms geometric
#print axioms polynomial
#print axioms origin
#print axioms next
#print axioms empty
#print axioms split
#print axioms expansion
#print axioms binomial
#print axioms fits
#print axioms retrieved
#print axioms exact_bit
#print axioms correct
#print axioms shared
#print axioms chosen
#print axioms bracket
#print axioms small
#print axioms Limited.mono
#print axioms limited
#print axioms capped
#print axioms zero

end LangtonsAnt.BlackCountBound.Sluice.HueMarks
