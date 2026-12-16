import QuietHueMirror

namespace LangtonsAnt.BlackCountBound.Sluice.HueMirror

open HueMarks (Limited anchor cost)
open XorArea (support)

example {n : Nat} (hn : 0<n) (k : Nat) :
    2*size n k=HueMarks.size n k := halved hn k

example {s : State} {a n k : Nat} {right : Bool} (h : cost s (a+anchor right n)≤k) :
    ∃ v<size n k,
      (∀ i, i≤n → answer right (cost s (a+anchor right n)) n k v i=cost s (a+i)) ∧
      (∀ j, j<n → ∀ i, i≤n → locate right n k v j i=
        decide ((run s (a+j)).pos∈support s (a+i))) := shared h

example {n k : Nat} (hk : 27*k≤n) :
    Limited n k (7*249^n/125^n) := rational hk

example (n : Nat) :
    Limited n (n/32) (2^(n+3-n/32)) := sparse n

#print axioms chain
#print axioms discoveries
#print axioms mirror
#print axioms reflected_word
#print axioms reflected_span
#print axioms included
#print axioms same_span
#print axioms white
#print axioms recovered
#print axioms selected
#print axioms switch
#print axioms paired
#print axioms parted
#print axioms balanced
#print axioms halved
#print axioms positive_price
#print axioms stored
#print axioms fits
#print axioms retrieved
#print axioms shared
#print axioms limited
#print axioms empty
#print axioms price
#print axioms volume_tilt
#print axioms tilt
#print axioms block
#print axioms rate
#print axioms twenty_seven
#print axioms thirty_two
#print axioms rational
#print axioms binary
#print axioms allocation
#print axioms sparse

end LangtonsAnt.BlackCountBound.Sluice.HueMirror
