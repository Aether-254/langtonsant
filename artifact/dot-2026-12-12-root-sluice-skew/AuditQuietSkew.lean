import QuietSkew

namespace LangtonsAnt.BlackCountBound.Sluice.Skew

example (W a : Nat) : Start.peak W a=Start.peak (Lag.round W) a+W%4 :=
  rounded W a

example (W a : Nat) (ha : Lag.round W≤a) : Start.peak W a=Exact.Q W :=
  plateau ha

example {W a n p : Nat} (hW : 0<W) (hp : p≤W%4) :
    (∃ s : State, missCount s W a n+evictionCount s W (a+p) n=0) ↔
      n≤Start.peak W a-p :=
  threshold hW hp

example {W p h d c : Nat} (hW : 0<W) (hh : p+h≤W%4) (hd : 0<d) :
    (∀ a, Quote W a p h d c) ↔ Exact.price W-(p+h)+c≤d :=
  all_optimal hW hh hd

example {W a p h c : Nat} (hW : 0<W) (hh : p+h≤W%4) :
    Quote W a p h (fare W p h) c ↔ c≤Exact.Q W-Start.peak W a :=
  exact_credit hW hh

example (s : State) {W : Nat} (hW : 0<W) (a n : Nat) :
    (((n+Start.credit W a)/Exact.price (Lag.round W) : Nat) : Int) ≤
      missCount s W a n+evictionCount s W (a+W%4) n := by
  have ht := credited (p:=W%4) (h:=0) hW (Nat.le_refl _) s a n
  rwa [fare,Width.price W,Nat.add_zero,Nat.add_sub_cancel,Nat.sub_zero] at ht

example (s : State) {W : Nat} (hW : 0<W) (a n : Nat) :
    (((n+Start.credit W a-W%4)/Exact.price (Lag.round W) : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n := by
  have ht := credited hW (by omega : 0+W%4≤W%4) s a n
  rwa [fare,Width.price W,Nat.zero_add,Nat.add_sub_cancel] at ht

#print axioms exposed
#print axioms bit
#print axioms leave
#print axioms toll
#print axioms misses
#print axioms evictions
#print axioms aligned
#print axioms trim
#print axioms up
#print axioms down
#print axioms zero
#print axioms shallow
#print axioms law
#print axioms rounded
#print axioms same_credit
#print axioms plateau
#print axioms reduce
#print axioms small
#print axioms less
#print axioms paid
#print axioms cutoff
#print axioms witness
#print axioms threshold
#print axioms full
#print axioms loss
#print axioms invoice
#print axioms quotient
#print axioms sufficient
#print axioms positive
#print axioms finite
#print axioms necessary
#print axioms finite_optimal
#print axioms optimal
#print axioms exact_credit
#print axioms credited
#print axioms all_finite
#print axioms all_optimal

end LangtonsAnt.BlackCountBound.Sluice.Skew
