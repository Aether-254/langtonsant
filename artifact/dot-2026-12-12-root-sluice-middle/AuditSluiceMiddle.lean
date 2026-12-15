import SluiceMiddle

namespace LangtonsAnt.BlackCountBound.Sluice.TwoWay

example (s : State) (W a n : Nat) (hW : 0<W) (ha : W≤a) :
    Covers s W a n 2 1 (interior W) :=
  paid s hW ha n

example (s : State) (W a n : Nat) (hW : 0<W) (ha : W≤a) :
    ((n/cost W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  event_bound s hW ha n

example (s : State) (W j : Nat) (hW : 0<W) :
    cacheMissBit (backwards s (j+W)) W W=true ↔ cacheEviction s W (j+W)≠[] :=
  reversed_miss s hW j

example (W : Nat) (hW : 3≤W) : cost W<denominator W :=
  strict hW

example (s : State) (W a n : Nat) (hW : 0<W) (ha : W≤a) :
    ((n/swift W : Nat) : Int) ≤ missCount s W a n+evictionCount s W a n :=
  closed_bound s hW ha n

#print axioms untouched
#print axioms evicted
#print axioms missed
#print axioms pose
#print axioms tint
#print axioms key
#print axioms reversed_miss
#print axioms reversed_eviction
#print axioms before
#print axioms zero
#print axioms subzero
#print axioms slice
#print axioms distinct
#print axioms short
#print axioms blocks
#print axioms dictionary
#print axioms interior_iff
#print axioms margin_iff
#print axioms paid
#print axioms cost_positive
#print axioms cost_exact
#print axioms net
#print axioms tally
#print axioms event_bound
#print axioms deadline
#print axioms trivial
#print axioms start_shape
#print axioms terminal_white
#print axioms source
#print axioms start_inj
#print axioms many
#print axioms gate_size
#print axioms full
#print axioms cropped
#print axioms pruned
#print axioms odd
#print axioms even
#print axioms first
#print axioms guarantee
#print axioms power
#print axioms rate
#print axioms improve
#print axioms strict
#print axioms one
#print axioms two_quiet
#print axioms two
#print axioms threshold
#print axioms total
#print axioms discount
#print axioms ordering
#print axioms closed_discount
#print axioms closed_bound
#print axioms signed
#print axioms accounted
#print axioms finite
#print axioms finite_prefix

end LangtonsAnt.BlackCountBound.Sluice.TwoWay
