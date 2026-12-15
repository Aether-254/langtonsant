import LagLexicon

namespace LangtonsAnt.BlackCountBound.Lag

example (s : State) (a n : Nat) : missCount s 19 a n=missCount s 16 a n :=
  round_misses s 19 a n

example (s : State) (a n : Nat) (ha : 16≤a) :
    evictionCount s 19 (a+3) n=evictionCount s 16 a n :=
  delay (W:=19) (by decide) ha s n

example (s : State) (a n : Nat) (ha : 4≤a) :
    (((n-3)/16 : Nat) : Int) ≤ missCount s 7 a n+evictionCount s 7 a n :=
  seven s ha n

example (s : State) (a n : Nat) :
    missCount s 3 a n + evictionCount s 3 (a+3) n=(n:Int) :=
  small_pair (by decide) (by decide) s a n

#print axioms clip
#print axioms multiples
#print axioms aligned
#print axioms query
#print axioms bit
#print axioms rounded
#print axioms misses
#print axioms round_misses
#print axioms departure
#print axioms disjoint
#print axioms color
#print axioms shifted
#print axioms nodup
#print axioms delayed
#print axioms evictions
#print axioms shallow
#print axioms old_bit
#print axioms lone
#print axioms small_pair
#print axioms small_turns
#print axioms pair_zero
#print axioms delay
#print axioms pair_pos
#print axioms pair_bound
#print axioms global_pair
#print axioms trim
#print axioms common
#print axioms same_window
#print axioms live_zero
#print axioms shifted_flux
#print axioms signed
#print axioms growth
#print axioms ink_gain
#print axioms local_finite
#print axioms finite
#print axioms finite_prefix
#print axioms tape_length
#print axioms monotone
#print axioms ending
#print axioms shorten
#print axioms fewer
#print axioms full_gain
#print axioms local_gain
#print axioms effective
#print axioms same_geometric
#print axioms short_sum
#print axioms seven
#print axioms seven_growth

end LangtonsAnt.BlackCountBound.Lag
