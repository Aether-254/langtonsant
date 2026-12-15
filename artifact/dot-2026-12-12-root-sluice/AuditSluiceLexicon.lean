import SluiceLexicon

namespace LangtonsAnt.BlackCountBound.Sluice

example (s : State) (a n : Nat) (ha : 19≤a) :
    ((n/denominator 19 : Nat) : Int) ≤ missCount s 19 a n+evictionCount s 19 a n :=
  event_bound s (by decide) ha n

example (s : State) (j : Nat) (h : Exposed s j 12) :
    (run s j).pos∈cacheEviction s 12 (j+12) :=
  eviction (by decide) h

example (W : Nat) (hW : 0<W) :
    2*denominator W+Lexicon.count (W+1)=3*Lexicon.count W+2 :=
  size hW

example (s : State) (a n W : Nat) (hW : 0<W) (ha : W≤a)
    (he : missCount s W a n+evictionCount s W a n=0) :
    2*n+Lexicon.count (W+1) ≤ 3*Lexicon.count W :=
  deadline hW ha he

#print axioms stays
#print axioms eviction
#print axioms twice
#print axioms back
#print axioms reverse_word
#print axioms positions
#print axioms exposed
#print axioms branching
#print axioms level_size
#print axioms fertile_iff
#print axioms half_iff
#print axioms inversion
#print axioms read
#print axioms mirrored
#print axioms reflected
#print axioms symmetric
#print axioms opposite
#print axioms side_bound
#print axioms doubled
#print axioms growth
#print axioms recover
#print axioms separate
#print axioms edge
#print axioms initial
#print axioms holes_subset
#print axioms distinct
#print axioms fresh
#print axioms no_miss
#print axioms triggers
#print axioms keep_iff
#print axioms deleted
#print axioms ledger_size
#print axioms size
#print axioms discount
#print axioms positive
#print axioms quiet
#print axioms real
#print axioms strict
#print axioms stamped
#print axioms included
#print axioms tally
#print axioms dictionary
#print axioms cover
#print axioms event_bound
#print axioms quiet_iff
#print axioms seen_iff
#print axioms realized
#print axioms least
#print axioms observed_size
#print axioms local_bound
#print axioms silent
#print axioms deadline
#print axioms formula
#print axioms signed
#print axioms balanced_repeat
#print axioms accounted
#print axioms finite
#print axioms finite_prefix

end LangtonsAnt.BlackCountBound.Sluice
