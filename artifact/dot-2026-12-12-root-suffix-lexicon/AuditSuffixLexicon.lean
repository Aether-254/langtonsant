import SuffixLexicon

namespace LangtonsAnt.BlackCountBound.Lexicon

example (s : State) (a n : Nat) (ha : 5≤a) :
    ((n/28 : Nat) : Int) ≤ missCount s 5 a n+evictionCount s 5 a n :=
  from_size (by decide) ha (all_words s 5 a n) five

example (s : State) (n : Nat) :
    ((n/count 32 : Nat) : Int) ≤ missCount s 32 32 n+evictionCount s 32 32 n :=
  event_bound s (by decide) (Nat.le_refl _) n

example {W : Nat} (h : 5≤W) : count W<2^W := strict_discount h

example (s : State) (W a n : Nat) (hW : 0<W) (ha : W≤a) :
    ((n/(seen s W a n).length : Nat) : Int) ≤
      missCount s W a n+evictionCount s W a n :=
  local_bound s hW ha n

#print axioms mass
#print axioms events
#print axioms split
#print axioms mono
#print axioms empty
#print axioms strict
#print axioms injective
#print axioms distinct
#print axioms seen_iff
#print axioms observed
#print axioms least
#print axioms size
#print axioms included
#print axioms tally
#print axioms bound
#print axioms dictionary
#print axioms from_size
#print axioms local_bound
#print axioms repr
#print axioms physical
#print axioms all_words
#print axioms positive
#print axioms observed_size
#print axioms binary
#print axioms priced
#print axioms event_bound
#print axioms geometric_bound
#print axioms event_in_block
#print axioms flux
#print axioms signed
#print axioms signed_global
#print axioms accounted
#print axioms board
#print axioms finite
#print axioms finite_prefix
#print axioms candidate_bound
#print axioms five
#print axioms seven_eighths
#print axioms strict_discount
#print axioms geometric_discount
#print axioms compare
#print axioms sizes
#print axioms local_events
#print axioms repeated
#print axioms two_sided
#print axioms balanced_repeat
#print axioms window
#print axioms no_misses

end LangtonsAnt.BlackCountBound.Lexicon
