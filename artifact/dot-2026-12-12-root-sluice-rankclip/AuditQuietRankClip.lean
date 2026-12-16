import QuietRankClip

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip

open HueArea (count)
open RankArea (cost)
open Tubes (area)

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    ∀ i, profile s n xs i≤count s xs i := pointwise hd hb

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) (a z : Nat) :
    clipped s n xs a z≤area (count s xs) a z := window hd hb a z

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    past s n xs+future s n xs=4*cost s n xs := split hd hb

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*cost s n xs≤area (count s xs) 0 (n+1)+mismatch s n xs :=
  (prefix_only hd hb).2

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*cost s n xs≤area (count s xs) (n+1) (2*n+3)+mismatch s n xs+2*current s n xs :=
  (future_only hd hb).2

example : area (count RankArea.sample RankArea.exampleSites) 0 16=29 := sample_prefix

#print axioms clock
#print axioms query
#print axioms alignment
#print axioms endpoints
#print axioms active
#print axioms here
#print axioms short
#print axioms center
#print axioms extend
#print axioms transfer
#print axioms attained
#print axioms stamp
#print axioms each
#print axioms unit
#print axioms nested
#print axioms class_cap
#print axioms pointwise
#print axioms unrestricted
#print axioms sum_le
#print axioms series_le
#print axioms congr
#print axioms sum_add
#print axioms plus
#print axioms sum_mul
#print axioms scale
#print axioms repeats
#print axioms repetitions
#print axioms plain
#print axioms time_sum
#print axioms integrate
#print axioms single
#print axioms initial
#print axioms cut
#print axioms sum
#print axioms window
#print axioms global_window
#print axioms complete
#print axioms pieces
#print axioms previous
#print axioms later
#print axioms split
#print axioms correction
#print axioms past_bias
#print axioms future_bias
#print axioms travel
#print axioms sign
#print axioms tally
#print axioms bias_eq
#print axioms head_eq
#print axioms sample_split
#print axioms sample_prefix
#print axioms sample_equal
#print axioms prefix_only
#print axioms future_only
#print axioms prefix_hamming
#print axioms future_hamming

end LangtonsAnt.BlackCountBound.Sluice.RankClip
