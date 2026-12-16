import QuietRankEdge

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge

open RankClip (profile)
open RankArea (cost Regular)
open RangePower.Root.Phase (part)
open HueArea (energy)
open Tubes (area)

variable {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
  (hb : ∀ p∈xs, s.board p≠(run s n).board p)

include hd hb in
example (i : Nat) : edges s n xs true i+edges s n xs false i≤1 := combined hd hb i

include hd hb in
example (i : Nat) : tent n xs.length i≤profile s n xs i :=
  (triangle hd hb i).1

include hd hb in
example : 4*cost s n xs=xs.length*xs.length+area (idle (profile s n xs)) 0 (2*n+3) :=
  identity hd hb

include hd hb in
example : area (idle (profile s n xs)) 0 (2*n+3)=spread xs+4*(cost s n xs-energy xs) :=
  decomposition hd hb

include hd hb in
example : profile s n xs=tent n xs.length ↔ Balanced xs ∧ ∀ C, Regular s n (part C xs) :=
  geometric hd hb

example (t : State) (k : Nat) :
    let ys := XorArea.support t k
    let u := early t k ys
    let v := late t k ys
    ys.length*ys.length+u*u+v*v≤RankArea.hamming t k :=
  full t k

#print axioms assigned
#print axioms actual
#print axioms separated
#print axioms no_tie
#print axioms empty
#print axioms hue_cap
#print axioms cap
#print axioms starts
#print axioms ends
#print axioms combined
#print axioms pulse_balance
#print axioms balance
#print axioms peak
#print axioms start_zero
#print axioms end_zero
#print axioms rising
#print axioms falling
#print axioms lip
#print axioms zero
#print axioms last
#print axioms single
#print axioms chain
#print axioms sub
#print axioms bounds
#print axioms multiplier
#print axioms holds
#print axioms toll
#print axioms trapezoid
#print axioms up
#print axioms down
#print axioms triangle
#print axioms prior
#print axioms later
#print axioms identity
#print axioms elapsed
#print axioms prior_toll
#print axioms later_toll
#print axioms surcharge
#print axioms cut_prior
#print axioms cut_later
#print axioms upper
#print axioms blend
#print axioms early_account
#print axioms late_account
#print axioms surround
#print axioms prefix_tight
#print axioms future_tight
#print axioms tight
#print axioms minimal
#print axioms exact_triangle
#print axioms gap
#print axioms gap_eq
#print axioms arithmetic
#print axioms spread_eq
#print axioms balanced
#print axioms decomposition
#print axioms geometric
#print axioms divisible
#print axioms observable
#print axioms full

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
