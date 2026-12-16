import QuietRank

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea

open RangePower.Root.Phase (Hue hue part)
open XorArea (support)
open HueArea (energy)

example {s : State} {n : Nat} {xs ys : List Point} {D j : Nat} (h : Band s n D ys)
    (hy : ys⊆xs) (hj : 0<j) (hr : j≤ys.length) :
    4*(D+2*(ys.length-j))≤Tubes.area (active (HueArea.count s xs) j) 0 (2*n+3) :=
  level h hy hj hr

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup)
    (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    4*cost s n xs≤volume s n xs ∧ volume s n xs≤hamming s n :=
  local_bill hd hb

example (s : State) (n : Nat) :
    4*cost s n (support s n)≤hamming s n := global_bill s n

example {s : State} {n : Nat} {xs : List Point} (hd : xs.Nodup) :
    cost s n xs=energy xs ↔ ∀ C, Regular s n (part C xs) := exact_bill hd

example {s : State} {n B : Nat} (ha : hamming s n<4*(energy (support s n)+B+1)) :
    ∀ p∈support s n, radius s n p+1≤2*(part (hue p) (support s n)).length+B :=
  (confinement ha).2

example : 64≤volume sample 15 exampleSites := example_area

#print axioms radial
#print axioms positive
#print axioms frame
#print axioms clear
#print axioms center
#print axioms monotone
#print axioms lens
#print axioms level
#print axioms clip
#print axioms member
#print axioms band
#print axioms dominate
#print axioms ceiling
#print axioms rank_bound
#print axioms least
#print axioms threshold
#print axioms slices
#print axioms bound
#print axioms all
#print axioms base
#print axioms improved
#print axioms partial_bill
#print axioms gain
#print axioms square
#print axioms peak_le
#print axioms exact_height
#print axioms slope
#print axioms farthest
#print axioms shift_size
#print axioms shift
#print axioms first
#print axioms step
#print axioms admissible
#print axioms spaced
#print axioms minimum
#print axioms optimum
#print axioms sum_perm
#print axioms moment_le
#print axioms class_bound
#print axioms four
#print axioms depth_sum
#print axioms spatial
#print axioms augmented
#print axioms one
#print axioms shifted
#print axioms energy_le
#print axioms outlier
#print axioms ordinary
#print axioms cheap
#print axioms free
#print axioms equals
#print axioms exact_bill
#print axioms near
#print axioms rigidity
#print axioms example_trace
#print axioms example_radii
#print axioms example_bill
#print axioms example_single
#print axioms example_area
#print axioms local_bill
#print axioms global_bill
#print axioms projection
#print axioms confinement
#print axioms equality_test

end LangtonsAnt.BlackCountBound.Sluice.RankArea
