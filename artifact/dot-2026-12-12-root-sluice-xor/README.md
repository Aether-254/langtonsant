# XOR area across arbitrary crossed stripes

Import `QuietXor` and open
`LangtonsAnt.BlackCountBound.Sluice.XorArea`. On Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietHueEnergy` and its transitive dependencies. The script builds
fresh copies and compares all public theorem axiom reports.
Verify sources with `sha256sum -c SHA256SUMS.txt`.

The reference coloring is **always the initial board**, snapshot
0 of the chosen run. `support s m` is the duplicate-free list of
sites differing from that reference at snapshot m, including
both newly black and erased sites. This list is empty at zero
and finite at each m even on boards with infinite initial ink.
`Tubes.area f a z` sums f on snapshots [a,z), excluding z; all
natural subtractions saturate at 0. No negative-time snapshots
are counted.

## A finite band near the current head

At snapshot n suppose the signed coordinate of the head has
advanced **strictly more than K** from its initial value. Use
b=false for columns or b=true for rows; up=true takes the raw
coordinate, up=false its negative. Choose the K parallel stripes
at depths 1,…,K immediately behind the head. `focus` fixes the
sites of these stripes differing at n; at each snapshot in the
sum we count **only sites of that fixed set** then differing from
the reference. They need not stay continuously different.

* `short`: at least 4K(K+1) incidences on
  [max(0,n−2K), n+2K+2). `hamming` consequently gives this bound
  for the sum of the full Hamming distances from the initial board.
* `extended`: at least 4K(K+3)−8E incidences on
  [max(0,n−2K−4), n+2K+6), where E (`loss`) counts just those
  chosen stripes having **exactly two** differences at n, one
  erased and one newly black. There is no adjacency hypothesis.
* `monochrome`: E vanishes if each chosen stripe has a constant
  initial color. Different stripes may use different colors.
  `finite`: for a finite initial board E is at most the smaller
  black-list length at snapshots 0 and n.

## Why this sum is valid

For one stripe strictly between the initial and current head
coordinates, write D for its distance from the current head.
The signed checker residue supplies a pair of distinct changes;
their individual charges give 8D. Two changes of equal checker
sign on that stripe have a common time phase, forcing another
eight incidences in the longer window. If no such pair exists,
the stripe has just two changes, of opposite initial colors.
This is a necessary exception, not a claim that the discount is
attained there.

`plain` and `ledger` aggregate these charges over **any** list
of distinct crossed stripes on one axis, of depths D≤K. At every
snapshot the site sets are disjoint across stripes. Rows and
columns are not added together. The bounds concern sums over
time, not static black population, distinct site counts over
the interval, or an asymptotic density. No sharpness is claimed.
