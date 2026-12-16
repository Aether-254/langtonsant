# A simultaneous rank profile and clipped Hamming bounds

Import `QuietRankClip` and open
`LangtonsAnt.BlackCountBound.Sluice.RankClip`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` on absolute compiled paths for
`QuietRank` and its transitive dependencies. The script rebuilds
in a fresh directory and compares all public theorem axiom
reports. Verify sources with `sha256sum -c SHA256SUMS.txt`.

## A pointwise result first

Fix any initial board (even infinite), snapshot n, and a
duplicate-free list xs of sites differing at n from **time zero**.
At every i, `count s xs i` is the number of sites of that fixed
list then differing from the same initial coloring. It vanishes
at zero. A hue C is the ordered pair of coordinate parities.

In one hue with m selected sites take decreasing radii
d₁,…,dₘ, where d is the maximum of 1 and the Chebyshev distance
to the head at n. Use the previous packet's heights

    hⱼ = max_{k≥j} (dₖ+2(k−j)),      1 ≤ j ≤ m.

Write φ for the residue modulo four of queries of hue C (`phase`,
`query`). For each rank of height h define

    η = (n+5+2h−φ) mod 4,
    L = n+2−2h−η,     Z = L+4h.

`each`, `alignment`, `endpoints`, `active`: 1≤L≤n<Z≤2n+3, and
on snapshots [L,Z) at least j selected sites of this hue differ
from the reference. In particular the displayed subtraction
never asks for a negative snapshot. These are guaranteed
intervals, not necessarily maximal intervals of disagreement.
Within a hue, increasing the rank by one moves both endpoints
inward by at least four snapshots (`nested`).

`profile s n xs i` counts all rank intervals containing i, over
all four hues. `pointwise` proves **simultaneously for every i**

    profile(i) ≤ count(i).

Ranks need not have disjoint time intervals. At a single i the
first k rank contributions of a hue fit inside that hue's count
clipped at k (`class_cap`). Only then are the disjoint hue counts
summed.

## Arbitrary windows and two separate one-sided bounds

`sum`, `window`: on any half-open window [a,z), summing

    max(0, min(z,Z)−max(a,L))

over the rank intervals gives the exact integral of the **lower
profile**, and hence a lower bound on the actual area. A reversed
or empty window has area zero. `unrestricted`, `global_window`
transfer the bounds to full Hamming distances by choosing all
sites different at n. This is still a finite list.

`previous`, `later`, `split`: each rank contributes

* 2h−1+η in the **prefix [0,n+1)**, including n;
* 2h+1−η in the **future [n+1,2n+3)**, excluding n.

`past` and `future` sum these contributions separately. They add
to 4 times the earlier `RankArea.cost` (the sum of heights).
The full-window identity is for the lower profile, not for
the measured area.

`prefix_only`, `future_only` bound the corresponding actual
areas below by past and future respectively. Simpler estimates
use M, the number of selected sites opposite the head's checker
sign at n, and H, the number of selected sites of the current
head's hue **if the head is selected**, zero otherwise:

    2 cost ≤ prefix area + M,
    2 cost ≤ future area + M + 2H.

The exceptional η=3 requires the head itself among the selected
sites (`Stamp`, `short`, `transfer`). `prefix_hamming` and
`future_hamming` give the corresponding unrestricted variants.
No future agreement, eventual clearing or escape is assumed.

## Small checked example

At n=15 for the finite-board three-site example from `QuietRank`,
past=29, future=35. Its measured restricted prefix area through
snapshot 15 is exactly 29 (`sample_split`, `sample_prefix`,
`sample_equal`). No general optimality of the profile or equality
for the future is asserted.
