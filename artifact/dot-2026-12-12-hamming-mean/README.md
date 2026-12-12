# A uniform double-logarithmic mean lower bound

Run `bash artifact/dot-2026-12-12-hamming-mean/check.sh` with Lean
4.36.0. This stages only the named Lake roots and sibling proof
modules in a temporary directory. The public results are in
`LangtonsAnt.Hamming.Scales`.

Write L(n) = floor(3 max(0, floor(log₂ log₂ n) − 9) / 2), with L(0)
and L(1) equal to zero. The Lean definition `level` uses two integer
base-two logarithms, saturating natural subtraction, and integer
division. For every time offset T and window length n:

* `level_sparse`: at most n/(L(n)+1) of the n boards beginning at T
  differ from a chosen reference at at most L(n) cells. Both seed
  and reference may have infinite support. The reference is fixed
  within the window but may be chosen afresh for each window.
* `level_mean`, `snapshot_mean`: the sum of Hamming distances from
  any one comparison snapshot is at least n L(n). The general form
  applies to finite discrepancy covers from any fixed reference.
* `black_mean`, `finite_mean`: in particular the mean black-cell count
  of every finite seed is at least L(n). For duplicate-free finite
  input the executable state's list lengths are the exact counts.
* `imbalance_mean`: the sum of the net right-minus-left turn counts
  of prefixes ending at indices T,…,T+n−1 is at least
  n times (L(n) minus the initial black count).

## Proof

The multiscale exponent E(k) obeys 2^k E(k) ≤ 3^k. The shape and pose
overhead is at most 4096^E(k), so it can be absorbed at a cost of 4096
per exponent, not per full catalogue. The resulting uniform estimate
is D a ≤ n + (2^(3 k²) D)^E(k) for the radius-k hit count a and D ≥ 1.
Thus n ≥ 2^((3 k²+k+1) E(k)) implies (k+1) a ≤ n.

For a simple inverse, the cube of (3 k²+k+1) E(k) is at most 2^(27+2k).
The first 38 small polynomial/exponential comparisons are reduced by
the Lean kernel. Beyond that range the ratio decreases by a proved
one-step inequality. Taking k = L(n) gives the claimed hit bound;
each other instant contributes at least k+1 discrepancies.

These are coarse, asymptotic **window** bounds. They do not give
pointwise divergence of black-cell counts, eventual periodicity, or
a positive rate of escape of the head.
