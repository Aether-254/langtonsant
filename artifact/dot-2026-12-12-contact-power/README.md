# Discovery clocks for Hamming-ball hits

Run `bash check.sh` here with the release Lean 4.36.0 toolchain. Namespace
`LangtonsAnt.Hamming.Contact`. The initial board and fixed reference
board are **arbitrary**. The latter may be chosen separately for each
window. A hit means at most k mismatches anywhere on the infinite board.

## Results

Let a be the number of hits in any n consecutive observations. For
every integer D ≥ 1, `ball_bound` and `ball_power` give

    D a ≤ n + (C(k) D)^E(k),
    a^E(k) ≤ (3 C(k))^E(k) n^(E(k)−1).

Both statements include the empty window. `sample_power` handles any
duplicate-free list of hit indices; `low_power` specializes to observations
with at most k black sites. E(0),…,E(3) are one, and

    E(k+4) = E(k+3) + E(k).

At radii 4 through 8 the respective count bounds are O(√n), O(n^(2/3)),
O(n^(3/4)), O(n^(4/5)) and O(n^(6/7)). C is explicit in `ContactBound`;
the improvement over the earlier multiscale bounds is in the exponents,
not in the constants.

Write L = max(0, 2 floor(log₂(floor(log₂ n))) − 12), using Lean's
natural-number `log2` with `log2 0 = 0`. Then `level_sparse` bounds
radius-L hits by n/(L+1). This implies a **mean**, not pointwise,
lower bound of L for the Hamming distance to any one reference board
(`level_mean` for covers and `snapshot_mean` for exact distances to a
chosen snapshot). `finite_mean` specializes to black support size for
duplicate-free finite seeds; `imbalance_mean` gives the corresponding
integrated net turn imbalance with the initial black count subtracted.

No finite last visit at radius four, pointwise divergence at arbitrary
radius, or eventual highway is inferred here.

## Why count contacts rather than positions?

* Fix a hit with exactly k errors and a comparison board b initially
  equal to the reference. Starting at the hit's pose, run the comparison
  for B^E(j) observations, B=C(k)D, where j errors have been corrected.
  If it reads **any** as-yet-uncorrected error, record just the index,
  toggle that location on b, and restart from the original pose.
  The index determines the location; there is no two-coordinate search
  or assumption that the comparison is a highway.
* Stop after k−3 such indices. The hit now belongs to a radius-three
  ball, which has a uniform finite visit bound. There are only
  4(2k+3)² possible poses by the anchor lemma. The product of the
  index ranges costs B^(E(k)−1), by `cost_all`.
* If a comparison reads none of the remaining errors, the actual and
  comparison runs have the same poses throughout the forward interval.
  All k−j uncorrected errors remain discrepancies from the original
  reference throughout that interval. In each aligned block of that
  length, pick its earliest such exceptional hit. Every hit after it
  in the block shares the frozen marks and hence is in a **single**
  radius-j ball with a changed reference. This uses no past comparison.
  Hits of radius below k are charged separately at j=k−1.
* Induction in k bounds these exceptional blocks, including the final
  incomplete one. Optimizing D by the earlier integer power lemma gives
  the displayed estimate.
* The dyadic inversion uses 5·21^k E(k) ≤ 3·29^k for k≥2,
  2(k+1) C(k) ≤ 2^budget(k), and (budget(k) E(k))² ≤ 2^(k+12).
  The last estimate uses one kernel-checked finite range up to 64 and
  a rational ratio estimate thereafter.
