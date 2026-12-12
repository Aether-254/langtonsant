# Multiscale power bounds for visits to a Hamming ball

Run `bash artifact/dot-2026-12-12-hamming-scales/check.sh` in this
checkout with Lean 4.36.0. This only needs the two named Lake roots
and the listed siblings; the proof modules and the audit compile in a
fresh directory. Results are in `LangtonsAnt.Hamming.Scales`.

## Statements

For any ant seed, any fixed comparison board (both may be infinite),
and any interval of n successive times, let a count snapshots differing
from that board at at most k cells. The comparison board may be chosen
separately for each interval. Put E = `degree k`, C = `coeff k`. Then:

- `ball_bound`: for every positive integer D, D a ≤ n + (C D)^E.
- `sparse`: if n ≥ (2 C D)^E then D a ≤ n.
- `ball_power`, `sample_power`: a^E ≤ (3 C)^E n^(E−1). The sample
  version applies to any list of distinct hit times in the interval.
- `low_power` specializes this to a list of snapshots each with at
  most k black cells.

| k | E | C | power of n in the count bound |
|---|---|---|---|
| 4 | 3 | 3580416 | 2/3 |
| 5 | 4 | 107412480 | 3/4 |
| 6 | 6 | 3866849280 | 5/6 |
| 7 | 9 | 162407669760 | 8/9 |

The first three concrete power inequalities are also checked as
`radius_four`, `radius_five`, `radius_six`. Constants are intentionally
loose. E(0),…,E(3) are 1 by earlier uniform finite-visit bounds. Above
that E(k) = 1 + floor((sum of E(j) for j < k)/2).

## Reason for the exponent

1. Sort the current discrepancies by decreasing sup-distance to the
   head. The i-th site is assigned scale B^E(k−i) (i starts at 1).
   If the scale fails, at least i distinct discrepancies stay frozen
   throughout a window of that length. Change the reference at all i
   sites simultaneously and apply the smaller-radius bound there.
   The actual ant orbit is never altered.
2. Otherwise the sum of the exponent labels is at most the sum of the
   earlier degrees. In a closed quadrant charge a label once per freely
   specified coordinate. A strict-interior site pays twice in one
   quadrant, a ray site once in two, and the vertex costs no coordinates.
   Some quadrant therefore has total cost at most E(k)−1. Its vertex
   bit is retained: zero coordinate cost does not mean dropping that site.
3. A list of coordinate exponents is a shape. At total cost d, at most
   2^(2k+d) shapes and (3B)^d coordinate lists per shape suffice. At
   fixed pose a specified quadrant determines at most one instant by
   `Hamming.clear_unique`. All hit heads have a common finite catalogue
   independent of time. This controls the whole ordinary part of the
   window at once, not once per block.
4. Take B proportional to D, sum the smaller-radius block costs and
   add the ordinary count. To obtain the power bound without real
   roots, take D = 1 + floor(2n/a) for a positive.

This improves the degree in the earlier uniform density estimates.
It does **not** prove finitely many visits to balls of radius ≥ 4,
pointwise divergence, or an eventual highway.
