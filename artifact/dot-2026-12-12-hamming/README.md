# Uniform escape in density from Hamming balls

All theorems below are in `LangtonsAnt.Hamming`. A board may have
infinite support. A hit to the radius-k ball about c means that the
observed board differs from c in at most k places on the **whole**
lattice; the pose need not match.

* `ball_count`: on any n-step interval (including its initial but not
  its terminal snapshot), D times the number of hits is at most
  n + loss(k,D). The loss is uniform in the initial state and center.
* `ball_sparse`: once n ≥ loss(k,2D), D times the number of hits is
  at most n. Thus the upper Banach density is zero for every fixed
  radius. The center can be chosen separately for each interval.
* `low_sparse` / `low_samples`: the all-white center gives the
  analogous bound for times with at most k black cells.
* `average` / `black_average`: for n ≥ loss(2K,4), every list of
  discrepancy covers over such a window has total length at least Kn.
  In particular, the average black support size on finite-support
  orbits tends to infinity uniformly in seed and time origin.
  `snapshot_average` states the mean-distance result using actual
  Hamming distances to any snapshot of the same orbit, on any board.
* `twin_domino`: two snapshots differing at precisely two cells differ
  on a pair of grid neighbors. `shell_two` bounds visits to the
  radius-one sphere by two; `one_three` bounds visits to its closed
  ball by three. `three_sharp` attains three on every three-step window
  when the center is the middle board.

## Proof and constants

1. Changes on a stripe containing only one of two discrepancies force
   a head on that stripe with a specific incoming axis. Hence the two
   cells cannot differ in both coordinates, and the crossed-stripe
   theorem excludes a gap in the remaining coordinate. Three distinct
   singleton marks cannot be pairwise grid neighbors. Board injectivity
   also allows at most one exact hit to the center.
2. All radius-k hits have head positions at pairwise sup distance at
   most k+1 by the board displacement inequality. For a **localized**
   hit, all discrepancies are within distance L of its head. Anchor at
   any hit: all localized boards come from at most k discrepancies in a
   single square of radius L+k+1. Enumerating lists and using board
   injectivity bounds their total number by
   B(k,L) = ((2(L+k+1)+1)^2+1)^k, independent of duration.
3. In a length-L block containing a **remote** hit, take a discrepancy
   farther than L from that hit's head. The cell is untouched throughout
   the block. Flip that one bit of the **reference**, not of the orbit:
   all radius-k hits in the block become radius-(k−1) hits.
4. Use induction on k with L = loss(k−1,2D)+1, tile the interval by
   blocks, and allow D·L for a short remainder. The resulting explicit
   recurrence is loss(0,D) = D, loss(1,D) = 3D, and for k ≥ 2,
   loss(k,D) = D·(B(k,L)+L). For each fixed k this is polynomial in D,
   though the exponents and constants are deliberately coarse.

This is a density and average theorem. It does **not** establish that
every bounded ball is visited only finitely often, that the black count
tends to infinity pointwise, or that the ant has a translating tail.

## Check

From the release root with Lean 4.36.0, run
`bash artifact/dot-2026-12-12-hamming/check.sh`. The script uses
`+PeriodicGrowthResidue`, the sibling board-trace packet, and just
`LowSnapshots.lean` from the sibling low-black packet. It recompiles
the listed sources in a temporary directory and audits public theorems.
