# Four discrepancies escape every fixed finite set

For **every** Langton orbit, every fixed reference board c, and every
fixed finite set S of ignored cells, all sufficiently late snapshots
differ from c at **at least four distinct cells outside S**. No finite
support is required for either board. In particular, four black cells
eventually lie outside any prescribed finite box (the locations may
vary with time). This is a pointwise theorem, not just a density bound.

Main results in `LangtonsAnt.Hamming`:

* `two_bound`, `three_bound`: at most **1,027** and **149,184** visits
  in total to any Hamming ball of radius two and three respectively.
  These are upper bounds, not claimed sharp.
* `eventual_four`: every sufficiently late black support has size at
  least four. This supersedes the singleton-conditional floor from the
  low-black packet and uses neither singleton nor blank certificates.
* `except_bound`: ignoring m specified cells, at most 149,184 · 2^m
  visits have at most three discrepancies elsewhere.
  `escaping_difference` and `escaping_black` give the eventual forms.
* `cluster_four`: every cofinal low-black cluster with m persistent
  marks and cap k satisfies m+4 ≤ k, without a drift hypothesis.

## Argument

1. If a segment returns to the same position **and heading**, its
   endpoint boards differ somewhere in each of the four closed
   quadrants based there (`quadrant_change`). Otherwise trace-hull
   domination forbids both incident neighbors in that quadrant. The
   final incoming edge supplies a predecessor for the initial visit.
   The corner rule then fixes one read color at every visit, which
   cannot leave the vertex unchanged. Thus for a fixed pose, reference
   and quadrant, complete agreement in that quadrant happens at most once.
2. Anchor a radius-k ball at one hit. Every hit head is within distance
   k+1 of the anchor head in each coordinate. Keep those coordinate
   ranges and the at most k anchor discrepancy coordinates on each
   axis; their product is a fixed grid of at most (3k+3)^2 cells.
3. Each occupied discrepancy row or column **outside** the fixed
   coordinate lists contains at least two discrepancies. This uses
   the signed stripe residue between the anchor and the current hit;
   the anchor agrees with the reference along that stripe and both
   heads are off it. If k ≤ 3 there is at most one new coordinate
   per axis. Choose a closed quadrant avoiding both new coordinates.
   All discrepancies in that quadrant are in the fixed grid.
4. A hit with a grid discrepancy belongs to a radius-(k−1) ball
   around the reference with that grid bit flipped. Every other hit
   agrees on the chosen quadrant, so it occurs at most once per
   pose and quadrant. Hence the total cap satisfies
   N(k) ≤ (3k+3)^2 N(k−1) + 16(2k+3)^2 for k = 2,3, with N(1) = 3.
   Each ignored cell is handled by branching on its reference bit.

The argument does not bound the time of the last visit uniformly,
or prove finite occupancy at radius four: two new parallel stripes
can already carry four discrepancies. No highway conjecture is assumed.

## Checking

From the release root run
`bash artifact/dot-2026-12-12-hamming-four/check.sh` with Lean 4.36.0.
The script builds only the indicated release dependencies, recompiles
the required sibling sources (board-trace, low-black, hamming and hull)
in a temporary directory, and audits the public theorems.
