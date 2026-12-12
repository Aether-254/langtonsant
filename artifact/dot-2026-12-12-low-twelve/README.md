# Twelve black cells outside any prescribed finite set, eventually

Run `bash artifact/dot-2026-12-12-low-twelve/check.sh` with Lean
4.36.0. The only Lake roots needed are `PeriodicGrowthResidue` and
`Symmetry`. The named sibling modules, these five proof files and
the axiom audit compile in a fresh directory.

## Results

- `LangtonsAnt.LowBlack.escaping_twelve s xs`: for any seed and any
  fixed list xs of positions, all sufficiently late boards have a
  duplicate-free list of twelve black cells disjoint from xs.
  `outside_twelve` is the cover version and `eventual_twelve` is the
  whole-board floor. In particular these are pointwise results, not
  statements about densities or averages.
- `LangtonsAnt.LowBlack.Cluster.excess_twelve c`: persistent black
  cells do not count against the twelve escaping marks.
- `LangtonsAnt.VirginCorner.Wide.excursion`: after an excursion into
  a fresh half-plane that reaches at least the third column and ends
  west of that half-plane, the final three visited columns retain
  at least six black cells together. The rest of the initial board
  need not be white, finite, or free of obstacles.

## The three-column certificate

The finite patch consists of 0 ≤ x ≤ 2 and 0 ≤ y ≤ 3. It is entered
from west or south and cannot be crossed to the east or north. A
mask has bit x + 3y at cell (x,y). Two lists of 150 and 203 masks
are witnesses for outside configurations at even and odd axis parity.
For every listed mask the kernel checks every compatible entry;
within twenty steps the local run exits with a listed mask or violates
a wall. The bitset lookup is proved equivalent to list membership.
The kernel also checks the asserted exit condition. Neither the search
that suggested the masks nor a native evaluation oracle is trusted.

If the left column is restored and either of the other top cells is
black, then (1,3) is black and one of the following holds:

1. (1,1) is black.
2. Both (2,2) and (2,0) are black.

Place this patch at the highest mark in the final two columns if the
third-last column is restored. In either case one occupied column
has two marks of equal checker sign and therefore at least four marks
by the mod-four stripe balance. The other column has at least two.
If the third-last column is not restored, its own pair adds to the
previously proved four-mark bound for the last two columns.

## General local-to-global interface

`VirginCorner.Charge d m` requires m black marks in a fresh half-plane
after a return from depth d (the first column has depth zero).
`Charge.escape` and `Charge.excess` double that cost: a late bounded
head has far witnesses in all closed quadrants; these force a pair of
opposite excursions, whose marks lie on strictly disjoint sides.
`six_charge` is the unconditional instance d=2, m=6.

`divergence_of_unbounded_charge` is a **conditional sufficient
criterion** for pointwise divergence. No unbounded family of such
charges is proved here. Neither full divergence nor eventual standard
highway behavior follows from the numerical twelve-mark floor.
