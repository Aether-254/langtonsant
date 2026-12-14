# Diagonal width by directional charging

Import `FlintCertified` (direct dependency: `EmberCertified`). There is
no new numerical search. The previously certified four-label flow is
applied to a *side* of a row rather than requiring an entire four-hit row.

In `LangtonsAnt.OddTransit.Flint`, `period_width` gives for every
consistent word of diagonal drift (k,-k), with W its span in x+y,

    14W ≤ 3P + 12,
    4W + 2q + 2((k−q) mod 2) ≤ P,   q = floor(max(W−4,0)/3).

`physical_width` applies the same inequalities from the specified start
of a finite-support translating tail with nonzero diagonal displacement
of either sign. It uses the exact transverse span, not the width of an
arbitrary containing strip. `difference` bounds the transverse difference
of any two positions in the tail. There is no period cap or restriction on
the drift multiple. These are necessary conditions; the constants are not
asserted sharp.

## Why the coefficient improves

* At an interior odd row, the two opposite through visits must be black.
  Each has a separate white predecessor in its translating class. In a
  five-hit row the single remaining visit is white and bounces towards
  just one neighbor. Thus at least one side of the row is fully covered
  by the four labels. A four-hit row has both sides covered.
* On a seam covered this way on both sides the original two-strand
  reduction still applies: the only phase-cover lookups needed are at
  arrivals from, or departures into, the seam. The original flow,
  potential, and four-label certificate rule out every returning white
  label there. If one of these rows has four visits, the two doubled
  white lanes on its opposite side now force at least six visits on
  that opposite neighbor (when interior). This is proved for both
  local orientations without reversing the global time or drift.
* Give a five-hit row at most one unit to send to its uncovered side;
  each row with at least six hits can send two units to each side.
  A four-hit row has at least two incoming units: if some side receives
  none, the other neighbor has at least six visits. Thus three times
  a row's visits plus incoming units pays fourteen plus outgoing units.
  `local_charge` and `telescope` implement this accounting. It is an
  aggregate estimate, not a claim that each three-row window costs 14.
* Each wall and its first inner odd neighbor pay 18 units together,
  including the charge sent inwards. The delicate case is a singleton
  wall with five visits two rows in: the unmatched white there must
  be the immediate return or the side visit of the wall square. Both
  face the wall, so no inward charge is lost (`singleton_inward`).
  After summing, the translating-class parity ledger rounds the result.

## Replay

Lean 4.36.0: run `bash path/to/check.sh .` from the repository root or
`bash path/to/check.sh --direct` with the external import on LEAN_PATH.
The script checks all source hashes, rebuilds the ten modules in a
fresh temporary directory, and audits every public theorem for axioms.
