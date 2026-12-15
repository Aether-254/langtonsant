# Two-lane projection with no extra four-tick end reserve

`import TwinTautView`, namespace `LangtonsAnt.RankPorts.TwinWall.Word`.
For a positive-depth word let C be the sum of inward crossings over
the projected cuts and J the crossing count at the last of those cuts.
The new `taut_iff` criterion is

    w.Taut ↔ 2(C+J) ≤ w.horizon.ticks.

This is an additive interface: the older `Projectable` predicate and its
criterion with +4 are unchanged. Every `Projectable` word is `Taut`, and
the latter suffices for row and strip legality, smallness, compatibility
with the next face, and the cut reserve inequality `taut_reserve_ok`.
The horizon remains subject to `WideHorizon` (in particular ≤148);
the physical period is not bounded by this artificial horizon.

## Proof

The bill counts one tick per live phase and three extra per exit.
After cutting at an inactive phase, each one-price phase is followed
by another live phase at the next raw index. Applying the generic
four-tick gap lemma to a synthetic endpoint four raw positions later
shows that **every live timestamp already leaves four ticks in the
bill**, including the final one. For a decreasing lift height this
absorbs the translation across the compressed seam; for a
nondecreasing height, the old gap result at H+4 implies the result at H.
No synthetic endpoint is inserted into the actual word.

`Vault.Window.covered_gap` is independent of the number of lanes.
`Vault.Wall.ant_covered` uses the partner height estimate for nonzero
drift and bounded gauges. The two-lane specialization then transfers
stable ordering and physical turns into the same matrices as before.
This is a sufficient projection mechanism, not a converse for arbitrary
encodings and not a new period exclusion or existence claim.

## Replay

Use the existing Vault and two-lane projection dependencies
(`VaultPartner`, `TwinProjection` and their imports). With Lean 4.36.0
and those prerequisites on the import path, run `bash check.sh --direct`.
The three modules are symbolic and do not start a numerical traversal.
