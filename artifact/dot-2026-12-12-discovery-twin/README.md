# Two-arm spirals with a physical reversed traversal

Import `SnowTwinFamily`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin`.

For every pair of natural numbers B,D,

    D² ≤ 8B + 2D

suffices for a finite board with exactly B distinct initial marks
on which the n=2B+D queries at times [0,n) are pairwise distinct.
Every initial mark is queried. Consequently V=n sites are discovered,
W=B+D of them white. See `realized`.

For example, D = 1 + floor(√(8B+1)) is allowed. This is a **lower
construction** for the longest all-fresh prefix at fixed B; it is
not a claim that every board has D bounded by this formula. Small
mark counts already have other constructions. The boards vary
with the parameters.

## Two cuts

A trace ends at its still-unqueried position after n steps. In both
constructions every query of the second arm appears with its own
old bit, in reverse order. Reversal alone interchanges the turns;
reflection does so as well. The two switches cancel.
`Replays.flip_read` also gives the actual resulting flipped board
value at each of those queries. The first part is preserved on
both positions and colors, not merely on a geometric set of sites.

* Odd D=2(k+l)+1. The diagonal mirror joins two signed outward
  arms at a common endpoint outside both pasts. Query it exactly
  once, on white, between the two half-open traces. Its mark cost
  is zero. The two old pasts are on opposite strict sides of the
  endpoint. `pair` and `odd` require B ≥ k²+l².
* Even D=2(k+l). The axial mirror places the second arm's open end
  one step behind the initial coil's head, with no extra query
  and no extra mark. Signed coordinates give v>v(head) for the
  first past and v≤v(head) for the reflected second past; the
  latter inequality uses the strict integer front and the one-step
  shift. `side_pair` and `even` require B ≥ k(k−1)+l².

Any excess marks go onto complete pairs of an extended arm, not
onto unused scenery. The balance argument splits k+l as equally
as possible, assigning the larger half to k. Zero-length parts
are permitted.

`SnowTwinRecord` strengthens the finite paint-and-push operation.
`SnowTwinMirror` proves the reverse induction. `SnowTwinJoin`
gives the ordered-prefix statements with and without a seam;
`SnowTwinAxes` instantiates the mirrors. `SnowTwinSplice` and
`SnowTwinFamily` construct and balance the two actual traces.

Run `bash check.sh` for the source manifest, strict Lean replay
and axiom audit. The audit preserves Lean's original line wrapping.
