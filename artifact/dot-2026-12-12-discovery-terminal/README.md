# A full-discovery family at every exact initial count

Import `SnowEnvelope`. Statements are in
`LangtonsAnt.Oblique.Clock.Snow.Spiral`.

For any natural B,r with **r² ≤ 4B+1**, put n=2B+3+r.
There is a single finite initial board with exactly B distinct
black sites such that in [0,n):

* every queried position is new;
* all B initial marks are queried;
* V=n and W=B+3+r, for distinct queries and distinct initially
  white queries respectively.

`exact_marks` states this directly. In particular one can always
take n=2B+3+⌊√(4B+1)⌋. `full_prefix` also gives all shorter
prefixes on exact-count starts, without requiring every mark to
have been used in the shorter observation.

## Construction

In signed diagonal coordinates, start with the established
`coils` construction. The final straight staircase need not stop
at the next nominal corner.

* For r=2k, complete k half-circuits, take the usual first side,
  continue for B−k²+1 pairs on the second side, and make one
  final unpainted query.
* For r=2k+1, complete k+1 half-circuits, take B−k(k+1) pairs
  on the first side, and make two final unpainted queries.

Each extension uses `Trace.push`: all necessary ink is on the
initial board, not supplied mid-run. Half-open strips and the
one-point fringe condition prove absence of repeated queries.
The two parity cases include k=0 and zero additional pairs
where applicable.

## Scope

`coverage` calculates exactly when this family reaches the
integer target floor((5B+10)/2) for B>0, or 4 when B=0:
B=0,…,7 or B=9. The theorem checks eligibility of this family,
not impossibility for arbitrary trajectories. `obstruction`
applies every family member to a proposed universal affine price.
These experiments depend on B; no single finite seed with an
infinite fresh trajectory is asserted.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.
