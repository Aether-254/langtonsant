# Boolean lower certificates and a complete lasso active profile

A site is active at lag i if black then and subsequently queried,
including the current query. `LangtonsAnt.Bilateral.Active.Witness`
computes the active count at **every** lag of a realizable lasso:
a finite prefix u followed by a nonempty repeating word w.

`marks u w i` starts from the finite seed of LassoSeed run for i
moves. Keep each currently black site whose precomputed finite
list of absolute query times contains some N≥i. Remove duplicates.
`stock` proves exact membership. `profile` transports the count
test to any other source with that complete tape, even a source
with infinite support. No rotations or separate seed choices at
later lags are needed.

For a pure period starting immediately, `check k q w` first
verifies realizability of w. Require at most k active marks at
time zero, and at least q snapshots with at most k active marks
in [0,|w|). `lower k q Q` asks if any length-Q word passes.
`lower_iff` proves this equivalent to `Optimum.Pair k q Q`.
A period of zero never passes. No least-period test is intended.
The upper bound, positive rate and matching search are separate;
no enumeration was executed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveTrace`, `LassoSeed` and their dependencies. The lasso source
is in `artifact/dot-2026-12-12-lasso-seed` (its check script lists
the prerequisites, including the separate lasso-review package).
Both modules here are rebuilt and all 16 theorem axiom reports
compared exactly.
