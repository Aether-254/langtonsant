# Detecting cycles in one deterministic column graph

With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` using an absolute
module search path including `FoldExactEdge.olean` and its dependencies.
All seven modules are rebuilt in a fresh directory with warnings as
errors, then checked against their axiom reports.

All identifiers below are in `LangtonsAnt.FreshPieces.Fold`.
At a chosen horizon B the graph vertices are normalized lists. A
vertex l is `live B l` exactly when all preterminal launches return
within B steps each, the terminal launch does not return by B, and
at least one arrival into x=1 was seen during the terminal launch.
The edge is the deterministic `advance B l`, with labels `rise B l`
and `delay B l`. Neither v nor P is an input to these local checks.

`circuit B l n` tries n edges. On a nonempty live closed walk it
returns the displacement v and total period P. It checks no separate
guess for the displacement, terminal timing or successor signature.

* `circuit_sound`: any reported value gives a genuine FIFO success
  at l, for arbitrary B. Thus `test_highway` realizes it on a
  finite-support seed. No claim is made about isolated live vertices.
* `test_iff_circuit`: one horizon B handles all queried pairs
  v=(m,d), P with P ≤ B+2(m−1), for positive m. In particular the
  same graph handles many periods and displacements.
* `circuit_calibrated`: every partial sum and every intermediate
  signature on a closed walk is exact, even without the above bound.
* `circuit_exact` and `test_cutoff`: on a successful list the exact
  required B is `horizon v P l`, the maximum over all m phases of
  their preterminal return durations and terminal one-column delays.
  The computable maximum uses fuel P. `test_cutoff_bound` proves it
  is at most P−2(m−1), and `circuit_stable` gives monotonicity.
* `horizon_cycle` and `horizon_power`: marking another signature in
  the same cyclic word class, or using any positive multiple of the
  period and displacement, leaves that exact horizon unchanged.

These are kernel-checked equivalences. The transparent implementations
are intended as specifications and do not imply fast exhaustive search.
