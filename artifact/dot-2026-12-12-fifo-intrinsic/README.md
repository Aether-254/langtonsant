# Period-independent physical column graph

With Lean 4.36.0, run `bash check.sh "$LEAN_PATH"` using an absolute
module search path containing `FoldPrimitiveOrbit.olean` and its
dependencies. This recompiles all eight local modules with warnings as
errors in a fresh directory and compares the axiom reports.

All names below are in `LangtonsAnt.FreshPieces.Fold`. The physical
objects here have no period, strip or finite-support premise.

* `Complete s X Y l t`: the ant starts west of the initially white
  half-plane x ≥ X and eventually stays in it. The first east arrival
  height is Y. The subsequent east arrival heights, minus Y, form l
  in chronological order with duplicates. The last arrival time is t.
* `Complete.reference` reconstructs the full future on that half-plane
  from the signature, at any preparation fuel F ≥ t. `Complete.matching`
  identifies corresponding tails even on different trajectories.
  `Complete.pump` shows that two occurrences on one trajectory at
  distinct ordered columns give a translation from the earlier t.
* `Link l r d q` means that two consecutive complete cuts on **some**
  trajectory have these signatures, change d in first height, and
  delay q between final arrivals. `Link.stable` gives the values of
  `advance`, `rise`, and `delay` for every sufficiently large fuel.
  `Link.unique` makes this a partial function, including both labels.
* `Route n l r d q` composes n such edges with summed rise and delay.
  Different edges may use entirely different physical witnesses.
  `Complete.route_iff` identifies a route from l with the corresponding
  later complete cut at **every** occurrence of l. `Route.pump`
  realizes a positive-length circuit on a finite-support synthesized
  seed for every sufficiently large preparation fuel.
* For v=(m,d) with m > 0, `test_iff_route` equates the unrestricted
  FIFO test at l, v, P with an intrinsic m-edge circuit based at that
  very l, of total rise d and delay P. `possible_iff_route` quantifies
  over l. `Complete.test_highway` transports success back to every
  physical occurrence, from its final arrival time.

The graph is defined by physical realizability, not by an arbitrary
fuel-limited computation. No sufficiency is claimed for a bare cycle
of truncated numerical outputs. Neither existence of a cycle on every
trajectory nor a bounded transient follows.
