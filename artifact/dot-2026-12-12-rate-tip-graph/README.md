# An exact finite graph for odd single-mark trains

Run `bash check.sh "$LEAN_PATH"` under Lean 4.36.0 with **FringeSowing**
and its transitive imports. The script performs a fresh ten-module build
and compares the strict axiom logs. No instance, table or external generator
is used.

Namespace `LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph`.
Fix m > 0, q = 2m+1, C′ = floor((m+1)/2) · 2^((m−1)m/2).
`Occurs m` means that on *some* legitimate initial view there is a
marked departure t such that the mark at t+j is present exactly when
j mod q = 0, for every j ≥ 0. Earlier marks are unconstrained.

## One partial transition

A vertex is a bounded pair consisting of an eastern lag index and an
interior triangular word. Its generated board fills the outer diagonal
black. There are C′ candidate pairs. `arc m a` first checks that the
generated board actually has address a. It observes three complete
q-tick intervals, with fresh-wall and heading conditions encoded by
`scan`. Success returns the address at the second endpoint, i.e. after
2q ticks. This is a 3q observation horizon, not a bound on computation
time. There is at most one outgoing edge. Both endpoints are bounded.

The **third** interval certifies one real interval at the next eastern
launch. The compressed address need not determine all outer bits there.
That extra interval verifies the only potential queries to that old
outer diagonal. The remaining guard is strict, and the new white walls
are regenerated on the original trajectory. In particular:

* `image_iff` uses an actual first interval as premise; it is not a
  sufficiency assertion about a bare address on an arbitrary board.
* `walk_actual`: given that first interval on s, X, Y, a walk of n edges
  from its address ends at b iff **the same board** has a trail of
  2n+1 intervals and its actual address after 2n intervals is b.
* `loop_actual` and `loop_model`: a positive k-edge return forces
  translation from physical state time zero, period q·2k and drift
  (k,−k). The canonical finite-list model marks exactly the departures
  j such that (j+1) mod q = 0. No primitivity of k is assumed.

## Equivalent global and finite tests

* `path_iff`, `possible_iff`: existence is equivalent to a bounded
  starting vertex surviving C′ edges. `possible` is a terminating
  Boolean decision.
* `loop_iff`: equivalently there is a bounded vertex on a positive
  return of length at most C′.
* `bounded_dual`, `global_negative`: nonexistence is equivalent to a
  natural rank strictly decreasing on each **defined** edge, with a
  witness everywhere below C′. A witness is the capped number of
  transitions to failure. Sinks have no descent obligation.
  `audit` checks bounded vertices and their outgoing arcs only.
* `rank_iff`, `finite_negative`: for any n > 0, a rank below n exists
  iff there is no physical eastern trail of 2n+1 intervals. A passing
  audit then rules out 2q+2n+2 exact q-gaps in any legitimate view by
  `excludes_gaps`. This is a conditional finite bound, not an assertion
  of a passing rank at any particular spacing.

The global equivalences are for a **fixed spacing**. They do not make
direct enumeration practical: even for q=25, C′ is 6·2^66. No q=25
search, numerical exclusion, or decision of the highway conjecture is
claimed here.
