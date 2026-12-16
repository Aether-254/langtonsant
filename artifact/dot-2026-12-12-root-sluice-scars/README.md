# Quiet startup and permanent black points

Import `QuietAnchors` and open
`LangtonsAnt.BlackCountBound.Sluice.Scars`. On Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietSkew` and its transitive dependencies. The script builds
fresh copies and compares all public theorem axiom reports.
Check sources with `sha256sum -c SHA256SUMS.txt`.

**Status:** exact equivalences and a conditional black-population
consequence. No unconditional permanent point, population
divergence, head transience, or highway conjecture is proved.

## Finite-width formula

Write P(W,a)=`Start.peak W a`, the largest n with neither black
misses nor black evictions on the n transitions [a,a+n), optimized
over all initial boards. Those transitions have n+1 snapshots.
For W>0 and a≤W let

    R(W,a) = a + P(W,a) − W.

A seed is covered at a when every initially black site is queried
in [0,a). An exposed query j is white and does not return to
the same position on (j,j+W], including j+W. The corresponding
eviction happens on transition j+W. The search for j starts at
**zero**, not a.

* `budget`, `model_bound`, `worst`: R is exactly the maximum
  first exposed index among covered seeds. Equivalently it is the
  maximum on the finite canonical models of the legal a-read
  dictionary. A covered seed has zero events on [a,W+m) iff it
  has no exposed query j<m.
* `mono`, `slope`, `step`: P(W,a)−W is nonnegative and
  nondecreasing in W at each fixed a, and changes only at
  multiples of four. This arithmetic extension covers all W,
  including W<a. P(0,a)=Q(0)=0 are coding conventions, not
  claims about width-zero cache dynamics.

## Fixed startup profile, unbounded width

A scar at j is a white query whose position is never visited
again. That point remains black from snapshot j+1 onward. A scar
among j≤K exists iff there are exposed queries among j≤K for
every finite W. This uses the finiteness of the timestamps.

* `cap`, `dictionary`: R(W,a)≤K at every width iff every
  covered a-seed has a scar at some j≤K. It suffices to quantify
  over the finite canonical dictionary.
* `bounded`, `canonical`, `stable`: at fixed a the existence of
  B with P(W,a)≤W+B at every W is equivalent to a scar somewhere
  on each covered seed, and to eventual equality P(W,a)=W+B
  for some B. In the latter equality the intercept B is precisely
  the largest first-scar index on the canonical dictionary minus
  a (`eventual`). No finite test that a query never returns is
  asserted.
* `failure`, `excess`: if the offsets are unbounded, one single
  fixed covered canonical seed works for all lengths B: for every
  B and all sufficiently large W it stays quiet on [a,a+W+B).
  The seed has no scar. In particular P(W,a)−W then tends to
  infinity.

## All finite boards

`Law` is ∀a, ∃B, ∀W, P(W,a)≤W+B. The intercept may depend on a.
Theorems `global`, `stabilization`, `cofinal`, `criterion`,
`supply` and `fixed` prove equivalence to each of:

1. Every finite-support seed has some scar.
2. Every fixed-a profile is eventually affine of slope one.
   Equivalently the bounded-intercept requirement holds for an
   unbounded set of prefix lengths a.
3. Every finite-support seed has some point eventually always
   black, without requiring a specified query.
4. Every finite-support seed eventually has arbitrarily large
   **fixed** sets of black points: for each K there are K distinct
   points and a threshold after which all stay black.

The passage to arbitrary seeds discards never queried initial
ink and preserves the trajectory and every read (`active`).
This is an existence argument; no effective last first-use time
is assumed. A permanently black site on one board might simply
be unqueried initial ink (`classify`), but covered seeds have
no such sites.

For the forward direction restart after any A and choose each
next scar strictly after all earlier indices. Earlier scar sites
cannot be queried again, so the chosen sites are distinct. After
their last visits, the same K sites stay black at every snapshot
and are never queried again. Thus `black` and `finite_black`
give black population tending to infinity **assuming Law**.
Black population growth alone is not asserted to imply Law.

Conversely `alternative` shows that failure of Law produces a
single covered canonical seed on which each fixed point is
white arbitrarily late. This is pointwise, not simultaneous.
The same seed realizes the long quiet windows at every later
start b≥a, with the width threshold allowed to depend on b and
B. The theorem `obstruction` also produces such unbounded
profiles from any failure of black-population divergence.
