# Exact minimum hairpin delay

A bridge `Bridge s n` has an immediate standard highway in reverse
from the left endpoint `reverseC s`, and an immediate standard
highway forward from the right endpoint `run s n`. The two
period-104 **outward** displacement vectors must be equal. Thus
the two travel directions measured in forward time are opposite.

* `LangtonsAnt.Bilateral.Hairpin.at_least_three`: for **any board**,
  every such bridge has at least three edges.
* `attainable`: a finite board admits a bridge of length n if and
  only if n ≥ 3.
* `prescribed`: the very same equivalence holds if both physical
  onset clocks must be exactly n. These clocks are measured from
  s and from `returning s n = reverseC (run s n)`. Each minimizes
  over all positive translating position-and-heading periods.
* `at_three`: in a normalized shortest bridge the first edge is
  south and the two following turns are right, left. The only
  possible ordered pairs of forward and backward phases are
  (7,49), (7,67), (49,7), (49,97), (67,7), (67,97), (97,49),
  (97,67). This packet uses the list as a **necessary** restriction;
  it need not assume a witness exists for every listed pair.

## Proof

A meeting at a common instant is impossible by the simultaneous
phase catalogue. If a bridge has minimum length n+1, the backward
and forward standard tails cannot be prolonged another edge into
the middle. This places each phase in the 22 positive-onset cases,
independently of the initial board. In the reference frame where
the reverse of the left endpoint faces north at (0,0), the first
southward step restores exactly that reversed board. We screen
the seven possible words of length 0, 1 or 2 after that step.

Only conditions necessary on a radius-four square are used to
exclude the shorter words. A packed board comparison certified
by `comparison` accounts for every intervening query, including
the parity of flips. The seven words are stored in reverse time
order in `roll`: the surviving `[true,false]` encodes the
chronological reads false, true. Positive existence instead uses
the infinite trajectories of the separate staircase construction.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with the compiled
entries `BilateralElbow`, `HairpinClock` and their
dependencies. The claims concern two specified tails, not the
existence of standard tails for arbitrary finite starts.
