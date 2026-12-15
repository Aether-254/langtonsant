# Same outward direction with prescribed delay

This is a constructive statement, independent of any short-delay
exclusion. Normalize the reversed left endpoint to (0,0), facing
north. For every prescribed integer **T ≥ 3** there is a finite
forward state s with the following properties, proved by
`LangtonsAnt.Bilateral.Hairpin.all_long`:

* Starting at s, the **least** onset of any positive translating
  position-and-heading law is exactly T. The least onset of the
  fixed standard phase is T+37 if T is odd and T+34 if T is even.
* Starting at `reverseC (run s T)`, the corresponding least onsets
  are exactly T and T+7.
* Both **outward** highway laws have the **same** period-104 drift
  (2,−2): one observed going forward from the right endpoint, the
  other going backward from the left endpoint. The two velocities
  measured in forward time therefore have opposite signs.

Write n = ⌊(T−1)/2⌋. The explicit seed `launch n e`, with e true
for even T, has exactly n+33 initially black cells if odd and n+32
if even (`marks`, `marks_exact`, `marks_clean`, `marks_length`).
These are counts for the construction, not claimed lower bounds.
This packet does not exclude shorter bridges, classify every endpoint
phase, or determine the minimum possible ink for a given delay.

## Geometry

The initial reversed state has a fixed upper mask with phase 97.
After the first edge south, each right/left pair transfers one
staircase mark by a unit east and moves the head a unit southwest.
There are n such pairs, then a final right turn for even T. The
lower mask starts in phase 67 or 70 respectively. Its entire live
set lies at x+y ≤ −2n. The upper live set lies at x+y ≥ −1. The
additional site flipped in the even case is a certified hole of the
lower query set. This proves both **infinite** trajectories without
a length-dependent computation. The preceding read in each time
direction disagrees with the periodic continuation, excluding every
earlier positive-period onset by cancellation against the later law.

## Replay

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with the compiled
sibling entry `BilateralPairs` and transitive dependencies. The
construction uses neither the 104-by-104 bilateral catalogue nor an
assumption of eventual standardness for general finite boards.
