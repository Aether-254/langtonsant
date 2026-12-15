# A finite shuttle with a provably *first* quadratic highway onset

All definitions below are in `LangtonsAnt.Shuttle`. The index n is a
natural number, starting at 0. The start `finish n` faces north at
(2,0). There are no assumptions on how other finite starts behave.

* `marks_iff`, `marks_nodup`, `marks_length`: its complete black set
  is a duplicate-free list of **10n+49** points.
* `exact_rectangle`: the *exact* bounding rectangle is x=0 through 7,
  y=−2n−11 through 2n+4. Thus the vertical diameter D is **4n+15**
  (D+1 integer rows), also the larger coordinate span.
* `first_physical`: the earliest possible onset of `HighwayFrom`
  for **any positive period and any drift** is
  **T = 8n² + 60n + 41 = (D²−143)/2**. Period 104 and drift (−2,−2)
  work at T. This is a statement about poses, not whole-board periodicity.
* `first_standard`: the earliest onset of `StandardHighwayFrom`
  for any drift, with the project's fixed phase of `standardColor`,
  is **U = T + 25 = (D²−93)/2**. The difference is a phase effect.
* `quadratic` bundles both first-onset assertions, the support list,
  and finiteness; `clocks` proves the diameter formulas.

## Construction

Use bit i for column i (0..4). The nonnegative rows, starting at 0,
have masks 10,6,17 followed by n+1 copies of the pair 9,23. The
negative rows, starting at −1 and descending, have the five-bit
complements of 4,10,6,17 and then n copies of 9,23 (also complemented).
This upper body has 10n+25 black cells.

Put Y=−2n−5. On the entire half-plane y≤Y use the original
`highwaySeed` after 80 steps, translating (0,−2) to (3,Y).
The restriction of this tile contains 24 black cells. All other points
are white. This is a finite start, *not* the infinite recurrent shuttle.

## Why no earlier period works

`ShuttleRail` proves the finite-reserve version of the two-row
shuttle. At K=8n²+60n+40 the last descent has reached (4,Y+1)
facing south. At K+1 the position and heading agree with translated
seed phase 79. At K+2 they agree with phase 80, and the full lower
half-plane matches. `lower_future` in `ShuttleGate` checks that the seed never queries
above its phase-80 row again, using just one period and the verified
translation law. Thus all future poses agree.

At K the heading is south, unlike phase 78 (north). Any proposed
positive period Q valid at K would reproduce that heading at K+104Q.
But the standard future forces north there. This excludes *every*
earlier period, not just 104. The first canonical read phase follows
from minimality of the seed read period, separately from the pose
obstruction.

This construction gives quadratic lower bounds on worst-case onset
even in a strip of **eight initial columns**. It is not a universal
upper bound, nor a proof of capture for arbitrary starts.

## Replay

With Lean 4.36.0 on PATH, run `bash check.sh`. This uses the release
`BlankHighway` and the four listed sibling shuttle source modules;
it does not import the Loom or finite-window threshold certificates.
The audit prints every theorem in the eight new proof modules.
