# The five-column recurrent shuttle

The width-four transience result is sharp. Here **width means the number
of allowed columns**, not the difference between the two extreme abscissae.

In `LangtonsAnt.Shuttle`, `seed` starts at (2,0), facing north. It has
**infinite** support, all within columns 0 to 4. Number the columns
0,1,2,3,4 and let bit i of the row mask say whether column i is black.
The rows are:

* from y=0 upward: `10, 6, 17, 9, 23, 9, 23, …`;
* from y=−1 downward: the five-bit complements of
  `4, 10, 6, 17, 9, 23, 9, 23, …`.

`ShuttleSeed.lean` proves that **every** position of the orbit stays
in these five columns, and its position and heading are (2,0), north at
every time `8*n*n + 48*n`. The board does not have to recur. In fact,
the proof tracks a growing pair of transit corridors on the two sides.
This is not a counterexample to the finite-support highway conjecture.

## Exact mechanism

`ShuttlePair` checks a horizontal turn followed by a vertical one,
including the intermediate position. `ShuttleEdge` stores both rays
at the crossed edge. Vertical reflection plus color complementation
lets the same proof run in either direction.

At the nth checkpoint each outward stack has n pairs of transit masks
`20,12` before the original expanding tip. A two-step passage through
each row in either direction restores the stack after the round trip.
The 26-step tip replaces `10,6,17,9,23` by `20,12,10,6,17`. The total
lap takes `56+16*n` updates, including one extra bridge row in both
directions. The next checkpoint therefore has index n+1.

## What survives finite truncation

For each n, `stage n` is the original board clipped to the rectangle
`0 ≤ x ≤ 4`, `|y| ≤ 4n+10`. `finite_laps` proves it agrees on all
guaranteed central poses up through the nth checkpoint; `stage_agrees`
gives agreement at every intermediate time. Its initial support fits
a list of length `40*n+105`. The duration is quadratic in n, while
`many` gives at least 2n crossings of cut 0. These are different finite
starts as n varies, not a single recurrent finite-support start.

Combining this with the sibling Loom certificate, `ShuttleLimit` proves:

* `recurs_iff`: a trajectory recurrent at some fixed point and forever
  confined to w consecutive columns exists iff w ≥ 5 (arbitrary boards).
* `bound_iff`: a uniform cut-crossing cap on all finite-support windows
  confined to w columns exists iff w ≤ 4.
* `linear_iff`: a uniform affine upper bound on duration in terms of
  height for all finite-support windows in w columns exists iff w ≤ 4.

## Replay

Run `bash check.sh` with Lean 4.36.0 on PATH. The earlier Loom modules
are needed only by `ShuttleLimit` and the aggregate audit. The new
infinite example itself uses only `LangtonsAnt.lean`, `ShuttlePair`,
`ShuttleEdge`, `ShuttleWave` and `ShuttleSeed`.
