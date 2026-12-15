# The eight shortest hairpins

The order of the indices is (forward phase i at time 3,
reverse phase j at time 0), each in 0 through 103 and indexed by
`certifiedColor`. A bridge requires **equal outward drifts** for
the two standard tails. The left budget is measured at s and the
right at `returning s 3 = reverseC (run s 3)`. Both states look
into the bridge. The right budget is not for the unmodified board
at time 3: reversing toggles the head bit.

| i | j | left black count, radius | right black count, radius |
|---:|---:|:---:|:---:|
| 7 | 49 | 36, 7 | 36, 8 |
| 7 | 67 | 35, 6 | 35, 7 |
| 49 | 7 | 36, 8 | 36, 7 |
| 49 | 97 | 35, 8 | 35, 7 |
| 67 | 7 | 35, 7 | 35, 6 |
| 67 | 97 | 34, 7 | 34, 7 |
| 97 | 49 | 35, 7 | 35, 8 |
| 97 | 67 | 34, 7 | 34, 7 |

In `LangtonsAnt.Bilateral.Hairpin`, `known_iff` proves these
are exactly the eight realizable ordered pairs. Each row gives
**simultaneous minima**, not four separate infima. Here radius is
Chebyshev distance about the respective head. `quote_iff` proves
that each cap must dominate the corresponding entry and that this
condition suffices. Dropping the phase restrictions:

* `double`: the three incomparable cap tuples are (34,7,34,7),
  (35,6,35,7), (35,7,35,6).
* `single`: feasibility with only the left black cap m and radius
  cap r is equivalent to m ≥ 34, r ≥ 6, m+r ≥ 41.

For every such bridge the two first physical onsets are both 3,
even allowing all positive periods. The first canonical onsets are
107−i and 107−j respectively. `negotiated` gives the exact joint
spectrum of both canonical times and all four caps.

## Proof and replay

The short-word screen leaves eight candidates. Each `seed i j`
consists of two finite mandatory masks and two extra black points,
the origin and (−1,−1). The infinite backward stream follows from
separation by x+y. A full state identity `reflected` after three
moves and time reversal yields the infinite forward stream by a
half-turn of the swapped witness. The converse recovers both
masks and both additional points in **every** normalized witness.
The same argument with the endpoints interchanged gives the
second lower bound.

Run `bash check.sh "$LEAN_PATH"` with Lean 4.36.0, the sibling
entry `HairpinScreen` and its dependencies already compiled.
No assertion about convergence of unspecified finite seeds is used.
