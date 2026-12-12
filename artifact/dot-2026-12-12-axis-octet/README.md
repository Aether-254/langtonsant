# Capture in either eastern direction from a single eight-entry cut

Let the ant start strictly west of X and the whole half-plane x ≥ X
be white. If at time N it is at or beyond X+18 and it has made at most
eight eastward crossings through X, then **by time N it has already
reached a canonical seed**. There are only two alternatives:

* At x = X+10 or x = X+12 the ant faces north. The forward strip is
  exactly the canonical seed after clockwise rotation. This forces
  the (2,2) standard highway.
* At x = X+9 the ant faces east. The forward strip is the unrotated
  seed. This forces the (2,−2) standard highway.

These are directed alternatives, not a test for arbitrary diagonal
drift. The first is the only possible eventual direction with at most
seven crossings, by the separate axis-capture result. The distinction
matters: both directions really occur at the eight-entry budget (see
the axis-capture-sharp examples). Neither a bound on height nor finite
initial support is needed. The hypotheses describe a finite prefix.

## Kernel argument

The 516 passive cards of costs one through seven need only 26 rows
and 32 columns each, but can be placed at arbitrarily different heights.
Their black cells remain pairwise disjoint. During each launch a card
can enter the active board only on first contact, without overlapping
active ink or any previously visited site. An active trajectory either
returns west, admits a directed seed or fails the test. The 31 shards
cover every possible first merge reaching cost at least five.

What makes an early seed sound even before the final merge? Active
cost is at least seven whenever a trigger is accepted, so at most one
launch remains passive. Its ink can only lie in the entrance column X.
A north-facing seed at height y and column x pulls cell (i,j) back to
(x+i+2−j, y+i), with i ≥ 0 and 0 ≤ j ≤ 10. Every tested coordinate
is strictly east of X; this also holds for the east-facing seed.
The tail i ≥ 32 is white by the active-frame invariant. No future
trajectory is assumed to stay inside a checked box.

## API and verification

Import `OctetCapture`, namespace `LangtonsAnt.FreshPieces.Octet`.

* `seed_before`: the time, column and orientation of a seed in the
  observed prefix.
* `sparse_cut`, `rotated_sparse_cut`: eventual standard drifts in
  the original and rotated coordinates.
* `ninth_entry`: a nonstandard trajectory must have entered a ninth
  time if it has reached X+18.

Run `bash check.sh` here with Lean 4.36.0 and Python 3, or pass an
absolute release build directory as its argument. It rebuilds the
required strip, fast-axis and width-ten dependencies in a temporary
directory with one Lean thread. No prior seven- or eight-entry launch
certificate or width-ten roster is used. The Python generator only
proposes the passive masks and splits the proof; it is not trusted.
