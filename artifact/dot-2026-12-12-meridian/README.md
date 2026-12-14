# White unit-square returns at tilted extrema

This is a structural result on actual finite-support Langton ants.
No numerical strip-width certificate or periodicity assumption is used
for the trajectory statements. Write z(x,y) = a x + b y with a,b
positive integers. A tube means B ≤ z ≤ B+W from some time T.

* `Tube.rim_loops`: at every sufficiently late visit in the highest
  or lowest 2 min(a,b) − max(a,b) levels of the tube, the current
  vertex is the middle of a white three-turn unit-square loop. The
  headings at the three reads are N,E,S at the top and S,W,N at the
  bottom. The cell visited two ticks before the peak is revisited two
  ticks afterwards with the opposite read. If the number of levels is
  nonpositive the assertion is vacuous.
* `Tube.rim_options`: either a second overlapping square forces the
  six-letter factor **BWWWWB** (black at offsets −2 and +3), or the
  exact south-east neighbour of the upper peak was visited at least
  two ticks earlier. At a lower peak the neighbour is north-west.
  The assertion compares points, not just normal coordinates.
* `Tube.double_corners`: if b < a < 2b and the rank is exactly the
  upper or lower endpoint, the alternative neighbour would cross the
  supporting plane, so the double square is compulsory.
* `Tube.recurrent_levels` trims any given tube to a late sub-tube in
  which both endpoint ranks recur. `Tube.recurrent_double` shows that
  for b < a < 2b the BWWWWB factors therefore occur arbitrarily late
  with **both** centre headings, east and west. For max < 2 min,
  `Tube.recurrent_choices` gives the two alternatives on both sides.
* `Meridian.inspect_of_consistent` gives an executable necessary test
  on one period of a consistent turn word with tangent drift. The
  checker uses cyclic indices, exact headings and a prior-period
  translation check for the neighbouring vertex. The two small
  examples in `MeridianAudit.lean` exercise its six-letter branch.

The local mechanism is that the top min(a,b) levels have neither
north nor east exits. The incoming axis is fixed at each cell. Its
first, initially white, entry therefore has to be eastward; flipping
the cell makes another entry impossible. The two shoulders at a
sufficiently high peak have single-use neighbours. A southward black
arrival would force duplicate use of one of them. Finally, if the
incoming square vertex was white, an earlier use of the other
shoulder forces the adjacent peak. A half-turn gives the bottom.

These necessary conditions assert neither the existence of oblique
translating tails nor their exclusion. They do not prove the full
highway conjecture.

## Replay

Use Lean 4.36.0. Run `bash check.sh` here for a cold reconstruction
from the repository and the sibling strip, effective and oblique
packets. For an incremental replay, `bash check.sh PRIOR_LEAN_PATH`
uses an absolute, colon-separated Lean path already containing
`ObliqueTube`, `PeriodicWordRealization` and their imports. In either
mode the five modules in this directory are rebuilt in a fresh
temporary directory, with warnings as errors. The final axiom report
must match `axioms.txt`. No native evaluator or external proof oracle
is required.
