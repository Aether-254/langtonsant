# Final-arrival gaps suffice, with a sharp four-step reset correction

With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` using an absolute
search path containing `FoldWestern.olean` and its dependencies.
All eight local modules are strictly rebuilt and compared with the
included axiom reports. Names are in `LangtonsAnt.FreshPieces.Fold`.

## No reset bound in the physical criterion

`Final s X t` means the ant enters x=X from the west at time t and
never goes west of that cut again. `Gaps s X B` requires such arrivals
at every consecutive cut from X onward, with differences at most B.

* `gaps_iff`: starting strictly west of an initially blank right
  half-plane, the existence of a common final-arrival gap bound
  is equivalent to an eastward translating tail. Arbitrarily many
  black cells west of the cut are allowed.
* `Gaps.breakout` gives a primitive translation with horizontal
  displacement at most capacity B and period at most B·capacity B.
  Neither the first final-arrival time nor any preparation bound
  appears in those two estimates.
* `Snapshot.settled_iff` and `Complete.settled_iff` identify the
  minimum reset fuel with actual physical return durations.

An excursion into a right half-plane that later returns cannot
contain **any** final arrival: lower cuts are off the excursion
and higher ones would preclude the return. Every such flight
starting after the first terminal crossing therefore lies in a
single gap. Horizontal endpoint headings reserve two steps on
each side, leaving at most B−4 steps for the flight. Earlier
excursions cannot reach sufficiently far cuts. See `Gaps.enclosed`,
`Gaps.slack`, `Gaps.strict` and the equality rule `Gaps.extreme`.

## The sharp horizon

For a successful FIFO list, `horizon_max` identifies the exact
cutoff as the maximum **terminal edge delay alone** among the
orbit phases. It is attained, is 2 modulo 4, and does not change
if preterminal durations are omitted. Every phase's reset fuel
is at most that cutoff minus four (`horizon_preterminal`).
`Snapshot.horizon_iff` and `Snapshot.graph_iff` identify exactly
the physical terminal gaps tested by the bit-backed graph checker.

## Equality really occurs

The two literal (2,2)/104 lists require preparation fuel 98 and 54
respectively. Failed smaller amounts and the 54-step upper bound
are kernel checked using the proved bit-mask preparation. Both
lists have horizon 102. `Sample.sharp_slack` and `Sample.sharp_gap`
include physical finite-support witnesses.

`Sample.chamber` gives the full return schedule inside every long
gap. From a late-list final arrival at column Z and time u:

* the next cut is entered at u+2 and exited west at u+100;
* x stays at least Z+1 throughout [u+2,u+100);
* the final arrival at Z+1 occurs at u+102, then Z+2 at u+104.

This flight follows from periodic recovery and equality in the gap
bound, without enumerating its positions. It is a statement about
the specified triggers, not all possible finite initial boards.
