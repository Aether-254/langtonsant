# Exact restrictions on western episodes of wide diagonal strips

These are width-parametric local conditions, not a closed span-14 roster.

* `floor_west_returns_two`: near a fresh cut, a westward arrival at
  the floor is forced to return exactly two moves later, headed east,
  two levels above the floor. No bound on the upper wall is needed.
* `Western.return_mask` and `Western.canLaunch_sound`: the possible
  western triangle states and suffix signatures at the next east
  entrance depend on the height of the previous west departure.
  They separate floor, near-floor and higher western episodes.
  Arbitrary time west of the cut is allowed.
* `CutResidue`: the endpoint suffix masks determine the crossing counts
  modulo four. At a fresh cut the height-two entry count is recovered
  exactly, since the separate bound allows no more than three.

Run `bash check.sh <LEAN_PATH>` with the precompiled width-twelve
checker, ProjectedControl, and DiagonalPortCuts dependencies.
