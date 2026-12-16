# Loop: two different forced returns at a one-hit corner

Import `BasinLoopReport`, namespace `LangtonsAnt.Basin.Loop`.
The sole direct dependency is `BasinCapeSplit`. This packet is
entirely symbolic and takes neither signed barrier as a premise.

## Third-column alternative

Fix `e : Cape.Single s q X y`. In particular this carries the
white eastern half-plane, the signed cut bound, both low sites and
the at-most-one-hit exception at signed height y+3 in X−1. In the
following description heights are *signed*: (a,b) abbreviates the
physical point (X+a, sign q (y+b)), where sign is the identity for
q=false and negation for q=true.

* `third e`: either (1,−1) and (2,−1) are both queried, or (2,1)
  is queried and, for the lower sign, so is (2,0). This alternative
  does not require a global bound in the other columns.
* `outer`: if (1,−1) is absent, the second conclusion is compulsory.
  `high` supplies it in particular under `Cape.Tight s` when (0,9)
  is queried: then (1,9) is queried too, excluding (1,−1).

All of these contacts refer to the full orbit. They are not
asserted to be earlier than a particular frontier crossing.
This is a necessary condition, not an existence claim or an
exclusion of all one-hit edges.

## Exact traces when (1,−1) is absent

The sign changes the order of the two forced white turns. The
following sequences are **consecutive** positions indexed by k,
k+1, …; time k+3 is the unique visit to (0,0). B and W denote the
actual pre-flip colors at the **interior** times only.

* `lower` (q=false), seven moves:

      (2,1) (1,1) (1,0) (0,0) (0,1) (1,1) (1,0) (2,0)
              B     W     W     W     W     B

* `upper` (q=true), eight moves:

      (1,2) (1,1) (0,1) (0,0) (1,0) (1,1) (0,1) (0,2) (1,2)
              B     W     W     W     W     B     B

  In this case `Upper.earlier` also exhibits a visit at (2,1)
  strictly before k. It comes from the first, initially white
  visit at (1,1), not from reflecting a lower-sign trace.

`Pin` records the unique corner and the first appearance of (0,1).
The earlier approach to (1,1) cannot pass through (0,1) in the lower
sign. In the upper sign, (1,0) is first reached from (0,0), and
the white alternative at (0,2) would force a forbidden visit in
column X−1. `square` tracks the exact four-step toggle, explicitly
excluding visits to the same cell at all three intervening times.
The statements `lower_high` and `upper_high` specialize to the case
of an occupied upper signed level nine under the axial diameter cap.

Run `bash check.sh` here or `bash check.sh --direct` with the matching
Lean 4.36.0 toolchain and prerequisite oleans on LEAN_PATH. It
verifies the manifest, rebuilds all seven modules with warnings
fatal, and audits their theorem dependencies.
