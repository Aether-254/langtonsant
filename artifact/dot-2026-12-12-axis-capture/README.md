# Seven crossings of one fresh cut force a northeast highway

Take any initial state strictly west of column X, with every cell on or
east of X white. Write E(X,N) for the number of eastward entries through
X by time N. The finite observations

    x(N) ≥ X + 18,    E(X,N) ≤ 7

suffice to force the exact standard 104-step highway, with drift **(2,2)**.
No bound on height, finite support, recurrence or prior speed estimate is
needed. The board west of X can be arbitrary. The antecedent concerns just
one prefix, not the entire count across X over an infinite run.

Theorem `LangtonsAnt.FreshPieces.Seven.Rendezvous.sparse_cut` in
`AxisCapture.lean` concludes `∃ T, StandardHighwayFrom s T (2,2)`.
`suffix_sparse_cut` permits an arbitrary past before the test;
`rotated_sparse_cut` gives the rotated versions without reflecting the
turn rule. Thus a nonstandard trajectory must make an eighth entry before
advancing eighteen columns past any initially fresh cut.

## Why this works

The 30-clock's launch tree already supplies thirteen possible tables at
the first arrival in column X+8, at full cost seven. At such an arrival
there are no passive pieces left. The whole eastern board is known, not
just its next color. A fresh replay now separates two outcomes:

* Ten tables lead back west of X without reaching X+18, in at most
  1,274 more steps. Such a retreat would force another entry.
* The other three lead to an exact canonical seed, two after 205 more
  steps and one after 323. At the seed the ant faces north at (x,y)
  with x ≥ X+8. After clockwise rotation it faces east at (y,−x) with
  lower strip weight y−x−2. Seed cell (i,j) therefore pulls back to
  (x+i+2−j, y+i), for i ≥ 0 and 0 ≤ j ≤ 10. All these cells lie on
  or east of X. The tail i ≥ 32 is white by the bank invariant.
  Rotating the certified (2,−2) highway back gives (2,2).

`AxisCaptureMachine` checks all thirteen tables by kernel reduction.
`AxisCaptureBank` proves lossless widening from eight to 32 columns,
and `AxisCaptureSeed` links the replay to the existing `canonical_seed`
theorem. `AxisCaptureFlight` interprets the previous launch certificate
with this new stopping rule. `AxisCapture` counts actual entries.

## Verification

Use `bash check.sh` with Lean 4.36.0, or pass the absolute release
build directory as its argument. This rebuilds the required strip,
fast-axis, axis-thirty and width-ten dependencies in a temporary
directory using one Lean thread. The largest prerequisite is
`SevenCertificate`; neither the width-ten roster nor any 34-, 38-
or 42-clock search is needed.
