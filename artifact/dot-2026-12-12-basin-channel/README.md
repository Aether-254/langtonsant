# Channel: an exact one-bit excursion rule and a conditional checker

Import `BasinChannelReport`. The namespace is
`LangtonsAnt.Basin.Cape.Channel`. This is a symbolic packet.
**Neither signed `Checked` witness is supplied.** In particular,
no unconditional separation-ten result follows from this packet.

## What is proved

For each sign separately, `Checked.rebound` implies the corresponding
`Cape.Rebound` property. The theorem `threshold low high k` proves
`Cape.Universal k ↔ k ≤ 10` under the two explicit hypotheses
`low : Checked false`, `high : Checked true`. The meaning of
`Universal k` is: for every finite-support orbit, finite list F
and time T, there are T≤i<j with both positions outside F, on one
common horizontal or vertical line at distance ≥k. No time bound or
claim of eventual translation is made.

A launch starts at column X with heading east. The complementary
trip is the westward exit time t (position in X−1) through the first
subsequent eastward entry time j (position in X). All positions on
[t,j) are strictly west of X, so the entire east half-plane keeps
its ink. All heights below are **physical** offsets from Y, where
Y=y for the lower sign and Y=−y−9 for the upper sign.

| sign | first entries | possible exits | exceptional rule |
| --- | --- | --- | --- |
| false | 4,6,8 | 3,5,7,9 | exit 3 forces entry 4 at j=t+2 |
| true | 0,2,4 | 1,3,5 | entry 6 requires exit 5 at t=j−2 |

The hypotheses are the exact `Cape.Single` and `Cape.Bounce`
conditions, with no presupposed order of contacts other than the
proved four-pose bounce. In the upper sign an exit at 5 need not
give entry 6. These lists are necessary conditions, not attainable
patterns. `first_menu`, `Trip.lower`, `Trip.upper` and `Trip.pair`
give the precise chronological statements. `Status` is an equivalence:
the spent bit is true exactly when there has been a query at
(X−1, signed y+3) **strictly before** the stated time. It starts false,
is constant during the eastern launch and becomes true upon an
exceptional trip. An ordinary trip preserves it. `Trip.switch` covers
all physically possible continuations. A second lower exit at 3
has no continuation; a second upper entry at 6 is forbidden.

## Checker input

* A `Plan.row m u b g program` stores the exact current ink m on
  x≥X, evidence u of sites occupied anywhere on the actual orbit,
  the spent bit b, eligible physical entry heights (bit mask g),
  and an integer program. Positions in masks are relative to (X,Y).
  Slot (x,z) is 32·(x+1)+z+11, −1≤x≤11, −11≤z≤20. Only 0≤x≤11
  may be stepped. East-half-plane ink outside that rectangle is
  required to be white. Column −1 is never used for interpreting ink.
  If watch is true, entry and exit neighbors in that column can be
  recorded in the occupancy evidence.
* Start at ink 0, with spent bit false. Seed the two low signed
  heights in columns 0 and 1. In plain mode no further assumption
  is used. Alternatively supply both split modes: in high mode
  also seed the top two heights of both columns, in low mode forbid
  the topmost height in both. `Single.mirror` and `Single.upper`
  justify the split on the full trajectory.
* Instruction h is the 20-bit field starting at bit 20h of the
  program. The high eleven bits give a step count; the low nine
  give a witness slot. Each actual turn reads current ink, flips
  the cell and records occupancy. A slot less than 416 must give
  a proven horizontal or vertical conflict of distance ≥10.
  A larger value requests a forbidden endpoint or cut height,
  or a return to X−1 heading west. For a possible return all
  eligible (height,bit) pairs in `options` must pass lookup with
  exact ink and evidence masks. The comparison key is only a
  search aid: successful lookup checks all data at a literal row;
  no correctness of ordering or enumeration is presumed.
* `Closed q mode` requires a witness watch and root, with all
  initial entries found and all rows verified. `Checked q` needs
  either the plain mode or both split modes. `combine` combines
  checks of two subtrees against an unchanged root. The semantic
  proof uses induction on the remaining time to an observed
  position at x≥X+12. The termination of an arbitrary generator
  is neither required nor inferred.

## Replay

Lean 4.36.0. Run `bash path/to/check.sh .` in the repository root,
or `bash path/to/check.sh --direct` with a prior compiled
`BasinCapeSplit` and all dependencies in LEAN_PATH. The script
uses strict serial checking and audits every declared theorem. It
does not generate or replay any numerical tables.
