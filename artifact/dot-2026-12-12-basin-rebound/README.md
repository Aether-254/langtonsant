# First deficient ranks and a compulsory pair of turns

Import `BasinCapeSplit`, namespace `LangtonsAnt.Basin.Cape`.

This is a symbolic strengthening of the one-hit reduction. **No
numerical table or proof of either signed Rebound is included.**
For the original `Universal k`, `Apart`, `Tight`, `Single` and
standard-track witness, see `BasinCapeReport`. As there, signs name
coordinate sets: no reflection of the turn rule is used.

## Exact scope

* `records_iff hf ht` for a finite-support orbit with both axial
  diameters ≤9: for each fixed sign, having breaches on arbitrarily
  far cuts is equivalent to not having any eventual signed slope
  bound in this east frame. All the breaches retained by `Records`
  also satisfy `Single` and `Bounce`.
* `Tight.record` chooses **one** spatially unbounded quadrant. Either
  the east frame of that quadrant, or its true transverse quarter-turn
  with the opposite sign, has arbitrarily far records. In particular
  the orientation and the sign do not change with the cutoff.
* `no_records_iff`: excluding those cofinal records for both signs on
  every finite-support tight orbit is equivalent to `Universal 10`.
* `rebound_threshold low high k` gives `Universal k ↔ k ≤ 10`
  **assuming** both `Rebound false` and `Rebound true`. Each is only
  a sufficient local hypothesis: it forbids reaching X+12 under
  `Tight`, `Single` and `Bounce` together. The assumptions need
  not be necessary. `Barrier.rebound` shows each old barrier suffices.
  This says nothing about eventual standardness of arbitrary starts.

## What a record means

If an occupied left pose (x,a) violates the signed bound with any
column on its east, choose the first such column X by the least
natural offset X−x. Use its lowest occupied signed ordinate y.
This is an order on **columns**, not query times. The exact inequality
is x+a > X+y+10 and all earlier columns from x onwards satisfy
the opposite inequality against the same left pose. `breach` proves
existence under slope failure, for a cutoff beyond the initial
position with an initially white east half-plane.

For x≤t<X all occupied (t,z) have t+z≥X+y+2: equality to X+y+1
would expose an impossible white lower corner, or violate the
diameter at the left endpoint. If (t,z) and (t+1,b) both have
rank ≤X+y+2, then x<t. Otherwise the upper endpoint (x,a)
would have the wrong white checkerboard tag. `Breach.charge` and
`Breach.extend` give the exact statements. No loosening of the
endpoint allowance ten is needed.

## Exceptional crossing

The west lower bound in `Single` is retained. In particular its
physical base Y is y for false and −y−9 for true, column X uses
Y…Y+9, and X−1 uses ≥Y+3 or ≤Y+6 respectively. The signed low
y is occupied in X and X+1. The exceptional signed height y+3
at X−1 can occur **at most once**, not necessarily at all.
`Single.lower`, `Single.mirror`, `Single.upper` also show that y+1
is occupied in both columns; y+9 is occupied in one iff it is
occupied in both, in which case y+8 is occupied in both too.

If the exception occurs, the actual orbit has the following four
**consecutive** poses, with both internal reads white:

| sign | first | second | third | fourth |
|---|---|---|---|---|
| false | (X,Y+3) | (X−1,Y+3) | (X−1,Y+4) | (X,Y+4) |
| true | (X,Y+5) | (X−1,Y+5) | (X−1,Y+6) | (X,Y+6) |

`Breach.one` and `Breach.two` bound visits to the two different
neighbors (X−1,y+3) and (X−2,y+4) in signed coordinates. The first
is an exposed corner and, if the second occurs, it too is exposed
by the rank bounds. At the elbow (X−1,y+4) a black turn involving
both neighbors would contradict a white visit that must have used
one of them. The comparison uses the same entrance axis each time
so it would give distinct neighbor times. `Breach.bounce` assembles
the forced turn pair, including its timing for each sign.

## Replay

Lean 4.36.0. At the repository root run `bash path/to/check.sh .`,
or use `--direct` with the prior symbolic `BasinCapeSingle` and
`BasinCapeReport` and their dependencies in LEAN_PATH. No Cone
numeric group or Oct numeric table is necessary for these statements.
