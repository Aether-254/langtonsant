# A one-hit reduction for the ten-unit axial-gap threshold

Import `BasinCapeReport`, namespace `LangtonsAnt.Basin.Cape`.

Write `Apart k p u` for two positions lying on one horizontal or
vertical line at distance ≥k along it. Write `Universal k` for:
for every finite-support start s, finite list of sites F and time T,
there are times **T ≤ i < j** with both positions outside F and
`Apart k` at these times. No deadline is asserted.

## Unconditional facts

* `low_once` is about any coloring. A noninitial site whose signed
  lower and west neighbors are both missing from the full trajectory
  is visited at most once. Every query there has the same entrance
  axis; with both neighbors missing, it would have to read the same
  color each time, contradicting toggling.
* `standard_pair` under **the standard-track hypothesis** gives
  separation 10 at offsets 96 and 256. In normalized coordinates
  the positions are (−4,−2) and (−4,−12). These offsets do not
  belong to a single period; the proof checks the actual repeated
  word. It does not assume arbitrary starts enter the track.
* `upper` supplies a finite-support witness with **no** separation
  ≥11 for any two poses, by the checked ten-span standard strip.
  Thus `upper_bound` gives `Universal k → k ≤ 10`.

## Conditional lower direction

**There is no unconditional lower bound of ten here.**
`conditional low high k` gives `Universal k ↔ k≤10` from the two
independent assumptions `low : Barrier false`, `high : Barrier true`.
`Law.threshold` uses only their weaker geometric consequence. Neither
`Oct.Checked` nor `Cone.Checked` is a premise. In particular the two
Cone gates for diameter eight would **not** discharge these new gates.

Signs describe coordinate sets only: q=false gives signed ordinate y,
q=true gives −y. In a run with all horizontal and vertical spans ≤9
(`Tight`), each `Barrier q` forbids reaching X+12 with a particular
`Single s q X y`. Its hypotheses are:

1. Initial position strictly west of X, whole half-plane x≥X initially
   white. Put Y=y for q=false and Y=−y−9 for q=true. The physical
   cut heights all lie in Y,…,Y+9. The incoming east heights are even
   relative to Y, by the required checkerboard equation.
2. The physical heights in the previous column are ≥Y+3 for false,
   ≤Y+6 for true. Thus possible east entries at X have relative
   heights 4,6,8 for false and 0,2,4,6 for true.
3. The signed height y is occupied at both X and X+1. The site in the
   previous column at signed height y+3 (physical Y+3 or Y+6,
   respectively) can be visited **at most once**. This is not a
   requirement that it be visited, and no date of such a visit is
   assumed. All occupation constraints are on the full actual run.

No numerical proof of either barrier is included.

## The geometry

`Lift s q A` requires that for X≥A, each occupied height y at X
has a predecessor at signed height ≤y+2 in X−1 **or** that the point
at y+3 in X−1 is visited at least twice. The edge test implies this
condition by minimizing over all heights in X. An exposed low point
is a white first corner, hence its checkerboard tag is fixed. Its
horizontal neighbor must lie to the east. A failure of both alternatives
would supply precisely the allowed one-hit exception of `Single`.

At a lowest point with no predecessor ≤y+1, a drop of two forces a
second point at height y+2 in X−2, or its neighbor in X−1 would have
the wrong corner tag. For a drop of three the repeat forces a point
at y+3 in X−2 by `low_once`. Its tag then forces a point at y+2 in
X−2 or y+3 in X−3. Thus the signed rank x+y is restored in at most
three columns. For a left endpoint too close to use the whole step,
the maximal putative jump at the opposite end of X−1 has the wrong
white-corner tag, saving one. `Lift.slope` obtains the cost ten.

As in the smaller Cone packet, choose a spatially unbounded quadrant
and apply the opposite sign in the true transverse quarter-turn. A
cofinal ceiling allows a maximum rank, trapping a final eastern
half-strip in span ten. `Grid.east_final` gives permanent entry;
the existing span-thirteen classifier then contradicts `standard_pair`.
For a finite exclusion list, use recurrent-site propagation if there
is a recurrent site; otherwise the list is eventually avoided.

## Replay

Lean 4.36.0. Run `bash path/to/check.sh .` at the repository root,
or run with `--direct` and the prior symbolic Grid, Remote, Cone,
Gap and BP162SharpWidth modules plus their dependencies in LEAN_PATH.
The script verifies the manifest, rebuilds all modules and audits each
declared theorem.
