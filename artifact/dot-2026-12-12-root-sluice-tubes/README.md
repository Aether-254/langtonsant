# Quadratic occupation in fresh crossed stripes

Import `QuietTubes` and open
`LangtonsAnt.BlackCountBound.Sluice.Tubes`. On Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietLoans` and its transitive dependencies. The script builds
fresh copies and compares all public theorem axiom reports.
Verify the sources with `sha256sum -c SHA256SUMS.txt`.

## A common finite horizon, no clearing assumption

At snapshot n let X be a stripe strictly between the initial
and current head coordinates. Require X to be initially entirely
white; the rest of the board can be arbitrary, even infinite.
Write D for the absolute distance from the current head to X.
Choose columns with b=false or rows with b=true.

`tube` finds two **fixed distinct** points p,q on X of the same
checker sign, and an integer slot t≥4 with |t+2D−n|≤1, such that:

* Both are black on all snapshots t+1,…,t+4D.
* One is also black on t−3,…,t; one is black on
  t+4D+1,…,t+4D+4. The two extensions need not use the same point.

The clock comes from the common phase of the outstanding writes.
Two moves change the selected coordinate by an odd unit, which
excludes the extra offset of two. Before slot t+4D neither point
can have returned since n. At that slot the head can query at most
one, and another visit to the other would have to wait four steps.
This is a finite persistence argument, with **no** Pale, permanent
scar, future-return, or asymptotic-escape assumption.

## Adding the charges

`newInk s m` lists without duplication exactly those points
initially white and black at snapshot m. `area f a z` sums f on
snapshots [a,z), excluding z. Every left endpoint involving
natural subtraction is saturated at 0; there are no fictitious
negative-time snapshots.

* `toll`, `time`: at least 8D+8 point/snapshot incidences in X
  on [max(0,n−2D−4), n+2D+6).
* `ledger`, `window`: for a duplicate-free finite list L of
  initially white crossed stripes on one axis, all at depths D≤K,
  their combined new-black area on the common interval
  [max(0,n−2K−4), n+2K+6) is at least the sum of 8D+8 over L.
  Distinct stripe contributions are explicitly disjoint at each
  snapshot (`disjoint`, `split`); columns and rows are **not**
  added together.
* `quadratic`: when the K stripes immediately behind the head
  at depths 1,…,K satisfy those hypotheses, the sum bound is

      4K(K+3).

  This counts only newly black points in those K stripes.
  `population` transfers it to the finite-board total black
  population summed over the same snapshots.
* `ray`: on finite-support boards a common threshold R suffices
  whenever the current signed coordinate is strictly beyond R+K.
  For either signed projection unbounded above, `late_window`
  and `finite_window` give arbitrarily late windows of exactly
  4K+10 snapshots with the stated area.

This is a space-time weighted sum, not a count of distinct sites
over the whole interval, a pointwise lower bound, an asymptotic
mean, or unconditional black-population divergence. No sharpness
of the coefficients is claimed.
