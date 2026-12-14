# Exact column clock and period correspondence

Use Lean 4.36.0. Pass `bash check.sh "$LEAN_PATH"` an absolute module
search path containing the already built `FoldProfile.olean` and its
transitive dependencies. The check compiles the five local modules in
a fresh directory, treats warnings as errors, and compares axiom reports.

In `LangtonsAnt.FreshPieces.Fold`, assume an already successful list:
`test v P l = true`, where `v=(m,d)`. The original period need not be
least. Let `s = seed P l`.

* `delay P l` reads off the last east arrival into x=1 by time P.
  `test_delay` proves it is a true last arrival, lies in (0,P], and
  gives the translated half-plane reference to the next seed.
* `elapsed P l n` sums the successive delays up to column n.
  `test_elapsed_reference` reconstructs the original trajectory from
  that time by the seed of `climb P l n` at translation
  `(n,winding P l n)`. For positive n this time is the last arrival
  into x=n (`test_elapsed_last`), with the crossing step one earlier.
  The sum increases strictly and equals exactly P at n=m.
* `test_shift_iff` characterizes **every** pose shift
  `HighwayFrom s T Q w`, even one requested only after a preperiod.
  It holds iff `w.x ≥ 0`, the normalized list returns after
  `n = w.x.toNat` advances, and `elapsed P l n = Q`,
  `winding P l n = w.y`. This includes the trivial zero shift.
  In particular, a positive shorter translating period exists iff a
  positive return occurs in fewer than m columns (`test_shorter_iff`).
* Each delay is 2 modulo 4, and each signed rise is odd. A rise
  measures the change in first entry height, not necessarily the
  difference of the terminal launch heights.

No classification of arbitrary cycles is asserted without the
successful-input hypothesis.
