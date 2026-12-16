# The local scar/return trichotomy, without a clearing assumption

Import `QuietChannels` and open
`LangtonsAnt.BlackCountBound.Sluice.Triad`. With Lean 4.36.0 run
`bash check.sh "$LEAN_PATH"` on absolute compiled paths for
`QuietLoans` and its transitive dependencies. The script builds
fresh copies and compares all public theorem axiom reports.
Check sources with `sha256sum -c SHA256SUMS.txt`.

**No Pale hypothesis** is needed here. A scar is a white query
whose point is never visited again. A black miss of width W is
a black read at a point absent from the W previous queries.
The terms below do not concern misses on white queries.

## Per-stripe trichotomy

Use b=false for columns and b=true for rows. For up=true use
the coordinate itself; for up=false negate it. High means
unbounded above in this sign, not escape to signed infinity.

For a High side and any initially white stripe X strictly ahead
of the initial head on that side, `stripe` selects **one**
residue r modulo four. This residue supports pairs of outstanding
white writes simultaneously black at arbitrarily late snapshots
arbitrarily far beyond X. In that residue exactly one of the
following cases holds (`Outcome`):

1. At least two distinct scar points on X.
2. Exactly one scar on X in this phase, and arbitrarily late white
   writes on X with a later first black return, bracketing an
   arbitrarily deep excursion.
3. No scar on X in this phase, and arbitrarily late, simultaneous
   pairs of such loans bracketing arbitrarily deep excursions.

The residue may differ across stripes. The argument lets all
nonpermanent writes in a fixed early prefix expire first. A
subsequent permanent write at the same site is not excluded.

## Consequences for finite-support seeds

There is always at least one High side (`unbounded`), and
`ray` applies the trichotomy at every sufficiently distant
stripe on every High side. If arbitrarily late scars fail, then
only case 3 is needed there (`contrary`), since each of the
finitely many earlier scars is a bounded distance away. In
particular:

* `alternative`: either there are arbitrarily large sets of
  distinct permanent scar points laid after any cutoff, or
  every High side has the paired miss property `Many` on a ray.
  This disjunction is not claimed to be exclusive.
* `every`: failure of black population tending to infinity
  forces `Many` on every High side, on the **same orbit**.
  Each sufficiently distant stripe X has a fixed phase r(X)
  with two distinct, same-checker black misses arbitrarily late
  for each prescribed width W. The two point locations may vary;
  no recurrence of particular points is asserted.
* `barrier`: on every sufficiently distant stripe of a High side,
  eventual absence of all black misses at some width forces two
  permanent scars of equal time residue. The distance threshold
  can ensure both scars are after any given cutoff.

## A weaker local sufficient condition for growth

`Rare` forbids only pairs of sufficiently late misses on the
stripe at distinct points of the same checker sign, at some
fixed width. The pair need not be close in time. By `channels`
this is exactly confinement of the late misses to at most one
fixed point per checker sign there. Ordinary hits are unrestricted.

By `stock`, if one High side has such a test on an unbounded
subsequence of stripes, there are arbitrarily large fixed sets
of permanent black points. Thus black population tends to
infinity. Widths, time cutoffs, and exceptional points may all
vary with the stripe. No claim is made that the test holds for
every seed or that black growth forces the test.
