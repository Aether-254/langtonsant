# Crossed stripes: paired black returns or permanent pairs

Import `QuietLoans` and open
`LangtonsAnt.BlackCountBound.Sluice.Loans`. With Lean 4.36.0
run `bash check.sh "$LEAN_PATH"` with absolute compiled paths for
`QuietAnchors`, `BoardTraceDensity` and their dependencies.
The script builds fresh copies and compares every public theorem
axiom report. Check sources with `sha256sum -c SHA256SUMS.txt`.

**The paired-return results assume `Scars.Pale s`: each fixed
point is white at arbitrarily late times.** This is a pointwise
condition, not simultaneous clearing of a finite patch. There is
no claim that arbitrary finite-support seeds are Pale.

## A single strict crossing

Use b=false for a column and b=true for a row. Stripe X must be
initially entirely white and strictly between the initial head
coordinate and the head coordinate at snapshot n. D denotes the
absolute distance from that snapshot to the stripe.

* Unconditionally, `pair` finds two distinct points on X with
  the same checker sign and black at n. Their last writes i,k<n
  are white reads with i≡k mod 4. This uses the signed stripe
  invariant from `BoardTrace.crossed_white_pair`.
* Under Pale, `returns` finds the first later black reads j,l>n
  of those very points. The pairs (i,j) and (k,l) are consecutive
  visits to their respective points. All four indices have the
  same residue modulo four. No relative ordering between the
  two returns is assumed.
* `total` proves j−i≥4D, l−k≥4D and
  (j−i)+(l−k)≥8D+8. Indeed each two moves advance at most one
  unit per coordinate, and the two writes and the two returns
  are separated by at least four on each side of n. Consequently
  both returns are black cache misses if W<4D and at least one
  is a black miss if W<4D+4. No sharpness assertion.
* If instead the stripe is never visited from n on, `frozen`
  gives a pair of permanent scars without any Pale assumption.

## Signed rays

For up=true use the coordinate itself; for up=false use its
negative. `High` means unbounded above in that sign, while
`Away` means convergence to positive infinity in that sign.

1. For a finite-support Pale seed and a High side, `repeated_ray`
   proves that on **each** sufficiently distant stripe X on that
   side there is a residue r(X) admitting arbitrarily late, deep
   excursions with both writes and both matching returns in r(X).
   In particular `fixed_misses` supplies pairs of arbitrarily
   late black misses at every width on X. This does not require
   the same pair of points, or the same phase across stripes.
   It does not assert recurrence of any one point.
2. For a finite-support seed and an Away side, `permanent_ray`
   gives permanent pairs of same-checker, same-phase scars on
   every sufficiently distant stripe. Both writes can be required
   later than any prescribed initial cutoff by moving the ray
   threshold. This implies permanent stock and black growth
   (`frequent`, `black`) and rules out Pale (`not_away`).
   No unconditional signed escape is claimed.
