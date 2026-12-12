# A first-exit and fresh-record gap for unequal slopes

A finite-support trajectory eventually confined to

    B ≤ a x + b y ≤ B + W,   a,b>0,   a≠b

obeys **9W ≥ 130 min(a,b)**. No periodicity or primitivity is assumed.
This strictly excludes both limiting directions left by the previous
72/5 estimate. Equality in this new bound would require a multiple of
(a,b,W)=(9,11,130). The argument does not assert existence at equality.
It makes no claim about the diagonal span-fourteen classification.

Import `RecordCertified`. In `LangtonsAnt.Oblique` the main statements
are `Tube.record_gap`, `Tube.record_equality`, `Tube.collapse_record`,
`Tube.collapse_old_threshold`, `Test.classify_below_record`, and
`consistent_record_gap` for period words. All inequalities apply to
integer intervals, even when one or both given endpoints are not attained.

## Proof ingredients

1. **Shallow, a<b.** In the original asymmetric detector, retain the
   raw floor Y on X−6 through X+11, require a raised floor Y+2 on
   X+6 through X+16, and require the roof Y+14 only on X through X+16.
   The missing terminal height at the first record X+17 is either within
   the old bound or exactly Y+15. The latter case is a record at height
   B+12 relative to the second window B=Y+3, whose cut is X+8.
   A first vertical rim visit would pass straight through it, so this
   passage stays in its inner eleven rows until just one step before
   the record. The existing 117,907-row east roster, with a new
   kernel-checked test, rules out that departure in a nonstandard tail.
   The test is conditional on a **single bit** in the untouched next
   column. No claim is made that a high hit is impossible after that
   column has previously been visited.

   With c=b−a, sliding the two windows together gives

       16b ≤ W + 22c + gcd(2b,c) + max(0,2b−12c).

   The surcharge is the shift needed to maintain the raised floor.
   Combining with `Wall.Price` and `Gap.Price` gives 9W≥130a, and
   the stronger 11W≥160a when 5c≤a.

2. **Steep, b<a.** The already verified reflected roster locates wall
   hits at displacement at most seven. We now follow it only up to
   a putative *first* exit. On reflected black cells the upper and
   lower rims have horizontal arrival parity. The next position is
   in the same column. A prior position beyond the eastern edge which
   could supply a rim hit would itself already be an exit. Thus the
   raw rectangle ends at X+7 instead of X+8. This argument, through
   `ExitCertified`, uses no new numerical replay.

   With c=a−b this sharpens the result to

       14a ≤ W + 9c + gcd(2a,c),    W ≥ 14b + 4c,    2W ≥ 29b.

   Equality in the last relation would force a multiple of (9,8,116).

## Reproduction

Lean 4.36.0, Python 3 (standard library only), bash and sha256sum.
The prior LEAN_PATH should contain the precompiled `GapCertified` and
its transitive dependencies, including `WallCertified`, the original
`RosterDictData` and all generated modules.

```sh
bash check.sh "$prior" /absolute/path/to/new-record-build
```

The builder refuses nonempty targets. It emits a data module, 461
chunk modules (at most 32 rows per individual kernel reduction), and
`RecordEastFinal`. The Python generator is untrusted. The proof
reduces the auxiliary predicate on the original packed roster via
`decide +kernel`, and the final audit checks the axiom inventory.
