# Remaining short-period drift shapes

For every finite-support translating tail of positive period at most
105, `ShortDrifts` proves this necessary classification:

* Two-cell diagonal displacement; or
* Two-cell axial displacement, period at least 60 and congruent to 4
  modulo 8; or
* A signed/permuted (3,1) displacement with period 90, 94, 98 or 102.

The final case is sharply restricted by a stronger local condition.
**Conditional** on the nine-column transfer stated exactly as
`FreshPieces.NinthTransfer`, an east shift of three with period 102 has
exactly nine east entries per sufficiently far cut. In particular any
such cut already visited ten times would contradict the period by
periodically repeating that excess on every third column.

The packet does not assert that any exceptional orbit exists, or that
the conditional fresh-cut transfer is independently proved here.

Run `bash check.sh <LEAN_PATH>` with precompiled artifacts
`SevenPeriod`, `RecordThirtyFive`, `DiagonalColumnPeriodBound`
and their transitive dependencies.
