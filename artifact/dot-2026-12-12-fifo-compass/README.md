# Exact finite displacement roster

Given positive period `P` and signed displacement `v`,
`FreshPieces.Fold.possibleAll` checks whether some finite-support
start has that translating tail. It runs the exact FIFO test
in a quarter-turn frame with positive horizontal displacement.
An accepted input also produces a finite start state, rotated
back to the original frame. Zero period and zero displacement
are not counted. The property permits nonminimal periods.

For a specified period, `FreshPieces.Fold.periodRoster` enumerates
**all and only** feasible displacements, using the box
`max(|vx|,|vy|) ≤ floor(P/42)` from the geometric clock. The
list is executable, but no claim is made that it runs quickly
for large periods. It classifies which translating tails can
exist, not whether every fixed initial configuration enters one.

Import `FoldRoster` for `FreshPieces.Fold.periodRoster_exact`
and `periodRoster_time_zero`. The constructors are exposed in
`FoldCompass` through `possibleAll_seed` and `possibleAll_iff`.

Replay using Lean 4.36.0 and `bash check.sh "$prior_olean_paths"`.
Direct external imports include `FoldExact`, `AxisTenSpeed`,
and the release's `BoundedMemory`.
