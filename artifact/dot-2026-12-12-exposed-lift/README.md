# A sharper frontier language at an exposed span-fourteen column

Under the local fresh lower-corner guard, before the first record
beyond column X, no visit to X has diagonal weight below B+3, and
no visit to X−1 has weight below B+1. Thus an exposed span-fourteen
column inherits the smaller span-twelve ballot language after
removing the two lowest levels.

The Lean theorems check the following necessary conditions:

- At a west endpoint there are at most **21** completed returns.
  The separate east-arrival quotas at relative heights 2,4,…,14
  are **0,2,4,6,5,3,1**.
- At the first next record at X+1, the arrivals equal the returns
  plus one, and there have been at most **22** arrivals.
- With the stronger local first-entry hypotheses, any nonempty
  frontier must have a mark at relative height at least six.
  This removes one more mask, leaving a roster of **428 distinct
  candidate masks**.

Neither realization of every mask nor eventual standard behavior
in span fourteen is asserted. The quotas apply before the next
record, not to all future visits of the column.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `GapTriangleReplay`, `ExposedBallot`, `ExposedPorts`
and `LocalFront` with their dependencies.

`ExposedPacked` connects the same 428 masks to stride-15 cut integers
using `SubbandMask`. Extracting the low 15 bits of an active column,
or of a suffix shifted to that column, gives a member of the checked
codebook. No condition is placed on bits in subsequent columns.

`ExposedGrammar` identifies exactly the 428 packed codes with the
local single-column return grammar. The maximum of 21 returns is
attained within that grammar (code 0x54a8). This checks the local
description's exactness; it does not assert that those grammatical
traces can be supplied by a physical western trajectory.
