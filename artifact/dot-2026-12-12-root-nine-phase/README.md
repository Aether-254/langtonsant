# Temporal escape with the 11/100 occupation line

Let E count query times outside a list of at most m sites, in any
window of n queries. The window can start from any board. Repetitions
are allowed and the list can be chosen after seeing the trajectory.

| m | guaranteed inequality |
| ---: | --- |
| 9 | 9 n ≤ 100 E + 1905 |
| 10 | 6 n ≤ 100 E + 1370 |
| 11 | 3 n ≤ 100 E + 685 |
| 12 | 2 n ≤ 100 E + 723 |
| 13 | n ≤ 100 E + 495 |
| 12 + 2k | 2 n ≤ 100·3^k (E+4) + 323 |
| 13 + 2k | n ≤ 100·3^k (E+4) + 95 |

These bounds improve the guaranteed long-window rates, not
necessarily the additive errors on short windows. At eleven sites,
for example, the new 3/100 compares to 1/54 from peeling to seven
sites with the 42/5 line, and 1/84 from parity alone with that line.
For twelve sites the new 1/50 compares to 2/189 from peeling to six.

In `LangtonsAnt.RangePower.Root.Phase`, the count on any one coordinate
parity class is at most min(t·(11n+305),25n+75)/100 for t selected
sites of that class. The existing interpolation and rounded class
bounds give the estimates through eleven sites. Then
`LangtonsAnt.RangePower.Root.Peel` removes two extrema at a time;
each removal costs a factor of three for E+4. None of the rates is
claimed sharp. These are time counts, not distinct site counts.

## Replay

Use Lean 4.36.0, compiled `RootNine`, `PeelTime` and their dependencies.
Run `sha256sum -c SHA256SUMS.txt`, then `bash check.sh "$PREREQUISITE_PATH"`.
Both strict modules rebuild and all 14 public theorem reports must match.
