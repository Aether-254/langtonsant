# Linear dwell bound in a three-column strip

A classical ant on an **arbitrary board** can spend at most
**10H − 6 consecutive positions** in any 3-by-H rectangle, for H ≥ 2.
The strip need not be initially white and the estimate applies to
any finite trajectory segment, not just a first visit.

The middle-column cell of any row is visited at most five times
as long as the ant stays in the three columns. At either end of a
rectangle it is visited at most three times. A small row automaton
accounts for visits on both horizontal arrival axes; time reversal
reuses the aligned case for the other axis. Alternation between the
middle and side columns turns the visit count into the dwell bound.

Equivalently, within 20R + 4 steps the ant must leave the band or
visit a row more than R from its starting row, for R ≥ 1. This is
a bound on the largest excursion, not on the final position.

Check with Lean 4.36.0:
`bash check.sh <precompiled-LEAN_PATH>` with `StripPair`
from strip-retreat and the upstream `TimeReversal` compiled.
