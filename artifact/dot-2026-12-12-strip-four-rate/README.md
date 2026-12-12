# Four-column dwell gives an upper bound on translating periods

Suppose an ant on any board has a translating tail contained in
four vertical columns. Its drift is axial. If its vertical drift
in one period is m, then **P≤34|m|**. The proof places increasingly
many whole periods in rectangles of height k|m| plus a constant
and applies the exact dwell capacity.

For an arbitrary-board path confined to the band and bounded
below in y, the running positive record reaches each height H
above the lower bound within the exact rectangle capacity,
at most 34H moves. This is not a lower bound on the endpoint
speed. Together with the 42-clock it gives a second proof that
a finite-support path cannot be eventually confined to four
columns, independent of the earlier nine-row rectangle proof.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `StripFourExact`, `StripFourEnd`, and `AxisTenSpeed`.
