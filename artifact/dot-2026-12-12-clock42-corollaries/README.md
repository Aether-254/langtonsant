# A nonstandard finite-support period must be at least 120

The checked 42-clock and the previous diagonal width classification
imply that **104 is the only positive translating or eventual read
period below 120** for a finite-support orbit. At that period it is
the standard highway. In particular, the previously remaining period
114 is impossible. These are lower bounds, not existence results at
period 120 or a proof of general eventual periodicity.

For axial drift, the same clock shows that all periods below 168 have
two-cell displacement. Combining the prior lower bound 148 with
the exact two-cell congruence leaves only **148, 156, or 164**
as possible axial periods in that range.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `Period116Verified` and `AxisTenSpeed`.
