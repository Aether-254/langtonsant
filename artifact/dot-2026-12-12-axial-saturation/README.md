# Axial periods are at least 148

No positive translating period below **148** is possible with straight
horizontal or vertical drift. This excludes the former saturated
period-140 case. For a two-cell axial displacement in one period,
the stronger bound **8D + 76 ≤ P** holds for every transverse
displacement D between two times in the tail.

If an axial period 148 exists, its tail occupies exactly ten rows
(or ten columns for vertical drift) and visits both extremes in
the first period. This is not an existence result.

A targeted additional kernel certificate excludes a total of 13
entries across the lowest five cuts, using 9,076 computational
nodes across 256 pieces. The upper-end certificate, positive
interior traffic, and the two-cell period congruence then imply
the improved width cost. Larger axial drifts remain excluded
below 152 by the 38-clock.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
the axial-traffic, axial-frame-nine, rail-width, axial-nine and
axis-thirty-eight dependencies compiled. Python only generates
a proof source whose hash is pinned and whose contents Lean checks.
