# Axial translating periods are at least 140

The streamed timed-rail check proves 140≤P for any exactly two-cell
axial translation of a finite-support ant, without a primitivity or
paint-growth restriction. Combined with the 38-clock, the result now
holds for all axial displacement sizes. No shorter axial tail is possible.

The larger certificate streams partial arrival and departure lists, and
matches their affine clock inequalities. A branch is cut only by a
checked inconsistency. The Python generator produces three bounded
proof modules checked inside Lean, and their hashes are recorded.

Run `bash check.sh <LEAN_PATH>` with the precompiled TwoAxialFrame
and NinePeriod dependencies (including all imports). This regenerates
and checks the old and new timed-rail proof modules before using them.
