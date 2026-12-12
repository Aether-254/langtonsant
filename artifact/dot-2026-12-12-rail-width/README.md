# Transverse width costs for axial translating tails

For every pair of times in a two-cell axial translating tail,
its transverse displacement D satisfies **8D + 68 ≤ P**.
This is stronger than a lower bound on period alone.

The proof counts north traffic through all occupied consecutive
transverse cuts. Forced end traffic, and the constraint that
successive counts 1, 2 must be followed by at least 3,
give the linear width cost.

As a conditional application: at period 140 any horizontal axial
tail must stay within exactly ten rows and visit both extreme rows
within its first period. The vertical result follows by rotation.
This is a restriction, not a claim that such a tail exists.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0,
with AxialRailResidue, TwoAxialTraffic, AxialNineCertified and NinePeriod
(and all of their transitive dependencies) already compiled.
