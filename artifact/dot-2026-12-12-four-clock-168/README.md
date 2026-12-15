# Four-column cut histograms at period 168

Import `FourClock168`. For a finite-support ant translating from
time zero with period 168 and drift (4,y), its four east-entry
phase counts are, up to cyclic rotation, one of:

    (7,17,11,9)   (8,16,11,9)   (9,9,15,11)   (9,10,14,11)
    (10,10,13,11) (10,12,10,12) (10,12,11,11) (11,11,11,11)

The fixed vertical offset y is arbitrary. The statement implies
a necessary condition for an axial candidate after rotation and a
finite shift of the start; it does not establish any of these orbits.

`FourHistogram` first pairs individual cut crossings with the four
residue classes of the displacement at any positive lag, after a
finite observation horizon at each sufficiently far cut. The sum
is exactly 44 at lag 168 by the horizontal-move conservation law.
The four distinct two-cut toll inequalities come from AxisTenTransfer.
Only the bounded arithmetic table uses `decide +kernel`.

Run `bash check.sh <absolute-LEAN_PATH>` with Lean 4.36.0 and
precompiled `PeriodCutHistogram`, `AxisTenTransfer`, and their
transitive dependencies.
