# The asymmetric window: 17 columns at both spans

The span-13 detector now needs **17**, not 18, forward columns. In
the stronger asymmetric test the ant begins west of X−5 and all
columns at or east of X−5 are initially white. The detector checks

* a lower weight bound B from column X−6 through X+17;
* an upper weight bound B+13 only from X through X+17.

If the observed walk reaches X+17 under these conditions, its tail
is standard. There is no condition on future confinement. The
symmetric span-12 and span-13 tests also work at advance 17.

This additionally tightens the two rim constraints of any
hypothetical nonstandard span-14 translating tail: the lower rim
must be represented in 24-column residue windows, and the upper rim
in just 18. The finite obstruction has both visited-cell and ink forms.

`asymFast` implements the asymmetric test; `Online.Hashed.seek` at
parameters 13, 6, 17 implements the symmetric sufficient test in
one trajectory pass. Each is sound, and eventual acceptance of each
is equivalent to standard behavior on the input, not universal.

Run `bash check.sh <precompiled-LEAN_PATH>` with the energy-window,
span-twelve-rims, finite-rectangles, wide-window and window-hash
dependencies built. The existing 343 certified energy-table chunks
are reused unchanged.
