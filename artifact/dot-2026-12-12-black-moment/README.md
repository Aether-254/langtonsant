# Exact black-cell moments on a translating tail

For an additive integer coordinate f, let M(t) be the sum of f over
black cells. A finite board is represented by a list with no duplicates.
For a translating tail of period P, drift v, and black growth g per
period, Lean proves for every t in the tail

    M(t+2P) + M(t) − 2 M(t+P) = g f(v).

In particular g=12 on the standard highway: each coordinate has
second difference ±24, according to its drift component. The
`moment_quadratic` theorem gives the exact expansion after any
number of periods, not just the leading term.

Dividing the first moment by black population gives the black-cell
centroid. Once one period has elapsed, **the centroid stays within a
bounded distance of half the ant's position** in each coordinate.
`centroid_half_head` proves the integer inequality before division.
The bound is uniform across phases; the proof uses at least eight
net new black cells per period. It is conditional on a translating tail.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
the existing `PeriodicGrowth` and `BlankHighway` modules compiled.
