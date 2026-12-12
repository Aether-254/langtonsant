# Exact dwell capacity of three-column rectangles

The maximum possible number of **consecutive positions** in a
3-by-H rectangle is

| Height H | Maximum positions |
| --- | --- |
| 0 | 0 |
| 1 | 2 |
| 2 | 12 |
| H ≥ 3 | 10H − 12 − (H mod 2) |

`rectangle_max` bounds arbitrary boards, including infinite ones.
`rectangle_exact` proves the matching lower bound for finite-support
boards at any location. For H ≥ 3 an explicit finite board attains the
maximum and exits north at the very next position.

The large-height upper bound keeps both endpoint costs, with parity
coupling between the two outer row pairs. The witness composes small
checked trajectory tiles. Small heights use a kernel-checked decision
tree that chooses a color on each first visit and stores it for revisits.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
`StripOccupancy` from the earlier strip-occupancy packet compiled.
