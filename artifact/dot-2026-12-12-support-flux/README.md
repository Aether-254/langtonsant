# How much of the queried support must miss a cross?

Namespace `LangtonsAnt.Mouth.Pocket.Ten`. All counts below are counts of
**distinct cells** at times 0,…,n−1, not time spent there. Pick any
ten consecutive columns and any ten consecutive rows. The cross is their
union. Write

* S = `rangeSize s n`: all queried cells;
* K = `leakage X Y s n`: queried cells outside both arms;
* M = `armInk X Y s n`: initially black queried cells in exactly one arm.

Then, with **no hypothesis on the board**, `local_bound` gives

    S ≤ 201 K + 200 M + 6040.

The center square, unqueried cells and initially black exterior cells do
not contribute to M. `range_cover` allows a list covering the exterior
cells in place of K. `range_bound` allows any cover of the initial black
support in place of M.

For finite initial support, `support_density` proves that for each rational
a/b < 1/201 (nonnegative a, positive b), eventually

    a S ≤ b K

uniformly over **all** placements of both arms, even if picked anew at
every prefix. In particular, 1/202 works eventually. The same conclusion
requires only uniformly bounded M (`density_of_bounded_ink`). On arbitrary
boards `robust_density` gives a S ≤ b(K+M). This is not a time-density
bound, a claim that the path stops returning, or an optimality statement.

## Why one charge per exterior cell suffices

The previous cross theorem bounds each coordinate span by charging the
corresponding levels of paid cells. Naively a new exterior cell could
cost two levels. Instead, look at the first visit to each such cell. If
its predecessor was exterior, one coordinate is shared; otherwise one
coordinate is immediately outside an arm. Exempt the starting coordinate
and the two arm boundaries on each axis. `Track.split_leaks` constructs
two lists U and V jointly costing at most K.

A paid level other than these exceptions is covered by U or V, an arm's
ten free levels, or queried ink in exactly the corresponding arm.
Consequently the two padded extents together have size at most

    20(K+M) + 604.

There are at most ten cells per level in either ribbon, plus K sites
outside both. This yields the displayed finite bound. Finally, the
finite-set escape theorem implies S grows without bound; the additive
constant can be absorbed uniformly in the choice of the cross.

## Replay

Use Lean 4.36.0 and an absolute colon-separated LEAN_PATH containing
`CrossTen` and its dependencies, including `TenBudget` and the generated
certificate modules.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script rebuilds the four modules in a fresh temporary directory
with warnings fatal and compares 18 axiom summaries with `axioms.txt`.
