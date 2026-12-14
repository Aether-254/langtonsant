# Bent bottlenecks and a uniform near-axis support fraction

Namespace `LangtonsAnt.Bent`. All counts are of **distinct sites**
queried at times 0,…,n−1, not visits or elapsed time. T is the full
queried support size. For a set S, write K for the length of `exterior`
(queried sites outside S) and M for the length of `ink` (queried sites
in S that were initially black). The two lists are disjoint.

## Arbitrary bent regions

After any one rotation by a multiple of 90°, suppose that:

* `Seats W S`: each row of S has at most W sites. They need not be
  adjacent or line up with neighboring rows.
* `Windows R S`: in **every** R consecutive rows there are 21 consecutive
  rows where all sites of S lie within the same ten consecutive columns.
  The 21 rows and ten columns may be chosen anew in each R-row block.

Together these hypotheses (in some single orientation) are
`Admissible R W S`. The prefix inequality `adaptive_bound` is valid on
**every board**:

    T ≤ W·R·(K+M+2) + W + K.

The region need not be selected before seeing the prefix.
`support_density` gives on finite-support boards

    (W·R+1)r < d  ⇒  ∃ N, ∀ n ≥ N, ∀ admissible S, r T ≤ d K.

`robust_density` works on any board with K+M in place of K. The more
basic `row_span` needs no seat hypothesis; a list of q rows covering
the exterior or initially black queries bounds the entire prefix, even
the endpoint at time n, to R(q+2)+1 rows.

Why: the 21 rows allow either checkerboard alignment of the 20-by-10
axial barrier. A full passage must query an exterior site or an
initially black site. Charge different rows for disjoint blocks, split
them across the two sides of the initial row, and finally cover the
interior at W sites per row.

## Uniform strips, with no denominator bound

Let A = max(|a|,|b|) and B = min(|a|,|b|). If

    A > 0,    21 B ≤ A,    U−L < 10 A,

the strip L ≤ ax+by ≤ U is admissible with R=41 and W=10
(`strip_admissible`). Hence `strip_bound` and `strip_density` give

    T ≤ 411 K + 410 M + 830,                   any board;
    r T ≤ d K eventually for 411 r < d,        finite support.

These use the same exterior and interior-ink lists as
`NearAxis.Flux`. Unlike the earlier price-dependent fraction, the
eventual bound is uniform over **all** admissible normals with no bound
on magnitude, reduced denominator or slope period. The width condition
here is 10 A, not the earlier envelope. There is no temporal-density
or permanent-exit claim.

For a positive major coefficient a, the left edge
floor((U−b y)/a)−9 gives ten columns containing the strip at row y.
Because 21 |b| ≤ a, every change of the edge forces it to remain
constant through the next twenty rows (`edge_stable`). Every 41-row
block therefore contains a 21-row plateau. The generic
`admissible_of_stable` also allows arbitrary jump sizes and directions
when the plateau condition holds.

## Replay

Use Lean 4.36.0 with an absolute colon-separated prerequisite path
including `FluxDensity`, `SiteRatio`, `TenProof` and their transitive
dependencies.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks six modules in a fresh directory with warnings fatal
and compares 22 public theorem reports with `axioms.txt`.
