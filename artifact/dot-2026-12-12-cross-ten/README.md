# Escape from moving axial crosses

A **cross** is the union of ten consecutive columns and ten consecutive
rows. The origin (X,Y) of their intersection can be chosen after each
prefix and need not be anywhere near the start. Times 0,…,n−1 are queries;
the terminal point at time n still counts towards the coordinate spans.

In `LangtonsAnt.Mouth.Pocket.Ten`, let M be the length of any finite cover
of the initially black cells and K the number of distinct queried cells
outside the cross. Then `cross_span` proves

    x span ≤ 20(M+K)+241,
    y span ≤ 20(M+K)+241.

In fact `cross_height` needs only a cover of the exterior **rows** and
`cross_width` only the exterior **columns**. Apply the twenty-row toll to
the entire prefix, charging at most M rows for initial ink, K for exterior
cells and ten more for the horizontal arm. Rotate for the other coordinate.

For finite initial support, `cross_levels` excludes a bounded number of
levels in both coordinates on the exterior. `cross_cover` and
`cross_divergence` imply that the number of distinct exterior cells tends
to infinity uniformly over all placements of the two strips. For each T,
`cross_escape` supplies a single finite horizon N such that every placement
has a simultaneous escape at some T ≤ t < N. The time t may depend on
placement. No positive density or permanent escape is asserted.

In `LangtonsAnt.AxialTen.Certified`, `fresh_slab_spread` gives a local
ten-unit transverse span within any completely crossed 21-column slab
sufficiently far east of a finite initial support. `horizontal_phase_spread`
and `vertical_phase_spread` force a transverse span of at least ten units
in each full period of an axial translating tail: at least eleven integer
levels, not ten.

## Replay

Use Lean 4.36.0 and supply an absolute colon-separated LEAN_PATH containing
`TenBudget`, the generated table modules and their dependencies.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

This rebuilds the three modules in a fresh directory with strict warnings
and checks the printed axiom summaries of all 15 public theorems.
