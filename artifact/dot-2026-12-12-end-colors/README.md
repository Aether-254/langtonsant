# Endpoint color witnesses for sparse wall traffic

The results apply to **any** board, including infinite backgrounds.
All n queries are at times 0,…,n−1. The terminal board is the board
after n updates. The last queried point is at n−1, not n.

## A local alternative

Fix a query i < n at (x,y). Suppose neither the first nor the last
queried point is in its centered 43-by-19 rectangle (within 21 columns
and 9 rows). If there is no interval of eleven consecutive rows
containing y, each represented in the trace within 21 columns and
10 rows of (x,y), then the smaller 43-by-19 rectangle contains

* strictly before i, queried sites of **both initial colors**, and
* strictly after i, queried sites of **both terminal colors**.

This is `LangtonsAnt.AxialTen.Clip.four_colors`. Colors are sampled
on two fixed endpoint boards, not at the respective witness times.
The witnesses need not be four different sites. The proof applies
the clipped table to the earlier trace and to the reversed trace,
and reflection with complementation handles the opposite color.

## Ordered contacts and guard sets

Namespace `LangtonsAnt.Picket.Mesh`. For any prescribed pair of colors
b,c, a contact is a pair of sites p,q queried at j,k with j+2 ≤ k < n;
p has initial color b and q has terminal color c. Coordinate differences
are at most 42 on both axes and at most 18 on at least one. The sites
may coincide if revisited.

Let G be **any** list containing at least one endpoint of each such
contact. More generally `Guards` only requires that deleting G from
the possible witness sites kills the simultaneous four witnesses at
every center, in each orientation. The center itself need not be deleted.

For any admissible mesh S, let T count distinct queried sites and K
the distinct sites outside S. Then `guarded_range` proves

    T ≤ 861 K + 817 (|G|+2).

A retained site with no nearby exterior witness must lack the interval
above. It is therefore near the start, near the last queried point or
near a guard. The area 817 is the 43-by-19 witness box. In particular
`contact_range` uses the smaller of the distinct source and sink counts
for **any** b,c (`budget`), not all cells of either color. If the guard
budget stays bounded, `density_of_separation` gives every fraction
below 1/861 outside S eventually, measured on distinct sites.

## Time and independence

For D meeting every 5+2m consecutive integers, m = 0,…,3, now let V
count **visits** to columns indexed by D or separately to rows indexed
by D. Then `contact_time` gives

    n < (scale(m) · (V+budget+2))^(m+2),

with the previously checked scales 161, 6743, 5700 and 5154.
`resilient` and `survives` use the sharper `deadline` formula: if
V ≤ K but n ≥ deadline(m,K,P+1), the simultaneous four witnesses
survive deletion of any P possible witness sites, as does a contact
of each prescribed color pair. For P = 2(J−1), `independent`
constructs J contacts with no sites shared between different contacts.
This is not a positive temporal density claim.

There is also geometric independence. `packing` selects a list L of
centers with pairwise disjoint 43-by-19 boxes, each certifying both
initial colors before its center time and both terminal colors after.
The same L works for **all** regions S satisfying `Broken S` in this
orientation. With K again counting distinct exterior sites,

    T ≤ 861 K + 1634 + 3145 |L|.

The constant 3145 is 85·37: an unselected mixed center must lie in one
of the doubled neighborhoods by maximality. `packed_rows` and
`many_boxes` give the corresponding visit deadlines for any array of
row walls. Rotating the state exchanges the two axes.

## Replay

Supply an absolute colon-separated path containing compiled
`MeshWindow`, `StripOccupancy` and all transitive dependencies with
Lean 4.36.0.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks six modules in a fresh directory with warnings fatal
and compares all 27 public theorem reports with `axioms.txt`.
