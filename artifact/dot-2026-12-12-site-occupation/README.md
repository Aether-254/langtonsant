# Local occupation products and simultaneous frequencies

Run `bash check.sh` here with Lean 4.36.0. Namespace:
`LangtonsAnt.Occupation`. The starting board is arbitrary. Visits are
counted with multiplicity over observations 0 through n−1. Apply the
results at `run s T` for a window starting at T; nothing before T is
charged.

## A finite L-shaped rim

Fix integers x,y and natural numbers w,d. In the closed rectangle
[x,x+w] × [y,y+d], suppose each site on the north or east edge is
visited at most K times, K ≥ 1. No restriction is imposed on the
west or south edge, outside the rectangle, or on how often the
trajectory passes *beyond* these edges. Let

* M count visits to any chosen site on the bottom row in the rectangle;
* R_j count visits to [x,x+w) × {y+j}, excluding the east endpoint.

Then `staircase` gives the mixed product

    max(K,M)^(2^d) ≤ K · ∏_{0 ≤ j < d} (K + 20 R_j)^(2^(d−1−j)).

In particular, if each R_j ≤ R, `corner_budget` gives at the southwest
corner

    max(K,M)^(2^d) ≤ K · (K + 20 R)^(2^d−1).

One may always use R = n (`rim_power`), but a local budget can be
much smaller. Width and height may vary freely. The case d = 0 just
recovers the cap on the site itself. Rotations apply to the entire
board, including the initial heading.

The key estimate `segment_square` for a single row is

    M² ≤ B² + (8A + 12) R_0,

where B is the east endpoint count and A bounds the individual counts
on the next row within the same closed horizontal interval. The
one-sided slope for successive columns has a shared endpoint cost from
three edges. Summing differences of squares to the right gives this
estimate; no observations elsewhere are charged. Absorb B ≤ K and
iterate with the next peak enlarged to at least K.

## Moving lines

Suppose in a particular window each site on the entire row d above
p is visited at most A times, A ≥ 1. There is no east cap. In any of
the four orientations, `parallel_power` gives

    M^(2^d) ≤ (20 n)^(2^d−1) · A

for the count at p. The interval, site and parallel line can all vary.
Here telescoping along a half-row stops once its remaining occupation
vanishes. For an empty parallel line one can take A = 1. In particular,
`four_sides` shows that if n < L M and n ≥ (20 L)^(2^d), then in the
*same* window the head reaches distance at least d in each axial
direction from p (not necessarily at aligned sites).

## One sequence of windows for countably many fixed witnesses

Let F(T,n) specify **any** family of windows. Suppose that arbitrarily
long windows in F have n < L M for the same fixed point p. Given any
sequence of requested rows or columns, `Frequent.together` selects
one fixed site q_i on each requested line and a single sequence of
windows in F with strictly increasing lengths. In window k, p satisfies
its original strict inequality and **all** i < k simultaneously satisfy

    n < cost(L,d_i) · visits(q_i),

where d_i is the distance of p from line i, cost(L,0) = L and
cost(L,d+1) = 32 · cost(L,d)². This is not a uniform rate over i.
The sequence may be chosen to include every row and every column.

The local step uses one of the first 2L sites on the next row:
if n ≥ 48 L² and n < L M, at least one has n < 32 L² times its
count. Finite pigeonholing fixes one such site on arbitrarily long
windows. Restricting the family to preserve each chosen inequality
and then taking a diagonal sequence keeps the witnesses simultaneous.
This does not assert positive lower frequency on all windows, a
limit, or the existence of any frequent point.

The [sparse-ray packet](../dot-2026-12-12-sparse/) already supplies
qualitative ray propagation and an empty-segment estimate. The
[traffic packet](../dot-2026-12-12-traffic/) has a sharper coefficient
for a single locally exposed row with its stated buffers. The focus
here is the mixed local product with nonempty boundary, the moving
line estimate and joint witnesses on prescribed window subfamilies.
