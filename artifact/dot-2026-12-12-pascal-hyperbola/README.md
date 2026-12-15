# Hot paths and hyperbolic spread

All estimates are for arbitrary initial boards, with or without
finite support. The queries in a window of length n are its first
n positions, not the terminal position. The center may be chosen
after viewing the window and need not itself be queried.

Write V(p) for the number of queries at p in the window. In
`LangtonsAnt.RangePower.Pascal`, `force` gives the following for any
natural K and h. If

    (2K+1) · 2^h + 2 < 2 V(p),

then **in each of the four closed quadrants based at p** there is a
monotone grid path from p through sites with more than K queries,
ending at absolute displacements d,e such that

    h² < 25 (d+1)(e+1).

The path is geometric; it need not be followed in this order by the
ant. The four paths need not be disjoint. In particular this product
is not a count of distinct sites or a claim that a rectangle is full.

`four` works with an arbitrary finite patch containing p when every
adjacent exterior site has at most K queries. In that version the path
lies in the patch, without a lower bound on the visits to its sites.
`route` gives the sharper pre-logarithmic northeast path test using
the explicit Pascal envelope.

## All-window consequences

Let m = floor(log₂ n), with log₂ 0 taken as zero. Let x and y be the
absolute offsets from an arbitrary **single** center.

* For n > 0, some query has **m² ≤ 81 (x+1)(y+1)**
  (`window_spread`).
* For m ≥ 13, some query has **m² ≤ 324 xy** (`window_product`).
  Both offsets are at that same query. This allows the two entire
  axes as part of the region xy ≤ M.
* If 81 max(2,4M) < h², every block of 2^h consecutive queries has
  a query with xy > M (`leave`). There are at least floor(n/2^h)
  such query times in any n-step run (`outside`). This is a temporal
  bound for a fixed M and center throughout the counted interval,
  not a uniform positive fraction independent of M.

There is no assertion of positive speed, transience or translation.

## Proof

Write P(i,j) for the Pascal coefficient, defined by the boundary
values one and the two-parent recurrence. Use weights

    (i+j+1) P(i,j) · 2^min(2i,2j+1)   on the west port,
    (i+j+1) P(i,j) · 2^min(2i+1,2j)   on the south port.

After trimming the first and last root query as in `ConeCurrent`,
double each port and add one. A continuation then has weight one
straight ahead and two across a turn. Multiplication by the displayed
weights ensures some child's weighted current is at least the parent's:
the two normalized coefficients are bounded by (i+1)/(i+j+2) and
(j+1)/(i+j+2). Follow a live child until the first step to the rim.

The final outward step costs at most

    max(a,b) P(a,b) · 4^min(a,b),    a=d+1, b=e+1.

`entropy` bounds this by 2^r for some natural r with r² ≤ 25ab. Its
proof uses only positive integer inequalities: for 2^j b ≤ a <
2^(j+1) b, a weighted Pascal induction gives both P(a,b) ≤ 2^(a+b)
and P(a,b) ≤ 2^((j+4)b). The first three aspect-ratio cases use the
former; the rest use the latter.

Choose a site visited at least as often as the average and orient its path away from the center.
If all shifted products are at most R then at most (2R)² sites need
covering; their extra logarithmic cost is at most 4√R. This gives the
constant 81. A two-step diagonal neighbor inside the same window
repairs a witness on an axis. No constants are claimed optimal.

## Replay

Use Lean 4.36.0 with compiled `ConeQuarter` and its dependencies in an
absolute colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Eight modules rebuild with warnings fatal. The final audit compares
64 reports for the public definitions, path predicate and theorems.
