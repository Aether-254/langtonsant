# Visit frequency, sparse rays, and bounded holes

Run `bash check.sh` here with Lean 4.36.0. Namespace:
`LangtonsAnt.Returns`. No initial support assumptions are used.

For an n-step window beginning at T, let V(p) count times t in
[T,T+n) with the head at p. A point is **sparse** if for every positive
k, all sufficiently long windows satisfy k V(p) ≤ n, uniformly in T.
This is zero upper Banach density in time; the threshold can depend on p.
A **frequent** point is one for which this fails, not necessarily one
with a positive limiting density. A quiet point (only finitely many
visits) is sparse, but no converse is used.

* **One sparse coordinate ray forces every point to be sparse.**
  In particular a single ray of individually quiet sites suffices,
  even with unbounded last-visit times (`sparse_of_quiet_ray`).
* Conversely, one frequent site forces frequent sites on every
  coordinate ray. Every nearest-neighbor component of sparse sites,
  and likewise every component of quiet sites, must then be bounded.
  Each component is a finite rectangle, separated from others of the
  same kind by distance at least three (`sparse_closed`,
  `Frequent.bounded_sparse`, `Frequent.bounded_quiet`, and the
  `Closed` geometry in the returns packet).
* **A single empty horizontal segment gives a quantitative local
  bound** (`ClearCap.budget`). If the row d steps above p is unvisited
  from x(p) through x(p)+span(d,k), then
  k (V(p)+4) ≤ n + (32k)^(2^d).
  Here span(0,k)=0 and span(d+1,k)=4k+span(d,32k²).
  The head can travel anywhere else during the window.
* In a window confined to H rows, the same estimate holds at every
  site with d = ceil(H/2). Thus, for an eventually strip-confined orbit,
  sparsity is **uniform in both the site and the starting time**
  (`Strip.uniform_sparse`).

## Argument

An average over the row of p finds one of the first 4k cells to its
right (including p) visited at most n/(4k) times. Propagate its bound
backward using the additive horizontal current inequality. If all 4k
cells one row above satisfy 32k²(V+4) ≤ n+C, then 2k V(p) ≤ 2n+C.
This pushes sparsity one step south of a ray. Iteration and rotations
cover the plane. Iterating the numerical estimate instead yields the
explicit cap bound. Finally the current inequalities also show that two
sparse neighbors force the center sparse, giving the rectangle law.

These conclusions do not imply that all orbits are transient, or that
zero upper density at a site prevents its infinite recurrence.
