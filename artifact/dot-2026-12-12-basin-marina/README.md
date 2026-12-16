# Marina: the 15/2 charge does not require missing low endpoints

Entry `import BasinMarinaReport`, namespace
`LangtonsAnt.Basin.Marina`. Only direct prerequisite:
`BasinQuayReport`. Run `bash check.sh` or use the project's
Lean 4.36.0 and already built dependencies on `LEAN_PATH`
with `bash check.sh --direct`.

Given signed rank r and A≤B, `Rim` requires a start west of A−1,
a white initial half-plane beginning at A−1, and no query at
rank r−1 in columns A−2 through B. There is **no** condition at
the two adjoining rank-r sites in columns A−1 or B. All occupancy
conditions refer to the actual full trace. The assumptions are
local in space; finite support or a translating tail is unnecessary.

* `Rim.rate` takes a duplicate-free list of N occupied rank-r
  columns in [A,B), not necessarily exhaustive. It supplies
  ceil(15N/2) distinct query times inside the same Quay fence.
  A `Fence` has columns A…B on ranks r through r+2, and columns
  A+1…B+1 on rank r+3. Its endpoint columns cannot double-charge
  a time between blocks separated by one missing low contact.
* For a run of length m≥2, the entering endpoint either has the
  absent outer neighbor used in Buoy, or three consecutive low
  sites give the third high visit by the wedge. Thus `Run.large`
  gives 8m−1 query times inside the unmodified fence.
* For a one-column run bounded by absent sites, Quay gives nine.
  If an adjoining low site occurs, the near junction has at least
  three hits, the far junction one, and the shared high site two.
  With the low this is seven. The repeated high site cannot be
  an exposed upper corner, so `extra` supplies another query
  on rank r+3 in column A+1 or A+2 of the one-column fence.
  It is disjoint from the other seven by rank, and the existing
  fence separation still applies. `Run.eight` certifies this case.
* `Rim.bill` decomposes the full interval at the first missing
  site or the interval's right edge; it also covers the empty
  interval. `Rim.window` requires all fenced times to lie in the
  indicated temporal window. This is not a distinct-site bound
  nor a deadline before the first crossing.
* `western` and `breach` give the same statement at rank X+y+2
  for an Inlet wall or a Reed breach, keeping the margin B<X
  and the stated west/start hypotheses.
