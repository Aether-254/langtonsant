# Quay: an additive 15/2 query charge on gapped exposed ranks

Entry `import BasinQuayReport`, namespace `LangtonsAnt.Basin.Quay`.
The only direct prerequisite is `BasinBuoyReport`. No tables.
Run `bash check.sh` from the artifact in the Lake tree, or
`bash check.sh --direct` with previously built prerequisites on
`LEAN_PATH` and the project's Lean 4.36.0 compiler.

The signed rank is column plus signed height. In `Slab s q A B r`,
the interval of interest is [A,B). Neither adjacent rank-r site
(A−1 or B) is ever queried, and rank r−1 is absent in every column
from A−2 through B. The start is west of A−1, and all points from
A−1 east are initially white. Endpoints and margins matter.

* `Slab.bill` constructs a duplicate-free roster of **all** rank-r
  contacts in that interval and an aggregate time-credit witness.
  It splits on the first missing column, so each positive run is
  maximal. If its length is m≥2 then 2·(8m−1)≥15m. A singleton
  costs nine; zero contacts require none.
* On ranks r through r+2 only columns A…B are credited. On rank
  r+3 only A+1…B+1 are credited. `Fence.ends` and `Fence.separate`
  show that the one-column halos cannot double-charge a time,
  even when exactly one column separates maximal runs.
* `Slab.rate` accepts **any** duplicate-free list of occupied
  columns on that rank in [A,B), even if some contacts are omitted.
  It supplies at least ceil(15·length/2) distinct actual query
  times in the fenced region. These are **not distinct sites**.
  Neither continuous occupation nor a deadline before first
  passage is asserted. `Slab.window` has the explicit hypothesis
  that every query in the fence belongs to [L,H).
* `western` and `breach` provide the slab geometry at rank X+y+2
  with the two missing endpoints and the necessary fresh and
  column margins retained.
