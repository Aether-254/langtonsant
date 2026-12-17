# Dam: selected runs in a partially occupied slab

Entry `import BasinDamReport`, namespace `LangtonsAnt.Basin.Dam`.
Only direct prerequisite `BasinDikeReport`. Use `bash check.sh`
or Lean 4.36.0 with built dependencies on `LEAN_PATH` and
`bash check.sh --direct`.

Let W=B−A and let l be any duplicate-free list of N occupied
signed rank-r columns in [A,B), not necessarily exhaustive or
sorted. The `Marina.Rim` hypothesis is A≤B, a start west of A−1,
an initially white half-plane from A−1 east, and no rank r−1
query in columns A−2…B inclusive. Both signs are allowed, neither
exterior rank-r contact is restricted, and occupancy concerns
the full actual orbit.

* `starts` supplies a duplicate-free list d. Membership in d is
  exactly membership t∈l with t−1∉l. In particular the number
  of runs R=length(d) pertains only to the chosen list, even
  when the actual trace occupies a skipped column.
* The proof splits at the first unselected column (or the right
  edge). Each selected run satisfies Dike because no empty
  exterior low is needed. Its neighboring credits are disjoint
  from those of the next run: on ranks r…r+2 the fence uses
  columns A…B, and on r+3 it uses A+1…B+1, all inclusive.
  A one-column gap therefore suffices even for the halo.
* There are **C** distinct credited query times, C even, with
  **R≤N**, **N+R≤W+1**, **8N≤C**, and **28N≤3C+8R**.
  Eliminating the selected run count yields
  **36N≤3C+8(W+1)**. The empty interval or list is included.
* `rate` and `comparison` give the explicit even count
  **2 max(4N, ceil((18N−4(W+1))/3))**, using truncated natural
  subtraction. `window` replaces C by H−L only when every fenced
  query is in [L,H). These are bounds on query times, not on
  distinct sites or the time to first reach the cut.
