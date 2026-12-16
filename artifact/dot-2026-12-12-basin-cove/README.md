# Cove: eight distinct query times per exposed low contact

Entry `import BasinCoveReport`, namespace `LangtonsAnt.Basin.Cove`.
The only direct prerequisite is `BasinMarinaReport`. Use
`bash check.sh`, or Lean 4.36.0 with the prerequisites on
`LEAN_PATH` and `bash check.sh --direct`.

Let the signed rank be r and the low column interval [A,B).
The hypothesis `Marina.Rim` requires A≤B, a start strictly west
of A−1, an initially white half-plane from A−1 east, and no
rank r−1 query in columns A−2 through B inclusive. Neither
rank-r site at A−1 or B has to be absent. Both signs are allowed.

* `rate` takes any duplicate-free list of N occupied rank-r
  columns in [A,B). It supplies **8N distinct query times** in
  `Quay.Fence`: columns A…B on ranks r through r+2 and columns
  A+1…B+1 on rank r+3, all endpoints inclusive. This is not a
  count of distinct visited sites or a first-passage deadline.
* For a maximal nonempty run of m contacts, `First.quiet` holds
  up to the predecessor of the earliest low. Its exit junction
  is fresh. A repeated high site before this low then forces a
  break in the sequence of eligible two-step links: absent such
  a break, the high abscissa would decrease strictly in signed
  coordinates. `both` adds two distinct predecessors to all
  selected successors. The earliest eligible visit has a
  predecessor by the west start; the other uses the two-step gap. Thus
  `large` gives 8m times for m≥2 and `single` gives ten for m=1.
* If the run is clipped at an occupied exterior low, the
  white junction event associated to it instead gives a spare
  time inside the fence. Neither of its two neighbors is an
  eligible even time. `charged` proves disjointness from all
  predecessor/successor times, so `clipped` recovers the same
  8m for m≥2. The arbitrary singleton case reuses Marina's eight.
* `account` splits the full roster at missing sites, retaining
  the column restriction on the outermost rank. Even adjacent
  blocks separated by just one missing low have disjoint time
  credits. The empty interval and incomplete lists are allowed.
  `span` gives i+8N≤j+1 for two fenced times when N>0, and
  `window` gives 8N≤H−L if **every** fenced time lies in [L,H).
* `western` and `breach` specialize this to the western
  rank X+y+2 with B<X under their stated geometric margins.
  Occupancy here always refers to the actual full orbit, not
  a virtual cyclic trajectory. No finite-support or periodicity
  assumption is needed for the rate itself.
