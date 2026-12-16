# Jetty: 8m−3 query times from m consecutive exposed contacts

Entry `import BasinJettyReport`, namespace `LangtonsAnt.Basin.Jetty`.
The only direct dependency is `BasinPierReport`. No tables.
Use `bash check.sh` in a Lake tree or `bash check.sh --direct`
with Lean 4.36.0 and previously verified prerequisites on `LEAN_PATH`.

Use signed rank r = x + signed y. Let m≥2. A `Chain` has a
query at rank r in each column x through x+m−1, no query at rank
r−1 in columns x−1 through x+m−1, initially white half-plane from
x−1 eastward, and start west of that half-plane. These refer to the
whole orbit. No bound on other ranks, finiteness, translation or
temporal ordering of the contacts is required.

* `Chain.first`, `second`, `third` certify disjoint query-time
  counts m, 3m−1, 3m−2 on rows of rank r, r+1, r+2. The column
  ranges are respectively [x,x+m−1], [x,x+m] and [x+1,x+m].
  Interior junctions cost three; boundary junctions cost one.
  Interior high sites cost three by the two-junction wedge, the two
  endpoint high sites cost two. This includes m=2 where the high
  interior range is empty.
* `Chain.price` sums these to 7m−3 times. The first and third rows
  contribute 4m−2 times on equal rank parity. Their successors and
  one extra predecessor of the first eligible event contribute
  another 4m−1 distinct times on opposite parity. No predecessor is
  used at time zero. The empty rim ensures the new witnesses lie
  in ranks r+1 or r+3 in columns [x,x+m+1].
* Thus there are at least 8m−3 distinct query times in columns
  [x,x+m+1] and ranks [r,r+3]. Two such times differ by at least
  8m−4. This is **not** a count of distinct sites, nor a contiguous
  run or a bound on the time before some fixed first crossing.
* `western` and `breach` specialize the result to the fresh side
  of an Inlet wall or a thirteen-slack Reed breach with cap eleven.
  They require all m claimed rank-(X+y+2) contacts. In the breach,
  the west endpoint has to lie at or east of the anchor; its
  occurrence forces it to be strictly east and supplies the margin.
