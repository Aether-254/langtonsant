# Weir: a fourth peak visit in every three consecutive tips

Entry `import BasinWeirReport`, namespace `LangtonsAnt.Basin.Weir`.
Only direct prerequisite: `BasinCoveReport`. Use `bash check.sh`
or Lean 4.36.0 with all prerequisites on `LEAN_PATH` and
`bash check.sh --direct`.

In signed coordinates let a low contact be at (x,y), its
junctions at (x,y+1) and (x+1,y), and its peak at (x+1,y+1).
The ant is not reflected. The two signs use different incident
time indices.

* `spread` concerns three consecutive `Buoy.Tip` contacts at
  (x−1,y+1), (x,y), (x+1,y−1), each with the stipulated exposed
  junctions. At least one of their three peak sites has four
  distinct query times. No absence at either end is needed.
* A middle peak with no fourth visit has exactly three visits.
  The two pairs of junction incidences, together with the
  white-black-white pattern at the peak, force one junction
  onto all three visits. Since only one white at the junction
  uses this peak, that junction has at least two black visits
  with a preceding white.
* That earlier white singles out one adjacent peak visited
  on all three occasions. If it had no fourth visit, the
  three induced visits would exhaust it, and the first of
  them would read white. The other endpoint of the low's
  four-step return would then also connect both lower legs
  and read white. The only three intervening reads are white,
  a contradiction. No bound on the time of any last visit is
  assumed. This argument also covers a peak on an outer tip.
* `high` counts disjoint triples for any `Marina.Run` of m≥2
  contacts, giving **3m + floor(m/3) − 1** distinct peak
  query times. Only the interval containing the one weak end
  is charged the minus one. `price` for any m≥1 gives
  **8m + 2 floor(m/3)** distinct query times inside the same
  `Quay.Fence`. The singleton uses Cove. The run in [x,x+m)
  has all low sites occupied on signed rank r, start west of
  x−1, initially white half-plane from x−1 east, and no
  rank r−1 query in x−2…x+m. The exterior rank-r contacts
  may be present.
* The four-rank fence uses x…x+m on ranks r through r+2,
  and x+1…x+m+1 on rank r+3, endpoints inclusive. `window`
  assumes all fenced times are inside the stated time interval.
  This is a count of actual query times, not of distinct sites
  or a deadline before the first low. No finiteness or
  translating-tail assumption is used.
