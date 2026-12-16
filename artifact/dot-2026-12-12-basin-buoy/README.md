# Buoy: 8m−1 time bound with both exposed end margins

Entry `import BasinBuoyReport`, namespace `LangtonsAnt.Basin.Buoy`.
The only direct prerequisite is `BasinJettyReport`. No table.
Run `bash check.sh` from the artifact in the Lake tree, or
`bash check.sh --direct` with the previously verified dependencies
on `LEAN_PATH` and the project's Lean 4.36.0 compiler.

Use signed rank r = column + signed height. The **whole orbit**
must query rank r at all columns x through x+m−1, and neither of
the two adjoining rank-r sites may occur. Rank r−1 must be absent
at every column from x−2 through x+m, inclusive. The start is west
of x−1 and the half-plane from x−1 east is initially white.
These are the `Line` hypotheses; neither maximality nor either
extra end margin is assumed for the earlier Jetty bounds.

1. The relevant exposed low is the western endpoint if q=false,
   the eastern endpoint if q=true. The junction immediately
   after that low is visited for the first time: the other low
   point beside that junction is absent. This fixes a square
   with three consecutive white turns. The high site two steps
   before the low recurs two steps after it. Its first displayed
   color must be black or else the exit junction had an earlier
   visit. Initial whiteness gives a **third** visit at an earlier
   time. See `Tip.three`; this is not a sharpness statement.
2. For m≥2, completely reconstruct the high row with that endpoint
   credited three times, the far end twice, the interior three
   times. It contributes 3m−1 queries, not 3m−2. The three-rank
   core in columns [x,x+m] costs 7m−2 times (`Line.core`).
3. The low and high rows give 4m−1 selected times. Their distinct
   successors and the predecessor of the first eligible time
   have the other rank parity and cannot meet this set. The
   strict west start rules out time zero for the predecessor's
   source. The empty rim keeps all witnesses in [x,x+m+1] and
   ranks [r,r+3]. This gives 8m−1 time witnesses for m≥2; for
   m=1 the same argument gives **nine**. `Line.box` and
   `Line.span` refer to actual query times, not distinct sites,
   consecutive occupancy, or times before an eastern cutoff.
4. `western` and `breach` supply `Line` at rank X+y+2, with
   both missing endpoints and one extra column before X made
   explicit. The latter keeps A≤x−2 for the original anchor.
   When end hypotheses fail, Jetty's weaker bound is unchanged.
