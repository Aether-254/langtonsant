# Levee: signed demand on an exposed tip

Entry `import BasinLeveeReport`, namespace `LangtonsAnt.Basin.Levee`.
Direct prerequisite `BasinWeirReport`. Use `bash check.sh`, or use
`bash check.sh --direct` with Lean 4.36.0 and built dependencies
on `LEAN_PATH`. This is entirely symbolic.

A tip at signed (x,y) has its peak at (x+1,y+1). The left
junction at (x,y+1) is indexed by (x,y) and the right junction
at (x+1,y) by (x+1,y−1). All exposure and low-contact assumptions
refer to the full actual orbit.

A junction requests one peak if it has a white query followed
by two black queries, not necessarily consecutive. This white
is necessarily the first query at the site: there is another
white between the blacks and there can be no third white there.
That first white specifies either the east or north peak. The
latter case points west in the ordered low columns and is called
`Westward`. A junction cannot issue both requests.

* `East.five` for q=false and `Westward.five` for q=true:
  the request touching the low's exit leg forces five actual
  visits at the peak. The earlier endpoint of the four-step
  return cannot have used the requesting junction. Hence it
  reads black; initial whiteness supplies a fifth, earlier hit.
  `double` gives five when both junctions request the same peak,
  since one of the two requests must concern its exit leg.
  These results require a `Buoy.Tip` and the stated request(s),
  not an additional assumption on the opposite low.
* `Claim.before` and `Claim.pass`: if a requested peak has no
  fifth visit and the other junction has two incidences there,
  the first induced visit reads white. Three distinct visits
  then use that other junction. `East.transfer` and
  `Westward.transfer` give a request in the same direction
  there, requiring the opposite adjacent low. The proof counts
  all earlier hits, not just hits in a selected window.
* `value` is −2 for an east request, +2 for a westward request
  and 0 for neither. `local_charge` assumes the tip and **both**
  adjacent occupied lows (x−1,y+1) and (x+1,y−1). It gives
  n distinct peak query times with 3≤n≤5 and
  **3n ≥ 11 + value(right) − value(left)**. At most three visits
  force a drop of at least two. At most four force no rise.
  For five visits the full range of endpoint values is allowed.

This local claim does not assume any time cutoff or eventual
translation. It does not assign zero values to unexamined ends,
and does not apply the 11-unit charge at a tip with a missing
adjacent low.
