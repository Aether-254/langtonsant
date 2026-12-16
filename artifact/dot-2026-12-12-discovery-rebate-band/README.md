# Local credit at an erased first return

Import `SnowRebateBand`. In
`LangtonsAnt.Oblique.Clock.Snow.Winding.Rebate`, let R count repeat
queries of an arbitrary turning path on [0,N), and let U count
distinct queried sites in a chosen region.

* `mono` and `complement`: U is monotone under support inclusion,
  and U plus its outside counterpart plus R equals N.
* `local_charge`: deleting a knot of length L decreases R+U by
  at least d whenever d consecutive departing vertices inside the
  deleted interval belong to the region. The tail may revisit any
  of them; the proof compares finite sets, not disjointness from
  the tail. The retained query at the returning endpoint is not
  one of the d selected times.
* `capacity`: a coordinate rectangle of radii x,y costs at most
  (2x+1)(2y+1) units of U.
* `six`, `six_charge`: for a positive ring with the concave
  entrance of the Collar packet (or a knot at the starting time),
  choose min(6,L) distinct consecutive departing vertices in eleven
  columns centered on the initial head, within vertical radius L.
  The indicated interval never wraps. The same count is lost from
  R+U in the indicated rectangle.

In namespace `Winding.Path.Knot`, `shortfall` states the seam
condition that forces this geometry. With m queries strictly
after the return, extra=1 for matching departure directions and
m>0, 0 otherwise, let δ=1 if m=0 and 0 otherwise. If the loss of
signed turns exceeds 1+extra+δ+2·[return bit is white], then the
ring is positive with the above entrance if the knot is not the
initial site. The loss is at most min(6,L)+2·[return bit is white].
Eight turns of loss force a black closing bit and L≥6.

These are local symbolic lemmas only. Run `bash check.sh` for a
strict replay and the ordinary-axiom audit.
