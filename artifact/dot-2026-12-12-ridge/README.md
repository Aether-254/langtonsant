# Exposed rims and the shape of a sparse same-pose return

Use Lean 4.36.0 and run `bash check.sh` here. No hypothesis of finite
support, periodicity or virgin territory is used. A `Ridge.Return`
records a nonempty segment of an actual ant trajectory ending at its
starting position **and heading**. A changed site is one whose initial
and final colors differ; intermediate visits alone do not count.

* `LangtonsAnt.Ridge.Return.exposed`: suppose all changes have height
  at least y, those at heights y or y+1 lie in columns a through b,
  (a,y) changed and b≥a+2. Then another change lies on the open bottom
  edge (a,b) at height y, or on [a,b) at height y+1. There need not
  be a change at (b,y). The test is on the two endpoint boards alone.
* `LangtonsAnt.Ridge.Return.thin`: if at most five sites changed, the
  differences are **exactly the four corners** of a rectangle of
  positive integer spans, at least one span equal to one. In
  particular, a return spanning an actual thick difference rectangle
  needs more than five changed sites.

These are necessary conditions, not existence or recurrence theorems.
In particular, `thin` does not by itself bound visits to a radius-four
ball about a fixed reference: two such visits can disagree at eight
sites.

## Argument

1. `RidgeTrace` repeats the finite position-and-port sequence
   periodically, with slots indexed modulo its length. Same-pose
   closure ensures the seam has the right predecessor. Colors
   alternate across that seam **only where the site was restored**.
   At a site whose port pair always has the same turn color,
   the original finite trajectory permits only one slot.
2. West and south are the negative ports. A southwest corner starts
   a four-step detour based at its diagonal neighbour. A restored
   wall with its outer port forbidden propagates a single left touch
   to a single right touch and two inward touches.
3. At an inner site with two west and two south touches, a southwest
   detour forces an actual southwest turn on one of the two incident
   visits. The next visit has opposite color. Numbering negative
   ports suitably, the two pairs of slots must have cyclic order
   (1,1), (1,0), (0,0), (0,1). In particular the side of departure
   matches the side of arrival on the next visit. This is a statement
   about order, not just about flow parity.
4. Only one of the two south touches can turn left along the lower
   wall. Following the other, possibly after the existing detour,
   transports the southwest detour one column to the right.
   At the opposite wall the same four-step construction would give
   a southeast detour, contradicting the required side match.
   `RidgeShift` uses a signed time increment to handle both arrival
   axes; the ordering and absence of intervening visits are checked.
5. Trace-hull domination and the earlier quadrant-change lemma
   transfer the endpoint assumptions to these local walls. Since
   the pose closes, the signed stripe residue has no head terms,
   even in the head's own row and column. Each occupied row and
   column has a partner. Five sites allow at most two such lines
   per axis, hence four corners. Applying the exposed-rim test
   gives the one-unit span.
