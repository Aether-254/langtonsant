# Wharf: four distinct crossed edges at a fresh cut

Import `BasinWharfReport`, namespace `LangtonsAnt.Basin.Wharf`.
The only direct external import is `BasinChannelCut`. No table,
numerical barrier, future-motion, starting-heading or finite-support
assumption is used.

## Edge theorem

Let the head start strictly west of X. Stop at the first arrival
at X+3, time N. Only require that each site queried before N in
columns X, X+1, X+2 was white **initially**. Then `first_four` gives
four strictly ordered integer ordinates a<b<c<d at which the
horizontal edge between columns X−1 and X was actually crossed.
For each ordinate, `Cross` requires adjacent poses i and i+1,
both strictly before N, in a specified orientation. Neither
co-occupancy of endpoints at unrelated times nor a crossing
count of exactly one is asserted as an equivalent condition.
Multiple crossings of the same edge are allowed.

`four` also applies to any target position at or east of X+3,
using `Clear s N X` on the same three columns through time N−1.
`form` needs only `Fresh`: relative to the first entry height Y,
the queried part of column X, levels Y through Y+3 of X+1, and
levels Y+1, Y+2 of X+2. All these color requirements are on the
initial board, not a ban on repeated queries.

The first eastward crossing occurs at Y. A white two-step turn
forces a westward crossing at Y−1. If the next eastward entry is
different, heading parity separates its height from Y by at least
two; that new launch also forces the paired western exit. Otherwise
a six-step repeated-height trace exits west at Y+1. The next
eastward entry either supplies a new height or again has height Y,
in which case an eighteen-step trace exits west at Y+3. Between
launches the western trajectory is unrestricted. `Form.one_east`
therefore gives crossed span at least four if there is just one
eastward crossing height, even though the general `Four.reach`
only concludes span at least three. No optimality is claimed.

## Local slope cost

For either signed ordinate y (physical coordinate y or −y),
`previous` says that if column X has vertical diameter ≤9 up to
time N−1 and signed y is queried there before N, then X−1 has a
query at some signed z≤y+6 before N. This is a spatial predecessor,
not necessarily an earlier query than y. If the orbit is
`Cape.Tight`, `tight` allows the y-query at any time, including
after N, and still returns the western query strictly before N.
`Reach.previous` and `Reach.all_times` use general diameter w and
edge span D to give z+D≤y+w. `adjacent` yields |y−z|+3≤2w for
arbitrary queried heights of the two columns when both have
diameter ≤w before N.

Run `bash check.sh` from this directory, or `bash check.sh --direct`
with matching Lean and the prerequisite oleans on LEAN_PATH. The
script verifies the source manifest, builds the six modules in order
with warnings fatal, and checks all printed theorem dependencies.
