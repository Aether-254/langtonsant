# Two exact discovery families for each black count

Import `SnowRail`, namespace `LangtonsAnt.Oblique.Clock.Snow.Rail`.
V(n) counts unique sites queried in [0,n), W(n) those initially
white. Both starts place the head at (0,0) on a white cell.

* `even`: for a north-facing ant with k marks at (−2j−2,0),
  0≤j<k, at n=8k+8 the pose is (−2k,0) facing south and
  (V(n),W(n))=(6k+7,5k+7). This includes k=0.
* `odd`: for a west-facing ant with k marks at (−2j−1,0),
  0≤j<k and k≥1, at n=8k+3 the pose is (1−2k,0) facing south
  and (V(n),W(n))=(6k+4,5k+4). This includes k=1.

Both lists are duplicate-free, so these are exact black counts.
Neither family claims the indicated behavior forever from one
finite initial board.

## Shared induction

`Ready s n x` includes the pose (x,0) facing south, a half-open
constraint on the previously queried sites, and a four-bit
return cue. Under the displayed six fresh-site color conditions
`eight` produces `Ready s (n+8) (x−2)` and exactly six more
distinct queries. The first two reads revisit old sites. This
primitive applies to arbitrary backgrounds satisfying the
hypotheses. Only the openings at 8 and 11 are literal reductions;
`Ready.transfer` and `propagate` handle arbitrary k.

Run `bash check.sh` for manifest verification and Lean 4.36.0
replay with axiom audit.
