# Live forecasts after the panel, using the current rectangle

Import `RibbonOnline` (namespace
`LangtonsAnt.FinitePassage.Span.Ribbon`). Run
`./check.sh <absolute-search-path>` with `RibbonCardinal` and
dependencies built. Physical upper bounds and the matching iff take
`Plans`, proved as `plans_verified` by `RibbonCompactVerified`.

## Observation model

* All initial black sites lie in the declared rectangle. Observe historical
  signed fronts (maxima of x, −x, y, −y over the initial envelope and all
  positions through the current instant), not the live black bounding box.
* `Survey.accepts true`: a positive 96-probe test based at t with
  t≥4 and both historical spans at t≥37. Put T=t+417.
* `Survey.accepts false`: a positive 168-probe test based at t; no
  breadth/start guard. Put T=t+2291.
* In either case the last queried departure is T+34, available on arrival
  at **T+35**. The first causal observation is T+35, not the retrospective
  portal T. The theorem does not assert every orbit reaches a hit.

Maintain `Survey.cache` while observing the test and thereafter: when
a departure creates a record, save the departing historical rectangle's
two-bit stamp (west + 2·north + 3·south) mod 4. Otherwise leave it alone.
The stored stamp thus describes the frame just **before** the most recent
growth. This is a transition consuming a departure frame and its outgoing
record bit, not a promise that one can reconstruct old stamps after the
fact. Start the phase at 35 upon acceptance and tick it modulo 104.
Neither the test recognition state nor the frame itself is charged here.

At N≥T+35 give `Survey.online` only the **current** frame, phase
r=(N−T) mod 104, and that two-bit saved value. No head, old full
frame, absolute time, or additional record bits are decoder inputs.
At r=14,47,57 the frame has just grown in the forward, left, left
directions; r=0 starts a new aligned period. A complete cycle is
discarded by realignment, not guessed from the latest local colors.

`Survey.stream` recovers `Forecasts` from the most recent aligned
portal N−r. In particular `Survey.present` gives the pose and read color
at N+j for every j≥0 by evaluating the beacon at r+j. This includes
the current pose. The same offset convention applies to the future
visits, toggles, and on-trajectory ink in `Forecasts`.

## Sharpness with phase free

For every fixed causal delay n≥35, either test and arbitrary lower
cutoff on test origins, `Survey.pose_count` proves that with a free
current frame and phase an extra k-valued tag suffices for all present
and future poses iff k≥4. The encoder can choose any tag; the lower
bound already follows from the present heading. The upper algorithm
above works at all delays without being told n.

`delayed_headings` realizes a common test origin, untagged record function
on ℕ and absolute square, for every delay through an arbitrary finite L
and every heading. These are different physical witnesses, all with
empty initial boards and enclosed starting heads. The current instant
is the same for all four witnesses at each **fixed** delay. The initial
envelope and starting head are not observer inputs. No bound is claimed
here for the storage needed to recognize a panel or to retain the phase.
