# Exactly two more bits with a known historical rectangle

Import `RibbonCardinal` (namespace
`LangtonsAnt.FinitePassage.Span.Ribbon`). Run
`./check.sh <absolute-search-path>` with `RibbonPredict` and dependencies
already built. The physical upper bounds and drift classification take
`Plans`; use `plans_verified` from `RibbonCompactVerified`. The lower
bound for headings does not need those finite computations.

## Inputs and clocks

Fix an initial board whose black sites all lie in [a,b] × [c,d].
The signed historical rectangle takes the four maxima of x, −x, y, −y
over the initial envelope and head positions through the specified time.
These are history fronts, **not** the current black bounding box.

* For a positive 96-probe test at t with `Broad` (t≥4 and both historical
  spans at t≥37), the portal time T=t+417. Last departure sampled: t+451.
* For a positive 168-probe test at t, T=t+2291; there is no extra guard.
  Last departure sampled: t+2325.

Keep the whole historical rectangle at T and the two-bit stamp
(west + 2·north + 3·south) mod 4 at T−1. This uses signed fronts.
Exactly one front grows at the marked step, so the change of stamp
identifies the heading q (east 0, west 1, north 2, south 3).
The q front is the head's projection. The left front is five units
ahead of the head's left projection. Thus `Survey.recover` reconstructs
the same beacon as two scalar observations and a heading.
`Probe.compact_survey` and `Probe.bare_survey` yield `Forecasts` from T
including every pose, color read, write, future visit and board delta.
No unknown initial ink off that path is inferred.

## Matching lower bound

`four_headings K` gives a common arbitrarily late test origin t≥K and
four physical witnesses. Their initial boards are entirely white, the
initial head is inside each envelope, and they agree on the *entire*
untagged record function (including every probe of both positive tests).
The compact test starts at t+1874 so both tests share T=t+2291. They
also agree on the absolute square historical rectangle at T. Their head
directions at T are all different. The proof pads only inactive sides of
the certified blank orbit and applies integer translated quarter turns
about that terminal square. Neither a tight initial envelope nor a
common initial head position is required.

`Survey.heading_cost`, `Survey.forecast_count` and `Survey.drift_count`
give the corresponding lower bound or exact count. Even granting the
decoder the absolute start time, absolute frame at T **and the whole
infinite untagged record word**, an extra tag must have ≥4 possible
values, even if arbitrarily late successes alone matter. This holds
for either test, even to recover only the 104-step displacement on
some later tail. No computability restrictions are placed on the tag
selection or decoder. The initial envelope, initial pose and other
history channels are **not** free inputs. This is not a lower bound
when extra side information is given, nor an assertion that every
orbit hits a panel.
