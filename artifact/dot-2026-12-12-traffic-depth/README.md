# Strict east-count nesting and adjacent launch budgets

`TrafficDepth.lean` imports `PeriodicTerminal`; `TrafficGap.lean` also
imports `FlightBudget`. These are ordinary proofs, with no roster or
numerical computation. Everything below is for arbitrary period
`P>0`, drift `v=(m,n)` with `m>0`, and an arbitrary translating tail
`HighwayFrom s T P v`. No horizontal or transverse width is assumed.

Choose a cut X strictly beyond all positions through time T+P
(`Beyond s T P X`). Write C(t,X) for the number of east entries
through the cut by time t; subtraction on natural times or counts
truncates at zero.

* `east_count_iteration`: C(t,X+j m) = C(t−jP,X).
* `east_count_strict_by_drift` and `east_count_at_depth`: if x(t)<X+m,
  C(t,X+j m) ≤ C(t,X)−j. In particular the ray has strictly decreasing
  counts until it reaches zero. The key observation is that a previous
  visit on or beyond X can be shifted into the last P steps. Those
  steps started west of X, hence contain at least one new launch.
* `east_entry_recency` and `visit_recency`: with k=C(t,X) and x(t)<X+m,
  at least min(j,k) launches lie in the last j periods. No visit on or
  beyond X occurred through time t−kP. `prefix_depth_cap` bounds every
  position so far by x<X+k m; `ray_mass_bound` bounds the total east
  traffic at X,X+m,... over any finite number of these cuts by k(k+1)/2.
* `launch_period_count` and `launch_period_peak`: if e is the edge
  index of the k-th east launch, the bound x<X+k m holds up to, but
  not including, state time e+1+P. `launch_period_ink` includes even
  that state time for the board: initially white cells with x≥X+k m
  have stayed white.
* `AdjacentEast.window`: consecutive launches through X have time
  gap d and signed ordinate difference z satisfying
  4≤d, d≡0 mod 4, d+2m≤P, 2|z|≤d and 2|n−z|≤P−d.
  `AdjacentEast.peak` gives 4(x−X)+4≤d for every intermediate state
  from the first launch through the edge time of the second.
* `returning_peak_budget` and `earlier_launch_peak`: an excursion
  returning before its translated copy satisfies 4(x−X)+4+2m≤P.
  These last two bounds need only the specified launch to lie in the
  periodic tail, not the clear-prefix assumption.

All names above are in `LangtonsAnt.FreshPieces`. To reproduce with Lean
4.36.0, run `bash check.sh "$DEPS"` with the precompiled dependencies in
the colon-separated search path DEPS. The outputs are compared to the
attached axiom logs.
