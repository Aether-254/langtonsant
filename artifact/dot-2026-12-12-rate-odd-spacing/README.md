# A finite test for odd record spacings

Import `OddTwentyThree` (and `OddLink` for split certificates), namespace
`LangtonsAnt.FinitePassage.Pulse`. These are **conditional** reductions.
They do not assert the numerical predicates or attainability of the
resulting lower bounds.

* `View.Gaps t q m` means m consecutive gaps of exact length q, hence m+1
  marked departures t, t+q, ..., t+m·q and no intervening records. A
  mark is an expansion of the historical rectangle relative to the
  specified initial enclosure. This is not a first-visit or read-color
  constraint. The enclosure must contain the initial ink.
* For odd q≤119, `Odd.Certified q` suffices to forbid six such gaps
  when both historical spans are already at least q. Without any initial
  width condition, it forbids 2q+6 gaps. Each additional pair pays for
  one missing unit on each axis (`Certified.finite_exclusion`).
* Up to quarter-turns and discarding at most one initial gap, six marks
  prescribe alternating east and south peaks. The physical state just
  after the first east mark has a white corner; all sites in the other
  quadrant may be adversarial. A five-gap path must pass the packed
  reachability checks, with a starting height lag of the same parity as
  floor(q/2). Traces at the terminal arrival are tested without reading
  the terminal cell. Rejection of every path suffices, but a surviving
  path need not have a realizable past.
* For 23, `Odd.Six` is exactly the conjunction of `Odd.launch 23 lag=true`
  for lag 1,3,5,7,9,11 (see `six_iff`); the remaining countdown is 115.
  Assuming that conjunction, `Six.no_train` forbids 52 gaps (53 marks
  in 1197 consecutive departures including the endpoints), and
  `Six.period_lower` gives q≥25 for all positive eventual **record**
  periods. Odd periods below 63 force one mark per period by the prior
  axis bounds; no assumption of a translating trajectory is needed.

Run `./check.sh` with absolute Lean search directories containing
`RecordShortClock`, `PulseVerified` (including `PulseLink`) and their
dependencies. Only the symbolic modules are rebuilt and audited here.
