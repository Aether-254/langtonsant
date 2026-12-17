# Raw observer prices on a standard highway

Import `CostStandard` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost`). Replay
with `bash check.sh PATH` supplying **CostQuiet**, **FocusPair** and
dependencies. No new numerical reductions.

Fix any trajectory already known to have a standard highway from some
time, any baseline z and a target from the 313-word periodic catalogue.
The sharp raw L¹ price per 104 target bits is:

| Target | Count | Price |
| :-- | --: | --: |
| Full rotations | 104 | 0 |
| Even-slice rotations | 104 | 2 |
| Odd-slice rotations | 104 | 2 |
| All zero | 1 | 4 |

`fee_family`, `silent_fee` establish these entries symbolically.
For price r:

* `standard_lower` supplies one U such that k·r ≤ gap(p,z)+U whenever
  p matches the first 104k bits at t. Both t and p range independently
  and p need not contain z.
* `standard_price` obtains, after any requested lateness, one t valid
  for all k. For each k it realizes the match by enlarging z to p with
  gap(p,z) exactly k·r+gap(fronts(z,t),z). The observer may depend on k.
* `standard_rate` gives exact integer slope thresholds with additive
  constants, both for unrestricted prices and the stronger fixed-start
  enlargement variant.

The price compares supplied initial thresholds, not board edits or
time spent waiting. The statements concern slopes with intercepts,
not the minimum price for a given short window.
