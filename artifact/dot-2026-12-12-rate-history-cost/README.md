# Exact raw threshold prices of periodic limit words

Import `CostQuiet` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Cost`). Replay
with `bash check.sh PATH` supplying **WheelLanguage** and dependencies.
All arguments are symbolic.

Assume a translating trajectory of positive period P and drift v.
Fix any baseline z and any ordered periodic limit word w of this
trajectory (`Wheel.Member`). Let D = |v.x|+|v.y|, and m be the number
of ones among the first P bits of w. The physical P is a period of w;
it need not be primitive. `marks_bound` gives m ≤ D.

For a match of w on kP consecutive departures starting at t under p,
the price is `gap p z`, the L¹ distance of the four **raw** supplied
thresholds, not that of the running or clipped fronts.

* `lower`: one constant U, independent of k, t and p, gives
  kD ≤ gap(p,z) + km + U. The start and observer may vary arbitrarily;
  the observer need not contain z or even the ink.
* `upper`, `exact_price`: for any requested lateness A there is a
  **single** t ≥ A such that for each k an observer p enlarging z
  matches the kP prefix at t and has exactly
  gap(p,z) = k(D−m) + gap(fronts(z,t),z).
  The stronger panel statement measures the missing mass with zero
  intercept from the starting historical fronts. The upper witnesses
  are legitimate whenever z is.
* `sharp` and `sharp_outer`: a budget k·r + K works for some K at every
  k exactly for r ≥ D−m. Both arbitrary matching and the stronger
  enlarged, fixed-start variant have this same sharp integer slope.
  This is not an exact finite optimum over all possible starts.
* `full_mass`: m = D iff w has a real infinite suffix on one observer.
  Indeed then every clipped witness in the construction has zero gap
  from the same historical fronts, hence never needs to change.

**No translation assumed.** For finite initial support and an arbitrary
positive-period target, `Affordable` permits the start and observer
to change with prefix length while keeping the price bounded.
`fixed_iff` says this is equivalent to finding every prefix under the
unchanged baseline, at arbitrarily late starts. `affordable_iff` says
this happens exactly for genuine periodic suffixes or for the all-zero
target on a nontranslating trajectory. Thus the all-zero case, which is
always a limit without budget, detects nontranslation when the budget
is bounded (`zero_iff`). No finite decision for these quantified
properties is asserted.
