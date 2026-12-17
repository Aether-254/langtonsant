# Strict increase and additive endpoints for positive active rates

Work in `LangtonsAnt.Bilateral.Active.Growth`. A low phase at
cap k has at most k currently black sites queried at some
nonnegative lag. The optimal rates refer to arbitrary sources,
intervals and duplicate-free samples, as in ActiveOptimum.

## Raising the cap on the exact same period

Suppose the starting state meets cap k and translates with
positive period P from zero. Take any z distinct low indices in
[0,P). For every h≥0, `grow` extends that sample on this very
state and period to **min(P,z+2h)** low indices at cap k+h.
The fundamental period need not be known.

At each step only the departing site's active status can change.
Hence both the successor and predecessor of a low phase can cost
at most one extra mark. Insert the earliest and latest missing
indices. An omitted zero is already low, and the phase just
beyond [0,P) has the low status of zero. This covers both
endpoints. With a full sample add nothing; with a single hole
insert it only once. With at least two holes the extremes are
distinct. The original source, drift, period and sampled indices
are retained, with no assumption on unqueried sites.

## Consequences for optimal prices

Given a positive optimum z/P represented by an attaining sample,
`quantitative` gives an optimum at cap k+h at least
min(P,z+2h)/P. The denominator here is the witnessing period,
not necessarily the reduced denominator. In particular:

* `rise` and `jump`: every intermediate rate strictly exceeds
  the preceding optimum and is strictly below the next one.
  Consecutive rates can tie only at zero or one.
* `endpoint`: every positive optimum z/P admits a **uniform**
  bound P·x≤z·n+C for cap-k samples of size x in [b,b+n).
  The strict-jump argument in ActiveOptimum pays the uniform
  remainder; at saturation the sample size itself suffices.
* `finite_price`: at any cap with positive optimum, a candidate
  rational upper rate works uniformly with an additive constant
  exactly when it is at least the optimum.

No analogous additive conclusion is drawn here at a zero optimum.
No computation of the optimal rates or witnesses is claimed.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveOptimum` and its dependencies. Both modules are rebuilt
and all 20 theorem axiom reports compared exactly.
