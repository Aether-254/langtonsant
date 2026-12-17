# Uniform density descent, including long finite transients

All thresholds in `LangtonsAnt.Bilateral.Active.Uniform` are
chosen **before** the initial board, head, starting time, window
length and sample. Boards may be infinite. Use the active-site
convention of ActiveWindow, including the current head when black.

## Exact existence criterion

`exact_criterion k` gives an equivalence:

* For each natural H there exists N such that on every orbit and
  every interval [b,b+n) of length n≥N, every duplicate-free sample
  of z times with at most k active sites satisfies H·z≤n.
* No finite north-facing, origin-centered, initially all-used board
  with ≤k black sites translates from time zero with positive period
  and nonzero drift.

Even under just that second premise, `before` gives the same global
uniform bound for cap k+1 when counting only **pre-onset** hits.
Here pre-onset means the suffix starting at the hit itself does
not already translate. It includes all times on a nontranslating
trajectory, and may also include a long initial transient of one
which later translates. It is not a condition of nonstandardness.

## Quantitative form

If every sufficiently long interval on every orbit meets
H D z ≤ (H B + 1)n for each prescribed H at cap k, then
`inherit_rate` gives this same family of inequalities uniformly
at cap k+1 before onset. Fix one block length L from the lower
rate, round down its admissible hit count and use the finite
roster of ActiveWindow. First bound the weighted excess by a
constant independent of the orbit. Applying that result at 2H
absorbs the constant into the spare unit of slope. No uniform
numerical window length or endpoint additive bound is claimed.

In particular `two` bounds the uniform pre-onset cap-two rate by
1/(T+1), subject only to `Cadence.Test T`. If k<11 and every finite
failure of eventual standardness has at least k+1 active sites,
`floor` yields vanishing uniform pre-onset density for cap k+1.
Neither the general floor premise nor standardness of an arbitrary
translator is asserted.

Use Lean 4.36.0 with `bash check.sh "$LEAN_PATH"` and compiled
`ActiveWindow` and its dependencies. Both modules are rebuilt and
all 17 theorem axiom reports compared exactly.
