# A worst-case observation bound

Import `RippleDeadline`, namespace `LangtonsAnt.Ripple`. This additive
file combines `RippleStop` and `BandEscape`. It is not a dependency of
the exact tests or of the convergence proof.

Let H be `RangePower.Root.Cone.Bands.horizon`. If two initial boards
with at most m and q black sites can both emit the same n+2 bits with
opposite keys, then

    n ≤ H(m+q),       4 floor(log₂ n) ≤ m + q + 25.

Indeed, the sum of the two adjusted invoices is exactly the number
of distinct query sites in the n-step interior. Each invoice fits
its respective initial budget. Apply the any-board coverage inequality
to this interior window, padding the covering list to m+q entries.

Therefore `budget_deadline` guarantees a sound key certificate after
H(2m)+3 raw bits if the initial support is bounded by m. The stronger
`decision_bound` also covers the logarithmic test and the estimator
which does not take m as input. This upper bound is not claimed sharp;
the optimal rule for each individual prefix is in `RippleStop`.

Lean 4.36.0: with both direct imports and all their dependencies built
in LEAN_PATH, run `bash check.sh --direct`.
