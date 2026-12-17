# Fixed-window pace versus a common cutoff

Import `SignTracePace`, namespace
`LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Pace`.
With Lean 4.36.0 run `bash check.sh "$LEAN_PATH"` supplying compiled
absolute paths for `SignTracePrice` and dependencies. All three modules
are rebuilt and the audit compared. Verify via `sha256sum -c SHA256SUMS.txt`.

The price is the exact shortest retained length from any start in
[a,b] to endpoint t, using observed directed edges in order. For a
fixed W consider the inequality

    t−b ≤ (W+1) · Price.bill s a b t + W.

Assume Stable P with P>0. Then **one W** works as follows:

* `Firm s W`: for each **fixed** horizon n there is a cutoff R(n)
  after which this holds for all R(n)≤a≤b≤t≤a+n. The ceiling on
  dropped loops is used once per omitted interval, of which there
  are at most the retained length plus one.
* In every actual read limit z all visits to the same point have
  gap ≤W. Thus this inequality holds from zero, simultaneously for
  all horizons, and each limit has a Route.Burst. No assumption of
  finite supply in the limits is needed.
* If the source has finite active supply (finite board suffices),
  `common` proves **Steady s W iff the source eventually translates
  by P**. Here Steady requires one R for all horizons. In fact,
  `steady_iff` equates this to a uniform late ceiling W on return
  gaps. When translation by P fails, for any proposed W and B,
  `negative` exhibits a split with a≥B, t−a>B, b=a, zero bill and
  strict failure of the inequality.

If in addition every actual limit has infinite active supply,
`escape` gives the stronger order-of-limits contrast: for every
fixed earliest a the inequality fails for **all** sufficiently long
continuations b→t (uniform in b≥a), even though for every fixed n it
holds on all sufficiently late spans t−a≤n. No common R or uniform
rate of divergence is inferred in that case. No source-independent
numerical value for W is asserted.
