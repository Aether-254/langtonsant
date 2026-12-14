# An all-horizons logarithmic ratio for the range

For a time interval [u,u+n), let T count distinct sites queried in that
interval. Set m = ⌊log₂ n⌋, q = ⌊log₂ m⌋, t = ⌊log₂ q⌋, using 0 for
the logarithm of 0. For **every** board, interval and horizon,

    m q ≤ (205 + 24 t) T.

The statements are `LangtonsAnt.RangePower.ratio` and `window_ratio`
in `RangeRatio.lean`. The latter also permits replacing T by the
length of any proposed covering list. The proof is unconditional; it
gives no lower bound on net displacement. The constants are not claimed
to be optimal, and the earlier elementary estimate can be better at
moderate sizes.

## Proof

* The geometric hot path through positive-count sites cannot have T
  steps: its weights would give T+1 distinct sites. Thus each site has
  at most 8·3^T−8 visits, with the small T cases handled exactly to
  obtain m ≤ 4T.
* In the earlier two-scale bound set L = S. For S > 0, b ≤ 3S and
  16S ≤ 2^b, `log_budget` gives

      S m ≤ 32 S² 2^S + (5+24b) T.

* Take b = 5+t, S = max(0,q−2t−7). When b ≤ 3S, the first right-hand
  term is at most m because S ≤ 2^(t+1). Otherwise use m ≤ 4T.
  Both cases give

      m q ≤ (125+24t) T + (2t+8) m.

* Substituting m ≤ 4T first bounds m q by (157+32t) T. For t ≥ 7,
  (2t+8)(157+32t) ≤ 80·2^t ≤ 80q, so the remainder (2t+8)m costs at
  most 80T. For t ≤ 6 the same follows from m ≤ 4T.

## Replay

Supply an absolute colon-separated path containing compiled
`PowerRange` and its transitive dependencies under Lean 4.36.0.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Both modules are rebuilt in a fresh directory with warnings fatal.
The six public theorem reports must match `axioms.txt` exactly.
