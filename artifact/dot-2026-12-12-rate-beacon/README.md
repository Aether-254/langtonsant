# Absolute forecasts from two scalar readings and one heading

Import `RibbonPredict`. The API is in
`LangtonsAnt.FinitePassage.Span.Ribbon`. All physical results take
`Plans`, proved separately as `plans_verified` in
`RibbonCompactVerified`; no enumeration is needed to replay these files.

Fix any initial board with every black site in [a,b] × [c,d].
The sampled bits are the untagged historical record of that enclosure,
not local visited-site or color observations.

* `Probe.compact_predict`: a positive 96-probe test at t (last
  departure t+451); requires t≥4 and both historical spans at t ≥37.
  Set u=t.
* `Probe.bare_predict`: a positive 168-probe test at t (last departure
  t+2325). No breadth or start-time assumption. Set u=t+1874.

The extra observation `observe s u` is q, the travel heading at u+1;
F, the position at u+1 projected along q; and L, the position at u+48
projected along the left turn from q. At T=u+417 the absolute position
has projections (F+8,L+2) on these axes, with heading q.
`Forecasts` specifies a diagonal 104-translation from T and the aligned
standard read phase from T+9. It gives the following predictions for
every n≥0, including the portion of the panel after T:

* `Beacon.forecast n`: absolute position and heading at T+n using at most
  103 explicit turns, independently of n. The input color is
  `certifiedColor (95+n)`; the written color at that site is its complement.
* `Beacon.times p`: every visit to p from T, as offsets, by residue
  rather than chronological order. There are at most 104 distinct
  candidates; membership checks both absolute coordinates.
* `Beacon.oddVisits p n`: parity of toggles at p before n.
  `Beacon.ink p n` is the exact board color at T+n if p is queried at
  any offset from T (even if not yet queried by T+n), and none otherwise.
  The initial color of an off-path site is not reconstructed.

No assertion that a given orbit hits either panel. Run `./check.sh
<absolute-search-path>` with `RibbonRawBare` and transitive imports built.
All axiom logs must match. Lean 4.36.0.
