# 100- and 192-query sufficient physical triggers

Entry `import RibbonHundred`, namespace `LangtonsAnt.FinitePassage.Span.Ribbon`.
Use Lean 4.36.0 and run `./check.sh "$paths"` with absolute search
paths including `RibbonScreen` and its dependencies.

The target word has ones at offsets 0, 14, 47 and 57 modulo 104.
Instead of equality at **all** offsets below 464, `Stagger` requires
equality only on the working portions of the two time parities:

* even offsets 0 through 440;
* odd offsets 47 through 463.

The local three-gap grammar is preserved by this trim. Under an
initial ink enclosure, t ≥ 4, and both historical spans ≥ 47,
`Probe.stagger` shows that the Boolean `Probe.scan` with 100 fixed
queries is equivalent to this staggered match. This part does not
require the route certificate. There are 19 positive probes and 81
negative ones. It is **not** a full-panel decoder and does not
contradict the 112-query lower bound for that different target.

Conditional on `Routes`, `Probe.scan_sound` gives a translating tail
from t+417 and standard reads from t+426. The even axis is anchored
at offset 416, the odd one at 463, so the record word agrees for
every offset ≥ 47. No assertion is made for the unprobed odd ticks
before 47.

Adding the same 92 positive probes as in `RibbonScreen` yields
`Probe.plain`, 192 fixed queries in a 2858-tick interval, with
only an initial ink enclosure required. Given `Routes`, a hit gives
translation from t+2811 and standard reads from t+2820. The two
existential hit criteria are `scan_iff_standard` (with its guards)
and `plain_iff_standard`. No optimality of these physical query counts
or uniform waiting time for a hit is asserted.
