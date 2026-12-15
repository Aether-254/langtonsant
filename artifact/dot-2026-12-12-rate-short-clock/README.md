# Untagged record cycles: short periods and axis parity

Import `RecordMixed`; namespace `LangtonsAnt.FinitePassage.Span`.
Inputs are historical record bits, not read colors or first visits
to arbitrary sites. Results concern **any** eventual signal period
q with any starting time. Assume the initial ink is enclosed. A
physical translating period P, where supplied, need not be primitive
or start at the same time.

* `SignalCycle.minimum23`: every positive record period is at least
  23. This is a lower bound, not an existence claim at 23.
  The checked 21-step pause excludes 21; the separate per-axis
  charge excludes every positive even q below 42.
* `SignalCycle.even_price`: in every q-window for even q, each
  active axis has rise r satisfying 42r≤q and r≡q/2 (mod 2).
  In particular multiples of four must be at least 84 if positive.
  The proof works at a late repeated mark after the axis is wide
  enough to exclude an opposite-side visit in q steps. It transports
  the resulting count back to the specified start.
* `SignalCycle.odd_count`, `train`, `odd_speed`: each q-window
  for odd q has an odd record count. For q<63 it has exactly one:
  successive marks are q ticks apart and the axis alternates.
  Any translating witness then has P=2q|x|=2q|y|.
* `SignalCycle.oblique`: when both drift components are nonzero
  and unequal in absolute value, q≥126. Below 168 the only option
  is a 3:1 ratio, up to exchange and signs, with q≡2 (mod 4).
* `SignalCycle.mixed`: for drift magnitudes k(x,y), with positive
  coprime x,y of opposite parity, every positive signal period
  obeys 2P∣qk, q≡0 (mod 4), 84x≤q and 84y≤q. Thus for k=2,
  `mixed_record_period` gives the exact equivalence
  (∃u, SignalCycle ... u q) ↔ P∣q, including q=0.

Run `./check.sh` with absolute Lean search directories including
`RibbonStride` and `PulseVerified` and their dependencies. The
modules are rebuilt in a fresh directory and their axiom reports
compared. There is no new numerical search in this packet.
