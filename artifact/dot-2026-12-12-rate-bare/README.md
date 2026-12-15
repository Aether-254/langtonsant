# Compact probes including the terminal trichotomy

Import `RibbonRawBare`. Run `./check.sh "$SEARCH_PATH"` using absolute
paths containing `RibbonRawPlan` and its transitive imports. This builds
nine modules in a fresh directory and compares their strict Lean 4.36.0
axiom logs. The namespace below is
`LangtonsAnt.FinitePassage.Span.Ribbon`.

## What the two tests check

* `Probe.checkEnd` asks 96 fixed positions (17 positive). Its last
  departure is t+451. With an initial ink enclosure and `Broad`
  (t≥4 and both historical spans at least 37), the test matches
  `EndPanel` exactly by `Probe.recover_broad`. No numerical roster
  is needed for this equivalence.
* `Probe.bare` asks 168 positions. Its lead-in asks only 72 prescribed
  positive bits over 18 cycles. These imply the two span inequalities
  at t+1874; the first two moves ensure a unit of span on each axis.
  The compact test starts at t+1874. The last departure is t+2325,
  so all 168 probes use the first 2326 ticks. No time or span guard
  is needed beyond the initial ink enclosure.

Under the separate finite `Plans` hypothesis from RibbonRawPlan,
`Probe.compact_sound` gives a translating pose from t+417, the
standard read phase from t+426, and exact continuation of all marks
from t+47. `Probe.bare_sound` shifts these times by 1874. In each case
existence of an accepted window is equivalent to eventual standardness
(with the stated guard where relevant). The files here do not prove
Plans, claim query minimality, or classify rejected windows.

## Why a span of 37 suffices

The short (≤74) hop rules follow from the local pair test. Inside
the observed, parity-trimmed panel every longer hop must contain a
required short pair on the other axis and its four-move coast. These
move longitudinally by at most one in total; the other moves spend
at most 38 longitudinal steps. The earlier positive mark has already
raised the span to at least 38 **before** the first endpoint; the
endpoint itself raises it again. Thus switching extremes at the
second endpoint would cost at least 40 longitudinal steps, exceeding
the 39-step allowance. This argument applies to the trimmed panel
with the prescribed probes, not an arbitrary word at span 37.

On a successful terminal path the transverse front at t+417 is five
units away. The normalized standard word reaches level six for the
first time on its 47th step. The opposite front stays out of range.
Consequently the departure at t+463, though **not queried**, is
recovered along with the intervening odd-parity bits. This anchors
the second axis for synchronization with the later translated tail.
