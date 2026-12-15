# Bounded observations from the eight-arc target

**Conditional on `Ribbon.Eight`.** The previous analytic modules left a
single finite trajectory target. This packet proves that the same
target suffices without assuming an *infinite* record train. It does
not itself discharge Eight.

The observations are the untagged `Span.record` departure bits, using
the four historical extrema enlarged by the chosen initial enclosure.
The initial enclosure must cover every black cell (`InkRectangle`).
No directions, turns or colors are recorded.

* Short test `Sample`: 521 bits starting at t. The true positions are
  exactly i mod 104 in {0,14,47,57}, for 0≤i≤520. Require t≥4 and
  `ReadyAt`: at the start the historical extent on the first arrival
  axis is ≥44 and on the other axis ≥46 (extent = max−min).
  Under Eight this forces physical translation of period 104 from
  t+417, and the standard word from t+426 with the same diagonal drift.
* Longer test `LongSample`: 2,866 bits starting at t, matching the
  standard record train at phase 37, hence true precisely at offsets
  0,10,57,71 modulo 104. No age, size or orientation guard is needed.
  The first 2,345 ticks supply 23 pairs on one axis and 22 on the
  other, sufficient for the short test. The standard phase starts
  at t+2,771. This is a sufficient length, not a minimality claim.

The public `sample_iff` and `long_iff` make existence of either test
equivalent (under Eight and an ink enclosure) to having a standard
diagonal tail. They do not bound the wait for a positive occurrence.
`standard27` puts the aligned standard start at U+27·104 if an
infinite train starts at phase zero at U.

Run `./check.sh <lean-path>` with `RibbonEightySeven`, `RibbonMemo`
and their prerequisites precompiled. No trajectory search is used.
