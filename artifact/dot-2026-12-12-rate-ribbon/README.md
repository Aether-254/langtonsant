# Reducing the pulse converse to eight physical arcs

Import `RibbonEight`; namespace `LangtonsAnt.FinitePassage.Span.Ribbon`.
Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"`, with an absolute
search path containing `EntryThirtyOne`, `ReadWindows` and dependencies.

This packet is analytic. It **does not prove** the remaining assertion
`Ribbon.Eight`, nor use numerical tables as premises disguised as axioms.

* `Link` records consecutive first arrivals on one axis and fixes their
  common outward heading. The untouched half-plane is white at all
  earlier times, not just at the first record. `windows` obtains both
  pairs including the long gaps 90 and 94 from the untagged record
  signal, since by aligned block 24 both spans are at least 48.
* A first arrival at phase 95 starts the 14-gap pair (A); 47 ticks later
  phase 38 starts the 10-gap pair (B). Another 57 ticks complete a block.
  In a chart with these outward unit axes, the coordinates are deficits
  u=X−along d p and v=Y−along e p. Each arc starts at (1,D) and ends at
  (E,−1). A starts with D odd in 1…17; B with D even in 0…16. At a change
  of axes the new coordinates are (v+2,u), with opposite handedness.
  The chart uses rotations, not reflections, to measure transverse motion.
* `track` obtains the infinite stream of such constrained physical arcs
  from `PulseFrom` plus the initial ink enclosure. It does not presuppose
  a translating orbit or its direction.
* `Eight` asks only that eight arcs starting on A force the next 104
  reads to match standard phase 95. The hypothesis is reapplied at every
  late block. Conditional on this assertion, `standard` gives the aligned
  standard start U+104·29, and `iff_standard` gives the equivalence.
