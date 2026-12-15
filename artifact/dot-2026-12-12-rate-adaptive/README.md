# The abstract decoder needs exactly 112 binary queries

Import `RibbonAdaptive`. Namespace `LangtonsAnt.FinitePassage.Span.Ribbon.Probe`.
Run `./check.sh "$paths"` with Lean 4.36.0 and absolute search paths
containing `RibbonWatch` and its dependencies. The script compares all
axiom reports from a fresh temporary directory.

`Tree.optimal n` says that a deterministic binary decision tree can
test equality to the standard 464-tick panel, on words satisfying
`Grammar`, with worst-case query budget n iff n ≥ 112. Queries may
be adaptive, repeated, or made outside the panel. There is **no**
claim that 112 queries are necessary for actual Langton trajectories,
or for testing eventual behavior without reproducing the panel.

Upper bound: test the previously defined fixed list of 112 positions.
Lower bound: use one concrete accepted finite bit stream. There are
112 failing streams, obtained by toggling disjoint masks of one or
two bits. The exact masks, all 112 local grammar checks, and disjointness
of all 192 toggled positions are proved with kernel reduction. An
acceptance path must hit each of the 112 masks. Non-membership in any
of these masks changes neither queried bit nor subsequent choices.

The lower-bound examples are abstract bit streams only; no physical
realizability claim or numerical `Routes` assumption is involved.
