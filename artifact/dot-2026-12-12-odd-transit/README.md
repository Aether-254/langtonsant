# Four visits on interior odd layers

In a consistent cyclic word with zero drift in the diagonal layer
coordinate, every strictly interior odd layer is visited at least
four times per period. A passage each way through it gives two
distinct black reads. Each has a distinct white predecessor on
its translation class's cyclic visit order, so the argument
does not assume those earlier visits occurred in the same
representative physical period.

For the balanced two-lane model, the adjacent cuts around an
even depth strictly between the walls have total traffic at
least four. `WideWord.cross_four` gives the exact local bound,
`mass_pair_gap` accumulates it between odd depths, and
`mass_gap_sharp` allows arbitrary endpoints. The word-level
lemma, `OddTransit.four`, does not cap the period.

Replay with Lean 4.36.0 and `bash check.sh "$prior_olean_paths"`.
The direct external dependencies are `TwoCellDiagonalExtremal`
and `WideMass` with their transitive dependencies.
