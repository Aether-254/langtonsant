# Exact physical and cyclic reconstruction

The entry points are `FoldReference.lean`, `FoldTransfer.lean` and
`FoldCycle.lean`. Use Lean 4.36.0; pass `bash check.sh "$LEAN_PATH"`
an absolute module search path containing the already built
`FoldExact.olean` and its transitive dependencies. The check compiles
these five local modules in a fresh directory, treats warnings as
errors, and compares the printed axiom reports.

## Physical source

For the exact chronological left-entry list at a far cut, the computed
seed agrees at the **last actual launch** on the entire eastern
half-plane after translation. `FreshPieces.Fold.Panel.reference` uses
initial whiteness on that half-plane, not just on the panel. It does
not assume success of the FIFO test. A returning excursion ends before
the P-step timeout, and western moves before the next launch cannot
alter the eastern board.

For finite-support `HighwayFrom s T P v` with positive first drift
coordinate, `HighwayFrom.fold_reference` gives, at an arbitrarily late
time t, one accepted input and a fixed spatial translation such that
the seed and the original trajectory from t agree forever in poses,
reads, and the eastern board. There is no claim of global board
equality or of reconstruction of the western history.

In namespace `LangtonsAnt.FreshPieces.Fold`,
`standard_iff_seeds` and `nonstandard_iff_seed` reduce fixed-drift
standardness and the existence of nonstandard tails to the accepted
seed family. In particular this is a reduction, not an assertion that
the classification holds.

## Cyclic words

* `ConsistentWord.fold_cyclic` covers every consistent word up to a
  cyclic phase by a seed after rotating its drift to have positive
  first coordinate.
* `consistentWord_iff_fold` gives the finite Boolean version for a
  specified candidate word. It compares only the first P letters.
* `FreshPieces.Fold.possible_iff_word` equates the existence
  criterion at displacement v with a consistent word of displacement
  `rotatePoint .west v`: a seed faces east, whereas abstract words
  start facing north.

No numerical classification, least-period assertion, or efficiency
claim is made.
