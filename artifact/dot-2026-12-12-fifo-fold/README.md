# FIFO fold for translating highways

The main entry point is `FoldNecessary.lean`. Use Lean 4.36.0; pass
`bash check.sh "$LEAN_PATH"` an absolute module search path containing
the already built `TrafficDepth.olean` and its transitive dependencies.
The check compiles the fourteen local modules in a fresh directory,
treats warnings as errors, and compares the printed axiom reports.

Let `v = (m,d)` with `m > 0`. The starting hypothesis is the **actual**
pose identity `HighwayFrom s T P v` at every time from `T` on. No
global board-periodicity, strip hypothesis, or separate bound on
return times is assumed. Finite support is used to choose a fresh
panel; `FreshPieces.Fold.Panel.replay` only needs that particular panel
initially white, beyond the preperiod and one full period.

* `Panel.resolve` associates each right exit at `X + m` with a left
  entry at `X` exactly `P` steps earlier. If the left excursion returns,
  its return precedes the right exit; it determines both the landing
  height and duration after translation. The queue pops in entry order.
* `Panel.tape_perm` identifies the tape of visits in `[X,X+m)`, through
  the translated final launch, as a permutation of one period for every
  shift-invariant observation. `Panel.pair_count` gives exactly `P/2`
  local horizontal/vertical pairs. `Panel.ledger_mass` proves
  `4 * sum E(X+j) = P + 2m` for the `m` cuts, where `E` counts east
  arrivals. `Panel.choose` selects a column with no more than the
  average number of arrivals at every horizon.
* `Panel.height_bound` and `row_even` bound every pairwise difference of
  launch heights. After subtracting the first launch height, only
  `floor((P + 2m)/(4m)) - 1` further integers are needed. Every
  difference, including with zero, is even and lies between
  `-2 floor(P(m+|d|)/(8m))` and `+2 floor(P(m+|d|)/(8m))`.
* `HighwayFrom.fold_witness` produces this successful list at an
  arbitrarily distant cut for a finite-support board.
  `HighwayFrom.fold_possible` proves the corresponding necessary
  finite Boolean criterion. `test` replays one supplied list on a
  blank panel using only the landing queue; `possible` is a simple
  exhaustive specification and need not be efficient.

The packet proves necessity; it does not assume that arbitrary
successful lists can be realized, or that all finite boards eventually
become translating highways.
