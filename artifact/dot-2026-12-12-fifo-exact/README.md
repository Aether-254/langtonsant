# Exactness and seed synthesis for the FIFO fold

The main entry point is `FoldExact.lean`. Use Lean 4.36.0; pass
`bash check.sh "$LEAN_PATH"` an absolute module search path containing
the already built `FoldNecessary.olean`, `TerminalMirror.olean` and
their transitive dependencies. The check compiles these five modules
in a fresh directory, treats warnings as errors, and compares the
printed axiom reports.

In namespace `LangtonsAnt.FreshPieces.Fold`, for `v = (m,d)`, `m > 0`,
and **any** natural number `P`, the following are equivalent:

* `possible v P = true`: a finite list passes the bounded FIFO test;
* `∃ ys, test v P ys = true`: even the arithmetic input filters may be
  omitted for existence;
* there exists a finite-support state with `HighwayFrom s 0 P v`;
* there exists a finite-support state with some `HighwayFrom s T P v`.

The equivalences are `possible_iff_test`, `possible_iff_highway` and
`possible_iff_tail`. The earlier packet supplies necessity. The
converse is constructive **for each given successful list**:

1. `seed P ys` starts at the origin facing east on a blank board. For
   each number y in the list it runs until first entry into x < 0 or
   exhaustion of P steps, then places the head at (0,y) facing east
   on the same board. The returned seed is the state after the last
   such placement. Its support is always finite (`seed_finite`).
2. A `Chain` of completed full-plane launches supplies semantics for
   every queue record. If the current run has lasted t steps, the
   queue represents k more steps, and n local pairs remain, the exact
   invariant is `t+k+2n=P`. Each right exit copies a completed run
   on the translated half-plane and consumes its true duration.
3. At closure the queue and fuel are empty. The **current** launch
   lasts exactly P steps to the translated pose, preserving the
   required eastern board equality. `test_tile` yields an
   `EasternTile` and `test_highway` proves the infinite pose shift from
   time zero for the synthesized seed.

Artificial placements are used only to build the seed; there are none
during its translating infinite trajectory. No claim that the input
list itself is the physical past of that trajectory is needed. This
decides existence for a fixed displacement and period, not least
period, efficient enumeration, or the conjecture for all initial
boards.
