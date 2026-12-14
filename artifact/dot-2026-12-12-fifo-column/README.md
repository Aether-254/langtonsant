# Deterministic one-column map and vertical winding

Use Lean 4.36.0. Pass `bash check.sh "$LEAN_PATH"` an absolute module
search path containing the already built `FoldWordClass.olean` and its
transitive dependencies. The check compiles the five local modules in a
fresh directory, treats warnings as errors, and compares axiom reports.

Fix P. In `LangtonsAnt.FreshPieces.Fold`, `output P l` records the
east-facing heights at x=1 during the finite preparation runs followed
by the first terminal period, including the arrival at P. Its first
height is `rise P l`; subtract that from each remaining entry to obtain
`advance P l`. Neither function takes a displacement argument.

The physical proof reconstructs all excursions at a far, initially
white half-plane (`Panel.all_visits`). In particular
`Panel.successor` shows that if the complete chronological signature
at X has physical first height Y and normalized suffix l, then the
signature at X+1 has first height Y + rise and normalized suffix
advance. The default on an empty output is unused on this domain.

For **any** successful `test (m,d) P l`:

* `test_climb` preserves success and nonempty output through any
  number of one-column steps; `test_emits_climb` locates these marks
  on the synthesized seed at every cut k*m+n with k*m > P.
* `test_winding` gives `climb P l m = l` and `winding P l m = d`.
  Here climb is the iterated normalized map and winding is the sum
  of the corresponding rises. Periods need not be least; the
  identities use all m steps, with possible repeats.
* `test_column_mass` says that four times the sum of 1 + suffix
  length over these m steps is exactly P + 2m.
  `test_accepted_phase` locates a low-traffic accepted phase among
  these steps even if l itself exceeds the arithmetic quota.

These are consequences of success, not a claim that a bare cycle of
the column map suffices or that every initial board reaches one.
