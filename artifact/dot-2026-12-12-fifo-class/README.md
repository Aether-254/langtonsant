# Rigidity and multiplicity of successful FIFO inputs

Use Lean 4.36.0. Pass `bash check.sh "$LEAN_PATH"` an absolute module
search path containing the already built `FoldAutomatic.olean` and its
transitive dependencies. The check compiles all four local modules in a
fresh directory, treats warnings as errors, and compares the printed
axiom reports.

Fix period P and displacement `v=(m,d)`. The results concern all lists
passing `FreshPieces.Fold.test`, not just the low-traffic subset.
Success implies `P>0` and `m>0`.

* `Synced.rigid_clock`: suppose two synthesized seeds have identical
  future poses after shifting the first and second time origins to i
  and j, with the first position equal to the second plus w. If
  `w.x = z*m`, the exact input lists are equal, `w.y = z*d` and
  `i-j = z*P`. Distant physical signatures determine the lists and
  vertical offset; nonzero-period zero displacement is impossible.
* `test_reads_injective`: the first P reads, in the initial phase,
  uniquely determine the successful list. This is an injectivity
  statement for a fixed displacement and period.
* `class_bound`: any list of distinct successful inputs whose
  synthesized trajectories match one common target up to time and
  space shifts has length at most m. Each match supplies a horizontal
  residue, and equal residues force equal inputs.
* `cycle_bound`: even if only a common cyclic P-letter read block is
  specified, the same bound m holds. The displacement is held fixed;
  the initial headings at matching phases are forced by the reads and
  the nonzero drift.

Neither minimality of P nor any separate width bound is assumed.
The bound is not asserted to be attained for imprimitive periods.
