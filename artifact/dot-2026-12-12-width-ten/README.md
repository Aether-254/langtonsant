# Width-ten frontier closure and standard tail certificate

The state of the east half-strip is an arbitrary-precision bitmask of the
board with 11 cells per column. The west side is abstracted by allowing any
parity-compatible east re-entry; boundary escape, west return, canonical
seed encounter and exhaustion are distinct outcomes.

## Kernel-checked implications

* `go_exact` proves the compressed solver iff the first-stop semantics of
  the original infinite board, for all masks, fuels and outcomes.
* `canonical_seed` certifies the canonical mask with east heading and height
  two above the lower edge. The seed stays in the half-strip, repeats after
  104 steps with shift (2,-2), and emits the certified standard read word.
* `eventual_standard_of_checkSet` proves that **if the finite closure checker
  accepts**, then every finite-support orbit eventually confined at width
  ten on the specified x+y diagonal is eventually standard. Rotating the
  orbit gives the analogous result for the other diagonal.

Run `bash artifact/dot-2026-12-12-width-ten/check.sh` with Lean 4.36.0.
All audited theorems use only ordinary Lean axioms. The conditional soundness
result does not assert that the closure acceptance itself is a kernel proof.

## Executable evidence for the closure hypothesis

Run `bash artifact/dot-2026-12-12-width-ten/run-search.sh`. It compiles the
same Lean first-stop solver and checker, enumerates the finite closure by
BFS, and recomputes the checker against the full discovered set. The run
found 1,851,015 masks and 9,255,075 launches: 4,462,012 strip wall
violations, 4,784,222 west returns, 8,841 canonical seed matches, zero timeouts.
`checkSet 435` returned true. See `executable-results.txt`.

This executable acceptance is not imported as an axiom, and not presented
as a kernel-evaluated acceptance theorem. Turning the computation into a
tractable kernel certificate, and proving general diagonal capture, remain
separate open work.
