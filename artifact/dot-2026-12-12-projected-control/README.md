# Projected closure for a wide diagonal strip

The packet does not assert that the width-twelve certificate already exists.
It proves the bridge from a bounded-rank table to actual ant trajectories.

* `SubbandMask`: exact representation, flips and shift of a width-generic
  packed half-strip; `gate_iff` recognizes an embedded canonical seed.
* `ProjectedControl`: at a west checkpoint, the finite mask and initially
  white suffix bound the old right record. Future east launches preserve
  the mask. A certified exit that lands west of a larger retained cut can
  increase the same bounded rank without first returning west of the old cut.
  `standard_of_eventual_east_band` allows an arbitrary finite transient.
* `SpanTwelveClosure`: a classifier for aligned eastward span twelve implies
  standard behavior for every finite initial board with eventual span
  twelve **or thirteen**. The proof uses half-turn symmetry and rim trimming.

Run `bash check.sh <colon-separated Lean dependency dirs>` with the existing
width-ten, short-window and rim builds available in LEAN_PATH. In particular
the dependency path needs TenClassification, TraceHull, SpanTwelveInk and
their transitive imports. The driver recompiles these three new modules and
checks their exact axiom output.
