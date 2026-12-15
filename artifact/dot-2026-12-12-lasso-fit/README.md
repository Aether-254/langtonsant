# All initial boards for a prescribed lasso

Import `LassoFit` in namespace `LangtonsAnt.Oblique.Clock.Lasso`.
For lists u and nonempty w, prescribe reads u followed by infinite
repetitions of w. The initial pose may be arbitrary.

* `testBoard_iff` gives a Boolean test on **any finite state**,
  including lists with duplicate entries. It neither simulates that
  state nor compares an arbitrary long forecast. It verifies the
  supplied tape once, then compares the necessary marks with the
  input black list and tests for conflicting ink on the trace.
* Given `Realizable u w`, `inspect_iff` needs just the comparison
  step. Its ray-membership predicate is exact (`Source.live`).
* `cylinder` gives the full characterization even for infinite
  initial colorings, **under that same realizability premise**:
  rotate and translate into the required pose; match the prescribed
  colors on the transient and phase rays, and use any coloring off
  them. No support hypothesis on the tested state is needed here.
* `necessary`, `minimum_radius`, `required_subset`, and `least` show
  that the witness returned by `LassoSeed` simultaneously minimizes
  the set of black marks (after normalization), the radius relative
  to the initial head, and the length of any finite black list.

The tape is part of the input. This is not an eventual periodicity
decision procedure for arbitrary ants. `bash check.sh` verifies the
manifest and replays the Lean 4.36.0 sources, audit, and examples.
