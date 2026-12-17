# Infinite partial-record constraints: exact obstruction to compactness

Import `FitEscape` (namespace
`LangtonsAnt.FinitePassage.Span.History.Fit`). Replay with
`bash check.sh PATH` supplying **FitLegit**, **RecordSignal** and
dependencies. No concrete search.

Here off and on are arbitrary Boolean predicates on absolute departure
ticks. For one trajectory s and baseline z, `Local` means that every
finite prefix has a solution with some initial observer enlarging z.
`Global` requires **one** such observer for all ticks.

* `local_iff` is the same singleton/pair obstruction criterion as for
  finite lists, now over the half-line.
* `global_iff`, `bounded_global`: a global solution exists iff the
  prefix tests all pass **and** the forced zeros suppress only finitely
  many baseline marks. Equivalently the signed levels at all suppressed
  baseline marks admit a common upper bound. The zero requests
  themselves can be infinite. `Spent.realize` gives the least solution
  by padding just through the last effective zero; `Spent.fixed`
  proves the later pads are identical. `all_checked` uses the tight
  baseline for all legitimate observers of a finite initial state.
* `uniform`: under a prescribed raw L¹ padding budget M, finite prefix
  feasibility already implies a common solution with **that same M**.
  Without a global solution, `runaway` shows that for each M, every
  solution of every sufficiently long prefix needs more than M.
* `zeroes`, `zeroes_finite`: on every trajectory all-zero requests
  pass every finite prefix, yet escape from finite rectangles prevents
  a global witness. This remains true for legitimate observations on
  each fixed finite state.

These are equivalences of quantified statements. They do not provide
a finite algorithm for an arbitrary infinite constraint stream.
