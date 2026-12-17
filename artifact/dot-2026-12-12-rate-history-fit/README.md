# Exact fit of arbitrary finite partial record constraints

Import `FitLegit` (namespace
`LangtonsAnt.FinitePassage.Span.History.Fit`). Replay with
`bash check.sh PATH` supplying **GridInk** and dependencies.

Fix one physical initial state s and a baseline threshold tuple z.
Two lists give the **absolute departure ticks** required to have
untagged record bit 0 (`off`) or 1 (`on`). They need not be sorted,
contiguous, disjoint or duplicate-free. Other ticks are unrestricted.
One common initial observer p must enlarge z and meet all requirements.

* `side s i` is the displacement direction on departure i, i.e. the
  heading at **i+1**. Use signed coordinates −x, x, −y, y on the four
  walls. `keep`: an enlargement preserves exactly those baseline marks
  whose signed arrival level exceeds its initial wall. A nonmark stays
  unmarked. Baseline marks on a common side have strictly increasing
  levels in departure order (`ordered`).
* `pad` raises each wall just to the greatest level required by a
  forced zero on that side, ignoring unmarked zeros. Only the stepped
  coordinate is charged, **not the entire arrival point**. `pad_iff`
  characterizes every possible solution to the zeros.
* `test` checks the requested ones for this single observer; no grid
  enumeration is needed. `exact_fit` is equivalence, and
  `least_solution` gives the least satisfying observer on success.
* `obstruction`: failure iff a requested one j was never a baseline
  mark, or there are a requested zero i and a requested one j, **both**
  baseline marks, on the **same side** with **j ≤ i**. In particular
  the conflicting pair need not be consecutive; equality also counts.
* `check` on a FiniteState uses its tight head-and-ink hull as z.
  `check_iff`, `check_false` are exact for all legitimate observers.
  The least comparison in `tightest` includes the head in the initial
  fronts, whether or not it was included in the raw supplied tuple.

These are tests of compatibility on a fixed trajectory, not inferences
about unknown initial ink or eventual translation. No large instance
was evaluated, and the finite-list criterion alone does not assert
existence for infinitely many constraints.
