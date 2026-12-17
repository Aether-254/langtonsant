# Periodic limits under changing the start and all four thresholds

Import `TraceMixed` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit`). Replay with
`bash check.sh PATH` supplying **FitEscape**, **RecordAxes** and
dependencies. This is symbolic: the large quiet-block threshold is
never evaluated.

Fix a single finite-support initial state and a target w with period
q > 0, not necessarily primitive. `Limit s w` asks that **each finite
prefix** w[0,n) occurs at some start T under some initial observer p.
Both T and p may change with n. There is **no** common threshold,
padding budget or even ink-cover requirement in this hypothesis.

For an arbitrary **fixed** observer z, retain a departure bit at T+i
only if w has a one at some **relative departure offset** j with
j mod 2 = i mod 2. The other parity, if any, is set to zero. Then:

* `limit_iff`, `some_projection`: the finite-prefix condition is
  equivalent to obtaining w exactly, forever, by this projection
  at some T; equivalently at arbitrarily late T.
* `beyond_iff`, `legal_iff`: equivalently there are witnesses at
  arbitrarily late starts enlarging any supplied baseline, or with
  legitimate ink-enclosing boxes. The realizing observer may still
  depend on the prefix length (`Projection.realize`).
* `mixed_iff`: if w has ones of both relative parities, there is no
  projection loss. Every fixed observer then has the actual ordered
  infinite w suffix at arbitrarily late starts. `odd_iff` applies this
  to every odd q with a nonzero target. There is no phase rotation in
  the conclusion.
* `zero_exception`: the zero target always has finite witnesses, but
  no observer can actually give an eventually zero record stream.

**Why translation is forced for nonzero targets.** `train` charges a
sufficiently long arithmetic progression of marks, allowing even the
observer of each individual mark to vary. Every mark survives on the
head-only baseline. This baseline eventually agrees with a fixed
ink-enclosing witness, so the finite-passage bill applies. Hence
`Limit.physical` yields a translating tail, not necessarily a standard
one. No weight or count of padded cells enters this implication.

**Why only parity can disappear.** Sufficiently late on a translating
tail every record step has positive signed drift on its side
(`forward`, `lock`). Thus all late marks on a common axis have the
same direction. Under that lock and an eventual record clock P, two
target periods activate every visible parity. No later baseline mark
on such a parity can be hidden by that same observer. One further
joint qP block propagates the exact projected word (`Locked.project`).
The warm-up concerns relative parity; the unknown absolute start may
exchange the two axes. The lock threshold is not a universal onset.

The result neither bounds the observer required for every prefix nor
asserts that a single-parity projection is itself a physical suffix.
