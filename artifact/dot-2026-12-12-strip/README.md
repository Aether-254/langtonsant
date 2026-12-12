# Bounded diagonal strips force translating periodicity

Checked against `643642a40b5787fee1f035433cb45506b928fd29` using Lean 4.36.0, no Mathlib. The first result concerns the actual finite-support ant, not just consistent periodic words.

`eventual_strip_iff_translating_tail` (namespace `LangtonsAnt.DiagonalStrip`) gives an equivalence: a finite-support trajectory eventually stays between two fixed bounds on `x+y` if and only if it has an eventually translating periodic tail of nonzero drift `(m,-m)`; its read colors also repeat. It does not assume bounded retreat, a finite-state board, or a bound on the transient. The periodic tail need not have proved period 104.

The proof has three steps. `DiagonalStripVisits` bounds visits per cell and per column uniformly from the strip width, and proves eventual escape toward a single end. Beyond all initial black cells, a cut's complete eastward-entry heights determine all its east excursions: a west excursion cannot alter the east board. A uniform entry count and finite height alphabet force identical complete signatures on two fresh cuts. Their final excursions match after normalization by diagonal translation. A half-turn covers escape to the west.

`highway_iff_strip_capture_and_diagonal_classification` (same namespace) reduces the original conjecture exactly to two still-open global obligations: eventual capture in a strip parallel to one of the diagonals for all finite-support states; and standard-highway classification for their diagonal translating tails. This reduction does not require separately excluding oblique consistent words.

For exact span 10, `tight_boundaries_in_east_blocks` (namespace `LangtonsAnt.WhiteBarrier`) proves that every sufficiently far 12-column block in the east escape direction contains a visit to each boundary. `S122` and `S123` sharpen the periodic rim-flow accounting and give rigidity near the previous period bound. In particular, the canonical profile gives the upper bound 240 rather than 660; neither is a new period for that word. See `S122-S123.md` for the precise hypotheses and formulas.

## Reproduce

From a checkout that includes this directory and `artifact/dot-2026-12-12`, with Lean 4.36.0 on PATH:

```bash
bash artifact/dot-2026-12-12-strip/check.sh
bash artifact/dot-2026-12-12-strip/check.sh --with-ledger
```

The first command rebuilds the confinement/periodicity proof. The optional second command checks the rim and spatial-boundary results as well; it rebuilds the span-eight kernel certificate serially, which can take several minutes. The included `axioms*.txt` files are audit logs, not proof assumptions. No `sorry` or `native_decide` is used in these results.
