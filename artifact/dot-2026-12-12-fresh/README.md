# Fresh cut quotas and translating periods

The hypotheses matter: this bounds **finite-support** orbits eventually confined
to `B ≤ x+y ≤ B+W`. It neither proves that every orbit enters a strip nor
classifies the resulting highways. All theorems here are in
`LangtonsAnt.DiagonalStrip.Fresh` (or the nested `Cone` namespace).

* `FreshPeriod.effective_bounds` (module and theorem) gives a translating
  tail with nonzero drift `(m,-m)`, periodic reads, `|m| ≤ quotaLimit W`
  and `0 < P ≤ coefficient W * |m| ≤ periodCap W`.
* At span 10 (11 integer levels), the magnitude limit is
  **504064668633926400** and the period cap is **69560924271481843200**.
  The much stronger relative bound **P ≤ 138 |m|** holds for *every*
  positive translating period with nonzero diagonal drift, not only the one
  found by pumping (`span_ten_any_period`). These are upper bounds, not
  a proposal to enumerate all words up to the cap.

## Why the counts are smaller

1. Far enough beyond the finite support, each cell and its required margin
   start white, away from the initial head. At a fixed cell all arrivals
   have the same axis. On every finite prefix the alternating read counts
   differ by exactly the final color. `FreshDepth` uses this to propagate
   edge bounds down from a diagonal wall.
2. For depths through four, a local finite checker sharpens selected bounds.
   Use the north-east triangle based at a cell, cut off at the upper wall.
   Between visits from outside, its board evolves deterministically; each
   new entrance may use *any* port of the correct parity. A mask's credit
   is zero if unreachable, otherwise one plus an upper bound on paid
   crossings of the base cell's west edge so far. Each safe launch must
   end with credit at least the old credit plus its toll. A wall breach is
   irrelevant only because of the global strip hypothesis. Running out of
   fuel is a check failure. `FreshConeSound.paid_bound` transfers the
   certificate to every actual prefix, even inside an unfinished excursion.
3. For a cut into column X, write j for the east edge's source level above
   B. Its two endpoints are fixed by j. Bound each letter separately using
   the upper-wall certificate at its target, and the half-turn lower-wall
   certificate at its source. Only one parity of j occurs. The bounds for
   j in increasing order, at W=10, are:

   | parity | individual quotas | total | multinomial |
   |---|---|---:|---:|
   | even | 0, 3, 10, 6, 1 | 20 | 155195040 |
   | odd | 3, 10, 15, 6, 1 | 35 | 504064668633926400 |

4. A complete east-side replay cannot properly extend another complete
   replay on the same white half-plane: the shorter one would stay east
   forever where the longer one would have to leave. Thus padding each
   signature up to its full budgets preserves injectivity. `FreshMultiset`
   counts these padded words and `FreshBound` pumps the first repeated
   signature, bounding translation by the corresponding multinomial.
5. `FreshFlux.pulse_prefix` is an exact telescoping identity. From west of
   column x until permanently east of it, the visit count at x equals
   twice the sum of east entries across the two neighboring cuts minus
   two. Hence a far column has at most `4*35-2 = 138` visits. The previous
   column-period injection finishes the relative bound. A half-turn and
   a suffix reduction handle both escape directions and eventual bounds.

## Reproduction

From the repository root, with Lean 4.36.0 and Python 3, run:

```
bash artifact/dot-2026-12-12-fresh/check.sh
```

The script builds only the required `PeriodicWord` target, checks the earlier
strip and effective modules needed here, confirms that `cone_tables.py`
regenerates the ten table modules byte for byte, and compiles the proof
modules sequentially with warnings as errors. The depth-four certificate is
split into eight 4096-mask blocks to bound peak memory. The Python generator
is not trusted: Lean verifies the table from scratch with `decide +kernel`,
including all 32768 masks of the largest table, and proves that every actual
trajectory in scope obeys it. `axioms.txt` records the printed axiom audits
for the new modules; it is not an input to the proofs.
