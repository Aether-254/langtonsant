# All simultaneous standard encounters

Use the convention of the sibling `bilateral` artifact. Start the
forward evolution at s and the backward evolution at
`reverseC (run s n)`. Each must immediately translate in pose with
some positive period and eventually exhibit the fixed standard word.
There are **n edges and n+1 shared read instants**. On reversal, the
initial bit is flipped and the new heading is opposite the next
forward heading. An outward displacement is measured in the direction
of the evolution being described.

## Catalogue

In namespace `LangtonsAnt.Bilateral.Plate`, `catalogue` classifies the
possible pairs of **current** phases (i,j) of s and `reverseC s`:
the code 104i+j must occur in `roster`, and every listed code has a
finite witness. Both offsets use the exact word `certifiedColor`; j
is not the phase of the reversed state at the far end when n>0.

* `size_rows`, `counts`: 168 distinct phase pairs, of which 92
  give opposite outward displacements, 38 a left quarter-turn, and
  38 a right quarter-turn.
* `impossible`, `straight`, `quarter`: for period 104 the two
  outward displacements cannot agree. Opposite directions allow
  precisely 0..27 common edges, either quarter-turn precisely 0..4.
  The corresponding outward laws are at the **two different ends**.
* `row_time`, `locate`: the last column for time in each record is
  the exact maximum number of further shared edges from that pair.
  It does not depend on extra off-path boards or the absolute pose.
* `steps`, `interval`, `maximal_lengths`: 51 starting pairs cannot
  extend by one step to the left. These split as 21 opposite and 15
  each quarter-turn. Extending as far as possible to the right too,
  the exact possible numbers of shared reads are **1, 2, 3, 4, 5,
  6, 8, 28**. The tests are on actual reversible evolutions in both
  directions, not merely common subwords.

## Three-way Pareto frontier

`sharp` classifies simultaneous objectives at the left endpoint: at
least n shared edges, at most m black sites, and all initial ink
within Chebyshev radius r about that head. A finite witness exists
exactly when at least one row has first entry ≥ n, second ≤ m,
third ≤ r. `pareto` checks the eleven rows are incomparable.

| Edges | Mass | Radius |
| ---: | ---: | ---: |
| 2 | 28 | 4 |
| 3 | 24 | 6 |
| 4 | 25 | 6 |
| 14 | 29 | 4 |
| 15 | 28 | 5 |
| 16 | 29 | 5 |
| 21 | 30 | 4 |
| 22 | 31 | 4 |
| 24 | 31 | 5 |
| 26 | 31 | 6 |
| 27 | 30 | 7 |

Thus even a single common instant requires either budgets (24,6)
or (28,4), and the longest contact requires (30,7); both statements
are sharp (`at_contact`, `longest`). Extra ink at either end of
the interval is not silently counted as mandatory. No claim is made
that all finite initial states have standard futures.

## Proof and replay

Infinite ray constraints reduce to the mandatory black masks on
either side. Every mandatory point is in the radius-seven square.
For each orientation, `BilateralPlate` packs seven canonical guide
blocks into a 41-by-41 frame and proves the shifted suffix answers
every query needed inside that square. Equality of the two restricted
bitsets is equivalent to the full infinite compatibility test
(`match_iff`); all 104² entries, including negative ones, are
compared with the catalogue by kernel reduction (`allAligned`).
Every row's timing, direction and cost annotations are independently
checked. No external search result is a hypothesis.

Use Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with an absolute path
containing the compiled sibling `BilateralPairs` and all its transitive
imports (bilateral-pairs, bilateral, launch-spectrum, launch-cost,
onset-pairs and release library).
