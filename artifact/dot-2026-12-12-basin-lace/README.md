# Lace: lower intermediate horizons for eight-rate blocks

Import `BasinLaceReport`, namespace `LangtonsAnt.Basin.Lace`.

This is a **symbolic reduction**, not a checked numerical table.
It keeps the assumptions below explicit and does not establish the
existence of a translating tail.

## Precisely what remains to check

`a : Lace.Checked` is the conjunction of:

* `Small`: both `Compatible small0 0 = true` and
  `Compatible small1 1 = true` (the three-column moat check);
* `Closed 5 5 6`;
* `Closed 5 7 7`;
* `Closed 6 7 7`.

In `Closed r w q`, for each parity 0,1 there must be a finite
`Oct.Tree` with `find 0 0 = true` and
`Lace.verify root r w q a root = true`. Its first-column band
has r heights. Every step of every permitted entrance must be
checked strictly west of the first-arrival boundary X+w. A card
may discharge only by west return to a listed ink/footprint pair,
a band contradiction, or payment of at least qk queries at distinct
sites in k initial columns (1 ≤ k ≤ w). In the six-height case
`Small` handles two remote heights with a four-height core, including
unbounded separations. The checker does not assume that the original
first column was contiguous.

`a.first` and `a.second` alone yield `Rule 5 5 6` and `Rule 7 7 7`.
The eight-rate, twelve-column rule `last o` comes directly from
`Oct.Checked.local_block` and needs a **separate** `o : Oct.Checked`.
All eight-rate window and cyclic conclusions below require **both**
`a` and `o`. These proofs reuse Oct's symbolic accounting tools but
do not assume any previously aggregated eight-rate bound, any
extra bounds on marked classes, or any distribution of contamination.
No numerical trees are supplied in this packet.

## Accounting

The finite-window volume V counts distinct queried sites at times
0,…,N−1. Poses may include time N. For arbitrary subwindows reset
the coloring at the beginning of that subwindow. Let D be the larger
of the absolute coordinate differences and Q the number of distinct
projections of initially black queried sites onto the same axis
(x on a tie).

`Checked.diameter` gives **8D ≤ V + 31Q + 62** for every pair of
poses. For net displacement, `Checked.displacement` gives
**8D ≤ V + 31Q + 32**; `Checked.travel` replaces 8D−32 by

    min(1,D) + 3(D−1)₊ + 2(D−3)₊ + (D−5)₊ + (D−7)₊ + (D−12)₊.

The first summand covers the starting column. The terminal position
is not counted as a query. For the two-sided diameter proof the
opposite excursions use disjoint projected charges.

The `spill` lemma needs cleanliness of the shorter interval over
the **entire** observation, not just up to its first crossing. A
spoiling initially black query in the larger interval then lies at
least the shorter width away. It spoils the larger interval at
every shifted start in the shorter interval. This pays each member
of the shorter block without reusing its columns in a later block.
The clean-replay proof itself runs only up to first arrival.

For a positive-period translating tail on an arbitrary background,
let M be the maximum absolute component of the drift, K the steady
period gain in distinct queried sites, and A_w the count of distinct
cyclic starts whose width-w interval meets the marked residues from
`Basin.Screen` on the chosen dominant signed axis. Then
`Checked.exact_cost` gives

    8M ≤ K + A₁ + 2A₃ + A₅ + A₇ + A₁₂.

With q marked residues and f starts of marked runs, `Checked.layer`
gives **8M ≤ K + 6q + 25f**. With C the further steady gain of
initially black discoveries, `Checked.limit` uses the surcharge

    [min(1,M) + 2 min(3,M) + min(5,M) + min(7,M) + min(12,M)] C,

at most 31C. The steady gains are explicit hypotheses in these
formulations. These refinements save arbitrary-background costs,
not an improvement over the finite-support slope of eight.

## Reproduction

Use Lean 4.36.0. From the repository root use
`bash path/to/check.sh .`, or `bash path/to/check.sh --direct`
with the symbolic prerequisites in LEAN_PATH. The script verifies
the file manifest, rebuilds the symbolic modules, and checks the
ordinary axiom reports. No Oct or Lace numerical certificate is
needed for this conditional replay.
