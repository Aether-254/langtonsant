# Eight-rate block rules and discovery counts

Import `BasinOctReport`, namespace `LangtonsAnt.Basin.Oct`.

This packet gives the **symbolic** implication from `Oct.Checked`;
it does not supply the launch tables. All results depending on
those tables retain the hypothesis. The finite-window results do
not assume a translating tail.

## Local rule

Start strictly west of X, with the half-plane x≥X white. If the
head at time N reaches at least X+12, there is a k in 1,…,8 such
that the columns X,…,X+k−1 contain at least 8k **distinct sites**
queried at times 0,…,N−1. This is `Checked.local_block`: any list
covering the prefix must contain at least 8k entries in the block,
so apply it to the list of distinct sites (see `physical`).

A column with eight heights is itself a block. With six heights
the existing six-height band theorem applies. With exactly seven
heights we first prove that at least four are consecutive, with
no isolated height. The only remaining disconnected partitions are
5+2 and 4+3. In each case an active plan must miss the dormant
plan's *returned ink*, not necessarily all the sites queried by
past launches of that plan. A one-height gap separating the pair
from the block of five uses a single punctured eight-height plan.
These cases include arbitrarily wide gaps. The `Parts` portion
of `Checked` requires the two launch parities for each of seven
forms (including the empty second plan).

Each contiguous-band row stores current ink, a footprint of actual
queries and a proposed finite instruction for each entrance. The
checker follows the real turn and toggle at every step. It accepts
only a west return to an exact listed ink/footprint pair, a band
contradiction, or payment by counting distinct occupied footprint
bits. The first column is charged separately. Neither tree order
nor exhaustion of a proposed amount of fuel is accepted as evidence.
All replayed queries are strictly west of X+9 for a six-height band,
strictly west of X+12 for a seven-height band. A `Closed` proof is
needed at each band size and parity.

## Global accounting

`greedy` consumes an initial positive length k, then restarts at
X+k. No payment can be used twice. A cyclic list has no prescribed
seam; repeat it 57 times and lose at most seven final columns. A
deficit of even one per lap would exceed the maximum loss of 56.
`circle` proves the resulting integer inequality even when k exceeds
the length of the cycle.

Let M be the maximum absolute component of a positive-period
translation vector, and K the steady P-step gain in distinct queries.
From a finite-support start `Checked.rate` gives **8M ≤ K**, and
`Checked.classes` identifies the same bound for the number of occupied
full-drift classes. No existence or uniqueness of a translating tail
is asserted.

For an arbitrary background, in the notation of Basin.Screen, let
A_w count distinct cyclic starts whose width-w interval meets the
marked residues of initially black discoveries. The dominant signed
axis is chosen once (x on a tie). Then `Checked.exact_cost` gives

    8M ≤ K + A₁ + 2A₃ + 2A₉ + A₁₂.

The first arrival at X+w, not the full window, defines the local
clean test of width w. If the width-twelve test fails but width nine
is clean, either seven heights are already charged or a six-height
band pays for a whole block. Thus a width-twelve spoilage costs only
one additional unit, not two. For q marked residues and f starts of
marked runs, `Checked.layer` gives **8M ≤ K + 6q + 31f**.
With C the steady gain in initially black discoveries, `Checked.limit`
uses the surcharge [min(1,M)+2min(3,M)+2min(9,M)+min(12,M)] C.

For an arbitrary N-step prefix, let D be the larger coordinate change
in absolute value between two head positions, V the number of sites
queried at times 0,…,N−1, and Q the number of different projections
of initially black queried sites onto that same dominant axis.
`Checked.diameter` gives **8D ≤ V + 37Q + 74**. For net displacement
`Checked.displacement` gives **8D ≤ V + 37Q + 38**. The detailed
net estimate `Checked.travel` replaces 8D−38 by

    min(1,D) + 3(D−1)₊ + 2(D−3)₊ + 2(D−9)₊ + (D−12)₊.

The start contributes one for D>0; the terminal position is not
counted as a query. For arbitrary windows the measurement restarts
at their left endpoint, including the black-site coloring.

## Replay

Use Lean 4.36.0. From the repository root run
`bash path/to/check.sh .` or use `--direct` with the prerequisite
modules in LEAN_PATH. The script rebuilds the symbolic packet and
checks all declared theorem axiom reports.
