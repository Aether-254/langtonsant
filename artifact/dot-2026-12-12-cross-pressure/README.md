# Temporal escape from axial crosses

A cross is the **union** of W consecutive columns and W consecutive
rows; their intersection is called the junction. E counts exterior
queries, with multiplicity. V(p) counts visits to p. The n queries
are at times 0 through n−1. Start at any state, or restart at the
beginning of the chosen window. No restriction is made on heading.

## Arbitrary width and arbitrary board

Namespace `LangtonsAnt.RangePower.Junction`. Define

    d = floor(max(W−4,0)/2),
    m = 18 · 3^W · k,
    P(W,k) = (1408 max(1,W−5) m²)^(2^d).

For every positive k and every site p, `comparison` gives

    3 k (V(p)+8) ≤ 2 n + P(W,k) (E+1).

More generally take any list A of at most r sites with r > 0;
let V(A) count query times whose site belongs to A. Then `mass`
gives the same inequality with V(A)+8·length(A) and P(W,k r).
In particular, n ≤ k V(A) forces **n ≤ P(W,k r)(E+1)**.

Thus, along any sequence of windows with lengths tending to infinity,
if E/n tends to zero for crosses of fixed W, the maximum fraction of
queries in **any** list of at most r sites tends to zero for each fixed
r (`dispersed`). The cross placements, chosen lists and initial states
may all vary. This does not prove unconditional vanishing of local
frequency.

Each of the four arms has unrestricted length and an open mouth.
After rotation an arm's lateral misses are all exterior queries.
Apply the earlier slab pressure bound to every row of each arm. To
control any site of the junction, face a nearest corner. A monotone
path of W steps in those coordinates cannot stay in the junction.
The axial hot-path theorem therefore propagates the pointwise bound.

## Finite spans and queried ink

Assume both coordinate spans, **including the terminal position**,
are strictly less than D. No width limit is needed. Put

    R = (33 E + 83 D + 13) (4D+1)^d.

The `integrated` estimate and its simpler corollary `duration` are

    n + 8 W² ≤ 4 R (4D+1) + 2 (4R+4) 3^W W²,
    n ≤ (16 D + 4 + 16 W² 3^W) R.

Each arm uses the integrated open-pocket occupation estimate.
The first row needed can be chosen at or beyond its mouth, so an
unused gap to the arm does not need counting. The junction costs
one degree less in D than the leading arm term.

If W ≤ 10, take B to be the number of distinct queried sites that
were initially black **or** were outside the cross. Count overlaps
once. Then **D = 20(B+W)+42** suffices (`mixed`), by the ten-column
fresh barrier and its rotation. In particular let M bound the number
of distinct initially black sites actually queried *within* the
cross, so B ≤ M+E. The fixed-width price has degree d+2 in M+E+1
(`polynomial`), and the following estimate works for all W ≤ 10:

    n ≤ [1450 (M + E + 13)]^5.                       (`fifth`)

M may instead cover the entire initial black support (`finite`).
For a finite initial support of size at most M and any natural k,
**every** cross with W ≤ 10 has more than k exterior query times
once n > [1450 (M+k+13)]^5 (`simultaneous`). Placements can be chosen
after the prefix. For later windows use the board at the new start.
This polynomial growth estimate is not a claim of positive temporal
density, permanent escape or a lower bound on distinct exterior sites.

## Replay

Use Lean 4.36.0 with compiled `PowerVisits`, `SlabUniform`,
`PocketBudget`, `CrossTen` and their dependencies in an absolute
colon-separated path.

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Eight modules rebuild with warnings fatal. The audit compares all
61 public declarations with their supplied axiom reports.
