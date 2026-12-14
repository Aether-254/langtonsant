# Open pockets: integrated leakage and queried ink

Namespace `LangtonsAnt.Mouth.Pocket`. Start at any state, take n
moves, and call the positions at times 0 through n−1 the queries.
The terminal position at n is not queried. Count visits with
multiplicity unless a statement explicitly counts distinct rows.

Fix Y and choose W columns X ≤ x < X+W. Write A for queries with
y ≥ Y, C for moves crossing between Y−1 and Y in either direction,
and L for queries with y ≥ Y outside the chosen columns. Neither
the path nor the board below Y is restricted.

## An open rectangle, arbitrary width

Choose H rows Y ≤ y < Y+H. Let K bound the upper-side queries that
miss this W by H rectangle. This includes **both** lateral misses
and all queries at y ≥ Y+H. Set d=floor(max(W−4,0)/2). Then
`crossings_bound` and `total` give

    C ≤ (66K + 166H + 24) (4H+1)^d,
    A ≤ (33K + 83H + 13) (4H+1)^(d+1).

The term proportional to K saves one power of the height compared
with the earlier pointwise wall bound. These are additional bounds;
the previous constants can be better for small K.

The axial current along a column propagates to the far wall at the
cost of a **sum** of visits along its neighboring column, not a
length times a maximum. At the outermost column the sum of exterior
visits costs at most K. Summing the recurrence inward across the
side shelves leaves a five-column core. The earlier five-column
pressure estimate closes the crossing and occupation bounds.

## No height limit, at most nine columns

Assume W ≤ 9. Let M count **distinct rows** other than the initial
row where an initially black cell was queried inside the selected
columns at y ≥ Y. All other initially black cells are irrelevant.
For H=12(M+L)+25, `measured_bound` gives

    A ≤ (33L + 83H + 13) (4H+1)^(d+1).

The same formula holds with upper bounds on M and L (`occupation`).
For a start below Y, H=12(M+L)+12 suffices (`from_below`). For a
whole n-move window the left side can be n and L counts all
exterior queries (`whole`). The uniform quartic majorant is

    A ≤ (996M + 1029L + 2088) (48(M+L)+101)^3.

The initial row is exempt only from the ink count, not from L.
A tighter alternative uses a cover of all distinct paid rows
(exterior or initially black, excluding the initial row), instead
of M+L, in the height formula (`covered`, `covered_from_below`).

Proof: every upward or downward traversal of twelve rows, from
strictly outside on one side through the other side, must query an
initially black cell or an exterior column in those rows. This
uses the certified nine-row barrier after rotating and replacing
unqueried cells in the relevant slab by white. Disjoint traversals
charge distinct rows; splitting the row list above and below the
initial row avoids counting it twice. This places all upper queries
in a short vertical interval, to which the integrated bound applies.

For finite initial support, `divergence` shows that if the upper
side is visited infinitely often, L tends to infinity **uniformly**
over all placements of up to nine columns. Even choosing the
columns anew after each prefix cannot keep the count bounded.
This is not a positive-density assertion or a transience result.

## Replay

Use Lean 4.36.0. Supply an absolute colon-separated LEAN_PATH with
`SlabUniform`, `MouthInfinite`, `AxialNineCertified`, `StripFiveSupport`,
`StripFourInkBound` and their dependencies already compiled.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The six modules rebuild in a fresh temporary directory with warnings
fatal. The script compares the printed axiom dependencies for all
34 public theorems against `axioms.txt`.
