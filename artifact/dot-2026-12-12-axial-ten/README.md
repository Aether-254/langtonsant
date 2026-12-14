# Ten-row axial barrier and open-pocket divergence

The width-ten claims here refer to **ten consecutive axial rows or columns**,
not diagonal span, period, or a radius. These are lower bounds on spread.
No optimality of the rectangle dimensions or the occupation constants is
asserted. This does not prove universal capture or transience.

## Local barrier

`LangtonsAnt.AxialTen.Certified.aligned` proves the following crossing
obstruction. Initially the ant is west of x = X and the 20 × 10 rectangle
starting at (X,B) is white. Assume

    (X + B + 1) mod 2 = axisParity s.

Then the ant cannot reach x = X+20 while every query at X ≤ x < X+20
stays in B ≤ y < B+10. The endpoint is not queried. There is no bound on
time, board, or vertical motion west of X. `fresh_square` removes the parity
hypothesis at cost of one extra column: an initially white 21 × 10
rectangle suffices, with a transverse violation witnessed inside its
longitudinal extent.

### Why projection is sound

* One bit in a 1024-bit set denotes one entire ten-cell column. For each
  seam and concrete suffix the table stores six sets: one for unrestricted
  west waiting and one for each of five possible arrivals from the east.
* `TenBits` checks the 10,240 plane bits and proves that masking and shifting
  the sets agrees with filtering and toggling a cell. `TenFlow` propagates
  whole sets simultaneously through the two possible incoming arcs of
  each landing height, including both possible initial headings.
* An eastward emission leaves the seam. `Table.play` replays paired moves
  in the concrete suffix. Hitting the transverse boundary is allowed;
  reaching the east boundary is not. At zero fuel `Table.land` must
  establish that a cited row covers the actual situation. If the seam
  stays fixed, the entire emission set must be covered. If the seam moves
  right, the ant is at or to the left of it; the new column color and
  right suffix are checked against a projection of the actual suffix.
* `TenGeometry` through `TenBarrier` prove this checker sound for the
  original single-step dynamics, including windows ending halfway through
  a pair. No statistical mixing, bound on west returns, finite initial
  support or exhaustiveness of the discovery search is assumed.

## Occupation and escape

Namespace `LangtonsAnt.Mouth.Pocket.Ten`. Take any n moves. Upper queries
are times i<n with y ≥ Y. Let A count them, L count those outside a chosen
W-column strip, W ≤ 10, and M count **distinct rows** other than the
starting row on which the ant queries an initially black cell inside the
upper half-strip. Neither the motion nor the initial board below Y is
restricted. Write d = floor(max(W−4,0)/2). Then `measured_bound` gives

    H = 20(M+L)+42,
    A ≤ (33L + 83H + 13)(4H+1)^(d+1).

`occupation` permits upper bounds on M and L instead. For a start below Y
one can use H = 20(M+L)+21 (`from_below`). The `covered` versions allow the
height to depend on a single list of distinct paid rows. Each aligned
passage charges an initial-ink or exterior query, and successive blocks
stay aligned because 20 is even. The alignment offsets above and below
the starting row sum to three. The earlier integrated pocket bound avoids
an extra factor of height.

A common majorant for all W ≤ 10 is

    (1660M + 1693L + 3499)(80(M+L)+169)^4.

Under finite initial support M can be bounded independently of X, Y and n.
`adaptive` therefore forces arbitrarily many exterior queries once A is
large, even if the level and the strip are chosen afterwards. For a fixed
upper level visited infinitely often, `divergence` says the exterior count
tends to infinity uniformly over all placements of up to ten columns.

## Replay

Use Lean 4.36.0 and Python 3 with its standard library. Pass an absolute
colon-separated LEAN_PATH containing the existing `AxialNinePair`,
`PocketUniform` and their dependencies.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script builds in a fresh temporary directory, using one Lean job at
a time, warnings fatal. `gen_ten.py` decodes untrusted proposals into 2,123
distinct sets and 10,570 rows. All 42 groups of rows must pass Lean
`decide +kernel`; their conjunction proves `Generated.certified`.
The script compares 46 printed axiom summaries with `axioms.txt`.
No external computation is admitted as a theorem.

Optional independent rediscovery (not needed for proof replay):

    g++ -std=c++17 -O3 discover.cpp -o find10
    ./find10 | sha256sum

The uncompressed text digest is
`039cd975856cb66f99ff7f468ca849348535ca2673f7aafce53037e3b3311735`.
The search generates candidate suffixes by a sliding seam, expands the
catalogue with shorter projections, computes safe color sets backwards and
prunes unused entries by forward saturation. The resulting file is simply
a proposed certificate; neither a successful C++ execution nor the digest
is a premise of the Lean proofs.
