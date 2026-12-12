# A polynomial residence bound for every width

For any segment of **n consecutive positions** in W columns and H rows,

    n ≤ 44 (2H + 3)^⌊W/2⌋,

and also the same bound with W and H exchanged. There is no initial
color, heading, support, or time restriction. This reduces the exponent
in the earlier fixed-width bound to ⌊W/2⌋. In particular six and seven
columns both have a cubic bound.

The cost of allowing gaps in a five-column core is a separate estimate.
For any H ≥ 1 consecutive rows, any choice of five core columns, and
**no horizontal restriction**, let K count the departing positions
outside the core (time indices 0 through n−2, with multiplicity). Then

    n + 2 ≤ 24 ⌊H²/4⌋ + 4H + 22 (H−1) K.

This reduces to the previous five-column bound when K=0.

## Proof and sharper constants

1. In `StripLeakBase`, `StripLeakSafe`, and `StripLeakTrace`, map each
   exterior crossing to a proxy column of the correct checkerboard
   parity. The ordinary row prices apply to intact two-step updates.
   A damaged update costs at most 11 units (10 for an upward exit,
   5 + 6 for a downward exit). It can always be charged to an exterior
   query on the same row.
2. Pair each horizontal cut with the one equally far from the opposite
   boundary. A query below the lower cut cannot also be above the
   upper cut. This gives the coefficient 22 rather than 44, including
   when the two cuts coincide. See `StripLeakCuts` and `StripLeakBound`.
3. For W ≥ 5 put a five-column core between boundary layers of depths
   L and R, where L+5+R=W. Let k = ⌈H/2⌉ and define

       S(k,d) = Σ_{j=1}^d 4 ((4k+1)^j − 1).

   The axial-current estimate, applied after choosing the nearer of
   the floor and ceiling, bounds the number of positions in the first
   d columns by H S(k,d). This one-sided estimate needs no opposite
   wall. In particular K ≤ H (S(k,L)+S(k,R)). The exact identity
   k S(k,d) + 4k(d+1) + 1 = (4k+1)^(d+1) is checked by telescoping.
   See `StripLeakWalls` and `StripLeakLayer`.
4. `StripLeakBox` gives the sharper asymmetric bound above, and
   `limit` specializes it to the balanced choice L = ⌊(W−5)/2⌋,
   R = ⌊(W−4)/2⌋. `StripLeakPolynomial` derives the simpler uniform
   expression and handles the small and degenerate widths separately.

Theorems are in `LangtonsAnt.StripFive.Leak`: `robust`, `Wall.layer`,
`asymmetric`, `duration`, `escape`, `polynomial`, and `symmetric`.
None of these estimates asserts eventual strip confinement or a
specific escape direction.

## Verification

Use Lean 4.36.0 with `StripFiveBound` from strip-five,
`AxialEscape` from axial-escape and their dependencies precompiled:

    bash check.sh <absolute-precompiled-LEAN_PATH>

The script builds in a fresh temporary directory with warnings treated
as errors and checks the printed axioms against `axioms.txt`.
