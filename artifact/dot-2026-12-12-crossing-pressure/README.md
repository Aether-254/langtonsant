# Crossing pressure with no height bound

These results (namespace `LangtonsAnt.Mouth`) hold for every initial
board and every finite run. There is no periodicity, clean-start or
initial-support hypothesis.

Fix a horizontal cut between Y−1 and Y. For the first n moves write:

- A = `upper Y s n`: number of **queries** on or above Y,
  i.e. times i < n with yᵢ ≥ Y. The terminal point at n is not queried.
- C = `crossings Y s n`: number of transitions across the cut, in either
  direction, including the transition to the terminal point.
- K = `StripFive.Leak.above X Y s n`: queries on or above Y outside the
  five columns X through X+4. Higher cuts use the same columns.

All activity below Y is free and unrestricted. There is no height cap.

## Results

- `Strip.square`: if K=0, then C² + 44 C ≤ 60 A + 45. The additive 45
  is necessary with the other coefficients fixed (`endpoint_sharp`:
  a single up-step has C=1 and A=0). No sharpness of the growth rate
  or of the other coefficients is claimed.
- `localized_square`: replace C by max(C−22K,0). It is enough to count
  exterior queries only in the first ⌊max(C−1,0)/12⌋ rows, starting
  at Y. Equivalently the leak budget need only cover the difference
  of the two upper-side leak counts. `square_with_gaps` uses all K.
- `square_at`: at **every** Z ≥ Y, the same bound holds for
  max(crossings(Z)−22K,0), with the original A and K.
- `row_square_with_gaps`: at every Z ≥ Y, let V be the number of
  queries at y=Z and D=max(V−44K,0). Then D²+86D ≤ 240 A+267.
  `Strip.square_at` and `Strip.row_square` specialize these to K=0.
- `Strip.sparse`: for every natural k, if K=0 and A≥60k²+16k+1 then
  k C≤A. In particular frequent crossings require upper-side occupation,
  not just elapsed time elsewhere.

## Argument

A vertical edge crossing the lowest cut uses one upper endpoint, and a
vertical edge at any higher cut uses two. Successive vertical moves
cannot share a time index. Counting the unqueried terminal endpoint at
most once gives `vertical_balance`.

The checked five-column row charges compare the lowest crossing word
with any higher word. Each paired far crossing costs at most five;
we pay for row changes and exterior queries only in the intervening
slab. This yields `comparison`. Summing over m higher cuts, applying
the vertical count, and allowing K exterior queries in the slab gives
`averaged`:

    (2m+5) C ≤ 12m² + 16m + 44m K + 5(A+1).

Choose m=⌊max(C−22K−1,0)/12⌋ and retain the integer remainder.
A row query uses one of its adjacent vertical cuts, with at most one
initial exception; comparing both cuts to the original A gives the
row estimate.

## Replay

Use Lean 4.36.0 and pass a colon-separated **absolute** LEAN_PATH
containing the compiled `MouthOccupation` module (including public
`Mouth.length_eq`) and all transitive dependencies. No changes to
the prior open-mouth package are needed.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script builds all four modules in a fresh temporary directory with
warnings fatal and compares the printed axiom audit to `axioms.txt`.
