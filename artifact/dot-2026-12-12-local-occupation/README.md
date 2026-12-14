# Crossing pressure localized to a finite slab

All statements are in `LangtonsAnt.Mouth.Local`. Fix an arbitrary
initial state and n moves. Query times are i<n. The terminal point
is not queried, but the last transition is counted.

Let C(Z) count transitions either way between rows Z−1 and Z. Fix a
base Y, left coordinate X and width W. Write:

- B(H) = `slab Y H s n`, queries in the H rows Y ≤ y < Y+H;
- K(H) = `leaks X Y W H s n`, queries in those same rows with
  x outside [X,X+W);
- A = `Mouth.upper Y s n`, queries anywhere at y ≥ Y;
- L = `outside X Y W s n`, queries at y ≥ Y outside those columns.

## Arbitrary fixed width, both counts local

For every positive integer m, define (natural subtraction):

    d = floor(max(W−4,0)/2)
    t = 44 max(1,W−5) m²
    span(0,t)   = 0
    span(d+1,t) = 4t + span(d,32t²)
    radius(W,m) = m + span(d,t) + 1
    cost(W,m)   = (32t)^(2^d).

`pressure_plus` gives, for **every** H ≥ radius(W,m),

    m (C(Y)+1) ≤ 3 B(H) + cost(W,m) (K(H)+1).

The slab height can be chosen before seeing any of the path. Nothing
is required or charged below Y or above the slab. The height is at
most cost(W,m) (`radius_le`). The cost is polynomial in m, of degree
2^(d+1), for fixed W. No optimality of these constants is claimed.
In particular, m=4k implies k C(Y) ≤ B(H) when B(H) pays the indicated
cost times K(H)+1 (`sparse`).

## Five columns, stronger square estimate

Put W=5, C=C(Y), M=floor(max(C−1,0)/12), and E=max(C−22K(M),0).
Then `square` gives

    E² + 44E ≤ 60 B(M+1) + 45.

Only the first M rows count for leakage, and only the first M+1
rows count for time. No hypothesis is made about the rest of the
run. More precisely `square_front` gives, if C>0, m=floor(max(C−22K−1,0)/12),
and K(m)≤K, with D=max(C−22K,0),

    D² + 44D + 60 C(Y+m+1) ≤ 60 B(m+1) + 45.

## Uniform upper-side anti-concentration

With no height cap, `upper_pressure` and `upper_band` give, for every
Z ≥ Y and r consecutive rows starting at Z,

    m (C(Z)+1) ≤ 3 A + cost(W,m) (L+1)
    m (slab(Z,r)+r) ≤ r (6 A + 2 cost(W,m) (L+1)).

Thus for positive k and r, as soon as A ≥ cost(W,8rk) (L+1),
**every** such band has at most A/k queries (`sparse_band`).
In particular this applies with L=0 for upper-side confinement
(`strip_band`). The selected band may vary with the run. Conversely
`forced_leak` shows that k C(Z)>A and A ≥ 2 cost(W,4k) force
A < 2 cost(W,4k) L for any choice of the W columns.

## Proof structure

`SlabLedger` proves an exact identity: count the two endpoints of
each interior vertical move and one endpoint at each boundary cut,
correcting only the initial and terminal arrivals. Combining it with
the five-column sum of comparisons gives a local average with an
extra far-boundary term. Integer optimization gives `SlabSquare`.

For wider slabs, `SlabSide` chooses a low-visit endpoint in the next
4t rows of one column. The rotated axial current bounds visits in
terms of that endpoint and the neighboring column. Iterating towards
the outer wall uses at most span(d,t) extra rows. `SlabCore` totals
the two side shelves and `SlabEstimate` applies the local average
to the remaining five-column core. `SlabUniform` derives the upper
half-plane consequences. The results do not imply eventual escape
from a site or classification of the infinite walk.

## Replay

Use Lean 4.36.0 and pass an absolute colon-separated LEAN_PATH with
compiled `PressureRows` and its dependencies. The pressure package
must expose `Mouth.sum_compare` and `Mouth.optimize` (visibility only).

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

All seven modules rebuild in a fresh temporary directory with
warnings fatal. The script compares the axiom audit for all 42 public
theorems to `axioms.txt`.
