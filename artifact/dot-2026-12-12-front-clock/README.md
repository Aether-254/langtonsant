# A checked axial front clock for finite-support ant orbits

At first entry to a fresh east record, five cells near the front define a
credit Φ in {0,10,16}. An exhaustive symbolic search, checked in Lean,
proves that the time to the next record plus its credit is at least
16 plus the current credit. Arbitrary unknown reads behind the front fork
the search; the certificate does not assume they are white.

For every finite-support initial board, there is an R such that
16 max(|x_n|, |y_n|) ≤ 16 R + n + 31 at every n. Every translating tail
with period P and displacement (vx,vy) therefore satisfies
P ≥ 16 max(|vx|, |vy|). No periodicity or strip hypothesis is used for
the finite-prefix inequality. This supplements the separate L¹ speed bound.

The Python generator is optional; the kernel checks the generated data.
Verify with Lean 4.36.0: `bash artifact/dot-2026-12-12-front-clock/check.sh`.
