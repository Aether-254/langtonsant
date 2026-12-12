# Every finite-support ant has a unique rational limiting velocity

The vector position divided by elapsed time has a limit for every finite
initial support. The limit is a rational vector; it is zero exactly for
nonperiodic trajectories. On a periodic tail with period p and drift v,
the integer scaled residual p·position(n) − n·v is uniformly bounded
and eventually p-periodic.

Lean uses an integer formulation of convergence: for each natural D,
D times the L¹ scaled residual is eventually at most n. Velocity is
unique up to cross multiplication of the denominators. This is a
consequence of the positive upper speed theorem and does not establish
that every finite-support trajectory has nonzero velocity.

Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-velocity/check.sh`.
