# The black centroid moves at half the ant's limiting velocity

For every finite-support initial board, the centroid of the black
cells has a **rational limiting velocity**, exactly half the limiting
velocity of the ant. This applies to periodic and nonperiodic
orbits; on nonperiodic orbits both velocities are zero.

`centroid_velocity_exists` uses a division-free integer inequality
for both coordinates. The black count is positive eventually because
an orbit can have at most one empty-board snapshot. The cross-product
theorem `centroid_velocity_unique` then verifies uniqueness up to
equivalent rational fractions.

For a translating tail, the black centroid stays within a bounded
distance of half the head, by the earlier exact moment formula. In
the nonperiodic case even the furthest black cell has sublinear
distance from the origin, since it was either present at the start
or visited by the ant.

This is a universal limit theorem, **not** a proof that the shared
head/centroid direction is nonzero on every finite-support orbit.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0 and
compiled `MomentEscape`, `AsymptoticVelocity` and `BoardTraceInduced`.
