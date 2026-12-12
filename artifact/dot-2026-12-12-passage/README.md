# Finite passage certificate for a diagonal translating tail

`LangtonsAnt.FinitePassage.finite_passage` uses a finite observed prefix.
Start west of vertical cut X with an initially white east half-plane from X
onward. Let a second cut Y be strictly east of X. At a time when the ant is
east of both cuts, compare the two finite lists of east-entry heights x+y
(measured at the arrival cell just after crossing). Equal lists certify a translating diagonal
tail with displacement (Y-X, X-Y), periodic reads, and start plus one full
period no later than the observation horizon.

The proof replays completed east excursions and compares the two newest
entry states. The finite segment between those entries stays east of X;
its comparison with the later entry propagates this guard indefinitely. No
future strip confinement, eventual escape, or finite initial support is
assumed; only the specified initial east half-plane must be white. This is
a sufficient test, not a claim that every initial state exhibits a match.

Verify using Lean 4.36.0:
`bash artifact/dot-2026-12-12-passage/check.sh`.

The generalized `finite_passage_shift` also accepts independently centered
lists. The stack at X subtracts H, the stack at Y subtracts J. Equal centered
lists certify drift (Y-X, J-H-(Y-X)). Setting H=J gives the diagonal case.
