# A compact terminal tile for drift (3,y) through period 134

For any positive period P ≤ 134 and any integer y, the following are
equivalent:

* A finite-support Langton-ant orbit has a translating tail of period P
  with displacement (3,y).
* Some 13 × 95 Boolean patch passes `verifyPatch` from the origin facing
  east. The checker reads only one period, including its endpoint.

This is an exact finite-witness criterion, **not an exhaustive search**
of the patches. No strip bound or initial choice of y is required. Nor is
the 13 × 95 rectangle claimed to be minimal. The tighter support condition
`LightTerminal.ink_window` is available for further pruning.

## Why a small eastern board suffices

The three counts of east-arrival phases by target column modulo three
sum to (P+6)/4, at most 35. In any three consecutive columns there is
one X with phase count a ≤ 11 and a+f ≤ 23, where f counts the
predecessor residue. If only one count is at most eleven, the next is
at least twelve; otherwise take the second of two adjacent small counts.

Far enough out, actual entry totals at X, X+2 and X+5 are a, f and f.
Before a later return west of X, reserve one future entry at each of
these cuts. The two disjoint 42-clock charges can contribute at most
max(f−12,0), so the charged total is at most ten. The 42-clock
transfer therefore forbids reaching X+13. The first whole period
starting at the final east entry stays between X and X+15, by shifting
the preceding period forward by three columns.

The full eastern board translates after one period: the initial far
half-plane was white and every flip has a translated counterpart.
Conversely, a period staying in the half-plane whose endpoint matches
both the pose and the translated eastern colors lifts to all future
periods by the step rule. Arbitrary changes to the western board do
not affect this certificate.

All initially visible ink at this final launch is in X through X+12
and was touched within the preceding five periods. Its color at r is
also the XOR of the period's visit parities at r+v, ..., r+5v. Indeed,
apply the board translation identity five times; the final initial-board
term lies past X+12. Thus a black cell has a witness at a later shift
j in {1,...,5}. In coordinates relative to the launch, such a point
(x,z) satisfies

    0 ≤ x,   x+3j ≤ 15,   −P ≤ 4z+(4j−2)y ≤ P.

The last bound follows by projecting the terminal period on both
vertical directions. The 42-clock forces |y| ≤ 3, hence |z| ≤ 47.
After translating the launch to the origin, reset the western board
to white. This gives a 13 × 95 patch. The verifier tests every possible
mismatch: it compares the initial support box and all preimages of the
endpoint's possible black cells, including the period's visits.

## API and checking

Namespace `LangtonsAnt.FreshPieces`. Modules:

* `TerminalCap`: `far_light_terminal`, `light_return_cap`.
* `TerminalMirror`: `far_mirror`, `EasternTile.highway`, `LightTerminal.ink`.
* `TerminalRay`: `LightTerminal.ray_five`, `LightTerminal.ink_window`.
* `TerminalCompact`: `three_column_patch_iff`.
* `TerminalVerify`: `verifyPatch_iff`, `three_column_finite_iff`.

Run `bash check.sh <LEAN_PATH>` with the absolute colon-separated paths
to precompiled `Profile126` (the version with `four_mul_phase_mass`),
`PeriodicTerminal`, `FlightBudget`, `AxisTenSpeed`, `PeriodicWord` and
their dependencies. Lean 4.36.0; one thread. The nine-entry capture
checker is not needed.
