# Finite spatial budgets for terminal and returning flights

A visit to a high column must pay for both the outward movement
and any return toward the final position. The alternating axes
give an exact endpoint correction for a finite time segment.

In a translating tail with period P, in any rotated coordinate,
every position in one period lies at most P/4 beyond the midpoint
of the period's endpoints. An earlier east-to-west return through
cut X is even more restricted: every reached column x satisfies
4(x−X)+2 < P. For a terminal east entry with horizontal displacement
three and P≤134, the first full period never goes beyond X+35.

These are necessary geometric budgets for a bounded replay, not an
exclusion of any new candidate period.

Run `bash check.sh <precompiled-LEAN_PATH>` with Lean 4.36.0
and compiled `PeriodicTerminal`.
