# A certified transverse excursion at a fresh axial window

A crossing of an initially all-white 8×8 window from its west side to its
east side forces an earlier exit in the transverse direction while its
column is still inside the window. The initial board outside the window
is unrestricted. The finite checker allows arbitrary valid re-entries.

For finite-support boards this gives an axial spreading obstruction on all
sufficiently far fresh crossings, excludes confinement of any time tail to
eight adjacent horizontal rows or vertical columns, and gives a minimum
period 32 for nonzero translating axial tails. It does not exclude all
axial tails or prove eventual escape.

The Python generator is optional: Lean checks the resulting finite mask
tables without trusting the generator. Verify with Lean 4.36.0:
`bash artifact/dot-2026-12-12-axial/check.sh`.
