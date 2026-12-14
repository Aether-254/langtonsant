# Pressure at a paired diagonal interface

Lean 4.36.0, using the paired diagonal ledger and the common core.
Run `./check.sh` with the prerequisite modules on `LEAN_PATH`.

Under the paired-passage hypotheses, `Advance.interior` places each first
record at level L+2 on an east crossing with index 1 ≤ i < r, without an
additional starting margin. With the stronger starting margin λ(start) < L−2,
if the east-crossing bound E = 3r−1 is attained, `Advance.maximal` forces
a full prior state at n−3, a white east launch, a black throat, and an east
record at index 2 ≤ i < r. `Advance.span14_maximal` applies this to span 14
with starting height in [4,12]. `Advance.maximal_locked` also forces the
neighboring western floor and roof to be black and both outside porches
to be white at the indicated cut. `Passage.roof_origin` and
`Passage.roof_cascade` constrain where these boundary colors can originate.

These are necessary local conditions, not a proof of capture at span 14.
The included axiom audit uses only ordinary Lean axioms.
