# From a paired diagonal control table to strip capture

This Lean packet proves a **conditional** reduction. It does not assert
that a `Control q` table exists.

`FourteenReturnMode` proves first arrival, the launch height/label, and
the allowed change of label after a west excursion. A direct odd
launch must be the first step from the returning white porch.
`FourteenCorner` and the subsequent observer modules prove the
relative geometry and transfer of two twelve-cell western observers.
`FourteenCapture.capture_budget` combines a specified control table
with the verified physical replay. It uses time remaining to the far
fence as the induction measure, so zero projection is permitted.

`Control.captured_fifteen (in FourteenClosure)` converts any checked
`Control q` into standard capture for finite-support trajectories that
eventually fit in a diagonal strip of span at most 15. It first
removes the forbidden vertical rim to obtain aligned span 14, then
handles either longitudinal escape direction and either diagonal
orientation. The finite control certificate is not part of this packet.

With Lean 4.36.0, set an absolute prerequisite search path containing
the compiled fourteen-seed packet, SpanThirteenConsequences, and
DiagonalStripExactClassification, with transitive dependencies. Run

    bash check.sh "$LEAN_PATH"
