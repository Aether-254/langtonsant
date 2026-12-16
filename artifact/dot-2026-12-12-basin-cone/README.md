# Two signed edge tests for a nine-unit axial gap

Import `BasinConeReport`, namespace `LangtonsAnt.Basin.Cone`.

**This packet is a conditional reduction.** It has two independent
inputs `Closed 8 false` and `Closed 8 true`; equivalently
`Checked := ∀ q, Closed 8 q`. It supplies the geometry, interpreter
and soundness proof but **not** the two finite trees. Neither an
`Oct.Checked` table nor any form of translating tail is a premise.
The symbolic Oct library supplies its rectangular coordinates,
positive footprint invariant and exact lookup tree.

## Statements

* `Law` says that on a finite initial support with unbounded east
  coordinate and vertical diameter at most eight in each column, for
  either sign q there is A such that for every x≥A and every occupied
  signed height y at x+1, some occupied signed height at x is ≤y+2.
  Occupation means an actual pose anywhere in the full run. The upper
  sign reverses the height coordinate, not the turn rule.
* `signed low high` supplies this law from the two tests.
  `Law.after` and `Law.outside` separate the geometric argument from
  those particular tests.
* `Checked.outside tab hf F T` gives times T ≤ i < j with both head
  positions outside a prescribed finite list F, on one common row or
  column, at distance **at least nine** along that line. It assumes
  `tab : Checked`, `hf : FiniteSupport s.board`. `Checked.after`
  drops the exclusion list. There is no waiting-time bound, and the
  sites need not be consecutive along the line or in time.

## Why an edge determines a cone

On a fresh column, the first turn at a point missing both its signed
lower and west neighbors fixes a checkerboard tag. Missing the upper
and east neighbors gives the same tag. If a signed level z at x+1 has
no predecessor at height ≤z+1 in x, the law forces z+2 at x. It also
rules out z−1 at x+1. Thus (x+1,z) is tagged. The point (x,z+2)
cannot share the tag, so the preceding column has height z+2 too.
If this two-column step would run beyond the left endpoint, use
the other missing corner instead: height z+10 at x would force a
forbidden tag. Induction gives x+y ≤ t+z+8 whenever x≤t are beyond
the cut, with y,z any occupied signed heights there.

If all rows and columns have diameter at most eight, quarter-turn to
an unbounded east direction. Some sign q gives occupied points with
x and −y simultaneously arbitrarily large: each fixed finite set of
rows has bounded first coordinate. In the transverse frame use a real
quarter turn and the **opposite** sign, sending (x,y) to (−y,−x)
in signed coordinates. The same one-sided inequality now bounds the
diagonal levels of a cofinal set from above. Comparing any east point
with a farther member bounds *every* such level from above. An attained
maximum and the forward inequality put all columns beyond that one
in a fixed band of span eight. `Grid.east_final` establishes actual
eventual confinement, not just spatial cofinality, contradicted by
`WhiteBarrier.escapes_ten_levels`. The outside-list statement uses
`Grid.Hot.separated` in the recurrent case; otherwise that list is
eventually avoided.

## What the two tests check

Failure of the law gives a lowest signed height y at a far fresh cut
X, with all occupied heights at X−1 at least y+3. In physical local
coordinates, column X must lie in [0,8]. The lower case permits east
entries at 4,6,8 only; the upper at 1,3,5 only. These are consequences
of the first white corner, not a boundary condition on arbitrary
starting poses. A table row contains an exact ink mask, a mask of
known prefix queries and one bound/witness per entry. A launch may
only return west to another listed row, violate the cut or west gate,
or exhibit another queried site in that column more than eight units
from the current pose. Ink changes are exact for the full half-plane;
the positive query witness may precede the current launch. No lateral
ordering or coverage of hypothetical masks is trusted. All monitored
steps occur before reaching X+12; arbitrary moves to the west preserve
the invariant. This is implemented by `Closed.reject` and
`Closed.near`.

## Reproduction

Use Lean 4.36.0. From the repository root run `bash path/to/check.sh .`,
or use `--direct` with `BasinGridSlab`, `BasinGridRows`,
`BasinGridEscape`, `BasinGridRemote`, `BasinOctTree`,
`BP162SharpWidth` and their dependencies in LEAN_PATH.
All nine modules are rebuilt and every theorem audited.
