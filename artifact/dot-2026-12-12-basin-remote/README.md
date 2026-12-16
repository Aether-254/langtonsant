# Recurrent columns and remote axial separations

Import `BasinGridRemote`, namespace `LangtonsAnt.Basin.Grid`.
The three modules extend the symbolic Grid packet.

## Recurrent geometry (arbitrary initial coloring)

Write `Hot s p` for a **fixed** site visited arbitrarily late.
There are three mutually exclusive cases:

* There are no recurrent sites.
* Some fixed column has recurrent sites of arbitrarily high
  y-coordinate (`Tower`).
* Some horizontal line is the exact highest recurrent level of
  **every** column (`Ridge`). In particular each of its sites is
  recurrent, and no site strictly above it is recurrent.

`Hot.dichotomy`, `Hot.ridge_iff`, `Ridge.no_tower` and
`nowhere_iff` state the split, including the no-recurrence case.
The height bound excluding a tower may depend on the column and
does not require a common bound in advance. Empty columns are
allowed at the outset. A recurrent site with no recurrent north
neighbor must have recurrent east *and* west neighbors. Otherwise
all late visits impose the same corner and the same read color, in
conflict with toggling. Each nonempty bounded column has a top; its
two neighbors at that height are recurrent. Taking the neighboring
top and applying the reverse inequality proves equal heights.
Induction in both directions also rules out an intervening empty
column.

`Hot.separated` therefore gives two recurrent sites on a common
axis line with the separation and the sums of the two coordinates
as large as prescribed. It does not assert constant presence on
that line or rule out excursions past the set of recurrent points.
No eight-rate table or finite support is needed for these results.

## Outside a prescribed finite set

`outside o hf F T` assumes **`o : Basin.Oct.Checked`** and
`hf : FiniteSupport s.board`. It gives **T ≤ i < j** with both
head positions outside the list F and separated by at least eight
on the same horizontal or vertical line. If a recurrent site exists,
use `Hot.outside` directly, choosing a rightward pair on the ridge or
an upward pair in the tower. Otherwise the list is eventually avoided,
and the symbolic `Grid.after` applies on that tail. The statement
does not supply a deadline for i or j or a translation guarantee.

Use Lean 4.36.0. From the repository root run
`bash path/to/check.sh .`, or use `--direct` with `BasinGridHot`,
`BasinGridReport` and their dependencies already on LEAN_PATH.
The packet verifies its source manifest and audits all theorems.
