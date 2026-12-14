# Consecutive projections and arbitrary arrays of omitted levels

## A pointwise result with no initial-board restriction

`LangtonsAnt.AxialTen.Clip.payment` extends the two-sided aperture
lemma to **every height 1 through 10**, without certifying a new table.
Fix a position (x,y) at time n and any chosen interval of H such rows
containing y. Either the start lies in those rows and columns x−21
through x+21, or a strictly earlier query in those columns is on an
immediately neighboring row or on a site in the chosen rows that was
black on the initial board.

For the western obstruction use a **shadow board**: keep the board
west of the launch line, and in the real aperture up through the target
column. All padded rows and other hidden cells remain white. On visible
queries the update commutes with this masking; on hidden queries the
masked board does not change. A parked table witness therefore survives
arbitrary unrelated excursions, even through the padded rows. Rotation
by 180 degrees rules out an unpaid first entry from the other side.

`levels` starts at H=1 and grows the interval one row at a time around
the *same* center. Provided neither the start nor any earlier query at
an initially black cell lies within 21 columns and 9 rows of the center,
`eleven` gives eleven **consecutive** row coordinates, including y,
already queried within 21 columns and 10 rows of the center. The ten
levels other than y have strictly earlier witnesses. They need not come
from one uninterrupted crossing. Applying this in two orientations,
`both_axes` gives two intervals of eleven consecutive levels in the same
43-by-43 square under the corresponding exclusions for that square.
These are separate coordinate projections, not a rectangle of 121 hits.

## A uniform density bound for distinct sites

In namespace `LangtonsAnt.Picket.Mesh`, a set S is `Admissible` if,
after one rotation by a multiple of 90 degrees, the following holds.
For every p in S and every interval of eleven rows containing its row,
at least one row of that interval is missing from S across the 43
columns centered at p. The missing row may depend on p and the interval.
This strictly extends the earlier fixed ten-row aperture class:
`includes` proves inclusion; `strict` separates the classes by odd rows.

In the first n queries, let T count all distinct queried cells, K the
distinct cells outside S, and M all distinct initially black queried
cells (possibly overlapping K). On any board, `local_bound` gives

    T ≤ 861 K + 817 (M+1).

Every retained cell is within the earlier 43-by-19 neighborhoods of the
start or a seed, or its eleven consecutive levels witness an exterior
cell on a different row within 21 columns and 10 rows. As before, each
such exterior cell covers itself and at most 43·20 other sites.

In particular, select **any** set D of integers intersecting each
interval of eleven consecutive integers (`Spaced D 11`). Setting K to
the distinct sites on columns indexed by D, or separately on rows
indexed by D, satisfies the same bound (`site_bound`). No periodicity
is required. On a finite-support board, every rational r/d with
861 r < d gives r T ≤ d K eventually, with one prefix threshold
uniform in D and on both axes (`uniform`), including every residue of
every modulus 1 through 11 (`moduli`). There is no claim of positive
density in *time*.

## Replay

Use Lean 4.36.0 and an absolute colon-separated path containing
`MoatDensity` with the public covering helpers and its dependencies
(including `MoatLocal`, `MultiPark` and the checked ten-row table).

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script builds seven modules in a new directory with warnings fatal
and compares all 33 public theorem reports with the
provided audit.
