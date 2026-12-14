# Local witnesses and positive lower support density for every residue

The two-sided extension of the localized ten-row barrier removes the
launch-direction and first-passage assumptions from the **local**
statement. It uses the checked 20-by-10 table, not a new search.

## Local statement on every board

Fix a query at time n, position (x,y), and **any** ten consecutive rows
containing y. `LangtonsAnt.AxialTen.Local.payment` gives either

* the start in those rows and columns x−21,…,x+21, or
* a strictly earlier query in those columns, either at one of the two
  immediately flanking rows or at an initially black site in the
  chosen ten rows.

`nearby` uses all ten choices of row aperture. Unless the start or
an initially black earlier query is in the 43-by-19 centered box,
all ten other y residues modulo 11 have already occurred within
21 columns and ten rows of (x,y). With the corresponding start and
color exclusions on the 43-by-43 square, `both_axes` gives all eleven
residues **separately on each axis** by time n. It does not assert
occurrence of all 121 ordered residue pairs.

Why the two-sided argument works: park the table's seam witness not
only during motion west of or laterally outside the rectangle but also
during motion strictly past its target face. Until that face is entered
from behind, all such motion is independent of the protected channel.
If the central face had a first unpaid arrival, the western certificate
forces arrival from the east. A 180-degree rotation forces arrival
from the west at the very same step.

## Counting distinct queried sites, not elapsed time

Namespace `LangtonsAnt.Picket`. At a prefix n count each position at
times 0,…,n−1 just once. Let T be the total, M the number initially
black (`ink`), and K the number outside S (`Bent.exterior`). Here **M
may overlap K**.

`Admissible S` means that after one rotation by a multiple of 90 degrees,
each point of S admits some ten-row aperture containing it whose two
flanking rows have no sites of S within 21 columns to either side.
This is a pointwise condition, not a bound on the total number of
channels. The aperture can depend on the point.

On any board, `local_bound` gives

    T ≤ 861 K + 817 (M+1).

Each exterior query covers itself and at most 43·20 sites in its
flanking neighborhood. Each initially black query and the start
cover at most 43·19 sites. No disjointness of these neighborhoods is
assumed. `range_cover` also accepts arbitrary covers instead of the
exact lists.

For a finite-support board and every rational r/d with 861 r < d,
`support_density` gives r T ≤ d K eventually **uniformly in S**, even
if S is selected after seeing the prefix. `robust_density` gives an
analogous result on any board with K+M. This is not a bound on the
fraction of time spent outside a set.

In particular the complement of any chosen row residue or column
residue modulo 11 qualifies. `residue_bound`, `residue_density` and
`residue_divergence` give the finite bound, the eventual fraction and
unboundedness of the corresponding counts (`hits`). A single threshold
works for all eleven residues on both axes. No unboundedness or drift
in any individual coordinate is assumed.

## Replay

Use Lean 4.36.0 and an absolute colon-separated path containing
`MultiGuard`, `BentDensity` and all dependencies, including the
certified ten-row table.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks seven modules in a fresh directory with warnings fatal
and compares 22 public theorem reports with `axioms.txt`.
