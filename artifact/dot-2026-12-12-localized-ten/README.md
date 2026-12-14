# Local ten-row barriers and eleven transverse residues

Namespace `LangtonsAnt.AxialTen.Local`. This packet strengthens the
geometric use of the existing certified 20-by-10 table; no new
search or large reduction is used.

Start west of column X and reach x ≥ X+21 by time n. Let t be the
last query before the **first** such reach, at (X+20,y). Then:

* `face`: for **each** ten-row interval containing y, at least one
  query in columns X,…,X+20 up through time t lies on one of its two
  immediately neighboring rows, or is a site in that interval that
  was black at time zero. Arbitrarily remote lateral motion cannot
  discharge this local obligation.
* `face_residues`: for every r there is a query by t in the same
  columns and within ten rows of y whose row is r modulo 11 or whose
  site was initially black.
* `fresh_residues`: when all queried cells in the slab before n were
  initially white, every residue modulo 11 occurs there within ten
  rows of y. The common center is chosen before the residue.
  `fresh_card` gives the cardinality form: a list covering the visited
  rows in the slab has length at least eleven, even if nonconsecutive.

No board hypothesis outside these queried sites is needed. There is
no claim that the rows are visited simultaneously or that a contiguous
eleven-row strip is eventually followed.

## Why the aperture is local

The checked table already supports arbitrary returns from the west.
`Park` keeps only the relevant seam and suffix board witnesses while
the ant is west of the aperture **or** outside its ten rows. Flips
there preserve these witnesses. If the two immediate flank rows are
avoided east of the mouth, the parked ant can activate the aperture
only from the west. During activity the existing one- and two-query
progress rules apply. This gives `local_barrier` without confining
the entire path transversely. `trigger` makes the initial-color cost
local by query replay.

For a residue r different from y modulo 11, put k=(y−r) mod 11.
The aperture starting at y−k+1 contains y. Its two flanking rows
y−k and y−k+11 both represent r. The row y itself supplies the
remaining residue.

## Replay

Use Lean 4.36.0 and an absolute colon-separated path with `TenProof`
and its transitive dependencies, including the checked roster.

    sha256sum --check SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

The script checks four modules in a fresh directory with warnings fatal
and compares 17 public theorem reports with `axioms.txt`.
