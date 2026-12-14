# Eleven units at two-lane diagonal seams

The entry module is `ShoreCertified`. For a consistent cyclic word of
period P, drift (2,−2), and x+y span W,

    11 W + 64 ≤ 2 P.

This strengthens the unrounded bound 16 W + 112 ≤ 3 P for W > 32.
The older bounds still apply, in particular at narrow widths.
`LangtonsAnt.RankPorts.TwinWall.shore_flank` is the consistent-word
theorem. `shore_profile` describes a finite-support translating tail
whose two displacement coordinates have absolute value two, using
the appropriate signed transverse span; `shore_flank_difference`
bounds differences between any two phases of that tail. These are
necessary conditions, with no claim of equality or existence.

## Proof

* The stable rank of a white read left unmatched on a low odd row
  is maximal in its translation class. In the two-lane score 2i−Px
  any two ordered phases of one class have gap at least eight.
  A gap of exactly eight forces opposite colors. This also applies
  in the middle row, even when a strand crosses the period seam.
* For two transits in the same lane the opposite lane contains at
  most one phase. The paired shape constraints from Pressure thus
  give a lower bound on the traffic at the next cut. Full
  concentration gives a stronger bound in the opposite odd row.
* For one spare phase from each of two adjacent odd rows, a strand
  returning to the same middle position after four steps forces a
  color change. If both matched whites point into the seam from
  one common-lane row, all four core labels there also have common
  parity along each strand. Four small kernel-reduced checks test
  the position of the singleton matched white on the other side.
  Each check covers all orders and all splits of five labels. No
  external table generator, sampled orbit, or native reduction is
  needed. With no matched whites facing the seam, a separate
  two-label check forces one spare per strand. Their combined
  score advance is inconsistent with being last in their classes
  when the two transits are in distinct lanes on both rows.
* The directional fee table, combined with the existing Ray and
  Tide seam bounds, closes all deficits: each intervening seam
  earns at least 11, and both faces together cost at most twice
  the odd-row visit count. Truncating the fees at nine preserves
  the seam bound. Combining with the certified first nine-cut
  charges of 37 and 32 at the walls gives the stated inequality.
* `PressureWide` also gives wall-relative pressure lemmas for
  `WideWord`; in particular `four_pressure` forces the local cut
  profile [7..9, 3, 1, 1, 3, 7..9] around adjacent interior odd
  rows of four visits each, in either wall orientation.

## Replay

Run `LEAN_PATH="$prior_olean_paths" bash check.sh --direct` from this
directory, with the compiled prerequisites on the absolute search path.
The script checks the
manifest, imports the existing proof modules, compiles the new
files sequentially with warnings as errors and audits all public
theorems. Direct imports outside this packet are listed in the
script. The final high-level module loads prior certified data;
avoid a very small Lean memory limit on that import.
