# A linear revisit correction to the all-fresh square bound

Import `SnowErased`. Namespace
`LangtonsAnt.Oblique.Clock.Snow.Winding.Erased`.

For any initial board and N≥0, let V be the number of distinct
sites queried at times [0,N), and R=N−V. Write H for the number
of white reads, **including** repeat reads. Write W for the
number of distinct initially white sites queried, counting each
only once. The final position at N is not included. With positive
part denoted by (·)₊, this gives:

* `read_colors`: (|2H−N|−4R)₊² ≤ 4V+24;
* `first_colors`: (|2W−V|−5R)₊² ≤ 4V+24;
* `ink`, `finite`: (V−2B−5R−2)₊² ≤ 8B+20R+28 when B covers the
  initial black sites seen in the prefix. The initial total count
  suffices on a finite board. Extra or duplicate entries are allowed.

These conclusions are independent of the multiplicative
(K=R+1) bounds in discovery-stream. In particular the erasure
correction stays linear in R with only a single square-root term.

## Why a signed correction is needed

For abstract alternating-axis paths, `Path.plain` first gives the
conservative absolute loss ≤8R. The discovery-loop seam formula
alone cannot just replace 8 by 4: the two retuned bits may together
change the net turn by ±4 in addition to the removed loop's ±4.

To bound *positive* turning, track adjacent pairs of white signs
on each site's own query subsequence. Erasure need not preserve
the ant's alternating colors, so these defects must remain part
of the inductive statement. At the first repeat:

* An extra +4 seam correction uses up a white–white pair. A −4
  correction can offset an introduced pair.
* If the outgoing directions agree there is no seam correction.
  Introducing a new pair requires a later visit. In particular
  the successor of the repeat is queried, and that successor
  was also visited right after the erased first occurrence.
  This second repeat is no longer charged in the retained path.

`Knot.compensate` and `Knot.signed_step` prove this bookkeeping.
The initial defect vanishes on every physical trajectory, by
the flip at one visit and an unchanged board entry until the next.
Reflecting the path and complementing the read bits controls the
negative sum. This is a path symmetry, not a claim that the
retained path is the orbit of an ant on the same board.

The simple survivor has at most V queries. Apply
`Compass.absolute` once, then allow a unit of difference for each
discarded repeat when changing from all reads to first reads.

Run `bash check.sh` for strict replay and axiom comparison.
