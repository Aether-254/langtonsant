# Uniform Hamming-ball occupation through radius seven

Run `bash check.sh` here with Lean 4.36.0. The proof uses the
two new local column statements in the radius-four artifact's
`RailGate.lean`; its original public results still hold.

For any starting state and fixed reference board, **including boards
of infinite support**, count all times in a length-n prefix at which
the whole board differs from the reference on at most k cells.
The following absolute bounds are independent of n:

| k | bound | theorem in LangtonsAnt.Hamming |
|--:|------:|:--|
| 5 | 2,310,492,296 | `five_bound` |
| 6 | 4,140,402,194,944 | `six_bound` |
| 7 | 7,189,549,636,383,720 | `seven_bound` |

The large constants are not meant to be sharp. Restarting the ant
gives the same count bound for any finite window. `seven_finite`
excludes all radius-seven hits after some time, and
`escaping_difference_eight` yields at least eight discrepancies
outside any fixed finite list at **every sufficiently late time**.
The last hit time need not equal the count bound. No proof of
unboundedly growing pointwise distance or of highway entry is given.

## How the finite classification works

Work at a fixed head location and heading. Choose one hit (the
anchor); call its discrepant cells marks. A subsequent comparison
can use an earlier or a later hit. A stripe means a row or column.

1. The base list on each axis has at most eight coordinates from
   the anchor's marks and head. On every stripe away from that list
   the current discrepancy count is even, because the two poses
   coincide and the signed stripe law has cancelling head terms.
2. If an outermost column has one mark, separated from all the
   others by an empty column, compare any two such occurrences.
   The outer coordinate is fixed by stripe pairing, and the two
   ordinates differ by at most one by the ridge lemma. Thus three
   possible sites suffice per direction.
3. For an isolated pair in an outermost column on its own side
   of the head, the ridge lemma likewise forces a vertical domino
   except for two fixed extreme coordinates. Add these exceptions
   on both sides and pad the base list by one neighbor each way.
   Each enlarged axis list has size at most 28.
4. A mark in the enlarged product grid costs a smaller-radius ball,
   and a clear quadrant costs at most one hit per orientation.
   Otherwise, some axis has marks beyond its enlarged list on both
   sides of the head. One strict side has at most three marks. Its
   exterior column has exactly two by stripe parity. A third mark
   there can only be on the base list. If farther out, it is an
   isolated single; otherwise the exterior pair forms a **wing**.
5. A wing is an isolated outer domino with all other marks on that
   strict side restricted to base columns. Suppose neither row is
   a base row. Each row then needs a partner, so the four marks in
   those rows lie on the same strict vertical side of the head.
   The opposite vertical side has room for at most three marks.
   An occupied quadrant on that side and toward the original wing
   gives a mark on a base column, hence on a row outside the
   enlarged list. Apply the same argument with axes interchanged:
   this time it yields an isolated single or a wing labelled by a
   base coordinate. This is where the budget of seven is used.
6. There are at most 16 possible lower heights for a labelled
   wing and nine possible ranks of its outer coordinate among the
   base lines. At a fixed pose, side, height and rank, two different
   outer coordinates are impossible. At and beyond the inner of
   them only the two domino rows can have changed between visits.
   Quadrant domination confines visits **at that column** to those
   rows. The local two-row switch restores it after any visit
   beyond, contradicting the inner mark.
7. Thus one smaller-radius ball per class suffices. From a per-pose
   bound C at radius k−1, `Rails.through_seven` yields
   (28² + 2·(6 + 2·16·9))·C + 4 = 1372·C + 4 at radius k ≤ 7.
   Start with the 17,184 per-pose bound at radius four, then use
   at most 2·(k+2)² poses across all hits.
