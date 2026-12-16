# A genuine missing equality offset

Import `SnowFourteen`, namespace `LangtonsAnt.Oblique.Clock.Snow.Offsets`.
Let B be the exact number of initial marks and V(n) the number
of distinct sites queried at times [0,n). A candidate pair for
11 V(n) = 7 n + 10 B + 23 has the form

    n + 11 k = 8 B + 3,    V(n) + 7 k = 6 B + 4.

* `possible`: every realized pair satisfies 2k < B, and if k≥6
  the stronger 2k+2 ≤ B.
* `first_seven`: for k≤6 and arbitrary B these conditions are
  both necessary and sufficient. In particular `sixth_iff`
  realizes k=6 exactly for B≥14, not B=13.
* `fourteen`: for each 1≤B≤14 this is the full list of pairs.
  For larger B necessity is not an all-offset converse.
  The blank case instead has the pair (8,7) by `Center.blank`.

## Independent exclusion and construction

`SnowOne` uses the 132-row discovery table. A potential inequality
from every occupied row through the terminal time implies that
exact terminal equality forces each edge to be tight. Every
no-cue query must then be a first visit; every cue query is a
revisit with its forced reading. An independently kernel-checked
40-query obstruction rejects every such prefix using ≤1 revisit.
The scan starts at time zero with empty history, inserts the
current point only on taking its edge, and counts n−V(n) revisits.
For B=2k+1 the pair has one revisit and n=11+5k, excluding k≥6.
This argument works with an unrestricted initial board if its
white-and-total score attains equality.

`SnowBend` starts from the third short opening, optionally followed
by any number of straight blocks. At height F=1 only D=0,1 can
have been visited. A certified 23-query final joint can therefore
use D=3,4 at the same height. Its first two queries revisit and
the remaining 21 are fresh. The smallest example has B=14,
n=49, V=46.

Run `bash check.sh` for manifest verification, Lean 4.36.0 replay
and the axiom audit.
