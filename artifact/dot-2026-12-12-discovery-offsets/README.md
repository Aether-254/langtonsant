# The first six optimal offsets

Import `SnowOffsets`, namespace `LangtonsAnt.Oblique.Clock.Snow.Offsets`.
For natural B,k, `Hit B k` says that some duplicate-free finite
initial board with B black sites attains the time/volume pair

    n + 11 k = 8 B + 3,    V(n) + 7 k = 6 B + 4,

where V counts distinct sites queried at times [0,n).

* `first_six`: for k=0,1,2,3,4,5 and **all** B, Hit B k holds
  exactly when 2k<B.
* `twelve`: for each 1≤B≤12 these are **all** pairs attaining
  the maximum of 11 V(n)−7 n. The case B=0 has its separate
  unique pair (8,7) by `Center.blank`.
* This packet gives no all-offset sufficiency theorem for B>12.

## Witnesses

After the first five blank-board queries there are four distinct
sites. Five literal fresh strokes are checked for disjointness,
length and mark counts. The first three end at a usable LRRR cue;
the third also clears the line F=2 in its moving frame.
Appending straight joints handles all remaining mark budgets at
the first four offsets. At the fourth and fifth positive offsets
the two smallest witnesses are literal strokes (B=9 and B=11).
For greater B append an elbow or terminal half-turn to a cleared
third-offset start. Both final joints revisit their first two
sites and no others. The construction uses `SnowPlay` to realize
each experiment on an actual fixed finite initial board.

Run `bash check.sh` for manifest verification, Lean 4.36.0
replay and the axiom audit.
