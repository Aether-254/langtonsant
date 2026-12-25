# Fewer than 12 black squares?

Question: is there a start of Langton's ant with 11 or fewer black squares that never builds a highway?
Known: 12 works (Peiyuan Cai; offroad-ant), every larger number works, 0 to 3 always end on the highway.

**We did not find one with 11 or fewer.** Nothing here proves that 11 is impossible. All results are from programs that are
not formally verified. White: turn right. Black: turn left. The ant starts at (0, 0) facing north, x east, y north.

"EXHAUSTIVE" below means: every board in the stated finite window was run and every one was decided.
"SAMPLED" means: random trials only.

## 1. Eight more starts with 12 squares

[data/twelve.json](https://github.com/nasqret/langton/blob/main/data/twelve.json) lists 43 starts with 12 squares. We found 8 more (`twelve_new.txt`; all 51 are in
`twelve_boards.txt`). Each of the 51 passes the finite proof check `tools/fold.py` of nasqret/langton and a separate
set-of-cells run (`check.py`: 60,000 steps, no period 104, all 12 squares are read).

Fifty of the 51 are built from three independent choices around the same six squares
(-2,1) (1,9) (2,-3) (2,0) (9,-2) (9,4):

| part | choices |
|---|---|
| south (2 squares) | (4,-12) (5,-12) *or* (2,-11) (3,-10) |
| east (1 square) | (11,-1) *or* (16,-3) |
| north (3 squares) | 13 triples, see `twelve_boards.txt` |

All 4 combinations of south and east work with 12 of the triples. The triple (1,11) (3,12) (4,11) works only with the second
south pair. That makes 4 * 12 + 2 = 50. The last start has one south square (3,-10) and four north squares.
So 11 needs a cheaper part or a different core.

## 2. Complete searches near the 12-square starts (EXHAUSTIVE in the window)

Window for an added square: every square that the changed ant reads before its highway is found (the exact 104-step
highway test needs at least 3 full periods) and in 5 more periods. A square that is never read changes nothing, so it can be
left out. Squares that the ant would only meet later on its highway are **not** covered. The start pose is fixed.
Runs that were not decided in 100,000 steps were run again for up to 1,500,000 steps; all of them reached the highway.

| search | boards run | undecided after 100,000, then all on the highway | spirals |
|---|---:|---:|---|
| all 51 starts: 1 square away, 1 added (closed under this move) | 668,098 + 116,769 | 855 | the 51 starts, no more; none with 11 |
| **all 51 starts: 2 away, 1 added (= 11 squares)** | 2,538,614 | 1,187 | **none** |
| core + one triple in the north (9 squares), + any 2: triple (1,13) (4,12) (6,18) | 1,106,853 | see next row | **none** |
| the same, triple (2,16) (4,10) (6,22) | 1,504,723 | 3,174 for both | **none** |
| core + south (4,-12) (5,-12) + east (11,-1) (9 squares), + any 2 | 2,490,284 | 5,070 | **none** |
| the same with east (16,-3) | 2,437,336 | 3,604 | **none** |
| core + south (2,-11) (3,-10) + east (11,-1), + any 2 | 2,469,282 | 8,645 | **none** |
| the same with east (16,-3) | 2,389,859 | 7,563 | **none** |
| the 77 starts with 13 squares in `thirteen_boards.txt`: 2 away, 1 added | 4,335,934 | 4,391 | 19, all among the 51 starts |
| control: core + south + east + (4,12) (10 squares), + any 2 | 1,024,181 | 1,364 | 8, exactly the 8 known ones |
| control: four 13-square starts, 2 away, 1 added | 336,328 | not run longer (261) | 16 of the 51 starts found again |

The control "+ any 2" shows that for this south and east part the north triples containing (4,12) are complete in the window.
So in this window no two squares can do the job of the three north squares, for any of the 4 south and east parts. For the
south and east part (3 squares) the same was checked with only 2 of the 13 north triples.

## 3. Running spiral states backwards (EXHAUSTIVE in the window)

`turns.rs`: flipping a square in a spiral state changes its past only from the last visit of that square. So "all states of the
orbit with a flipped square" is the same as "walk back and take one wrong turn". We take each of the 51 starts, go to
the last time its board has at most 70 squares, walk back, and allow up to 2 wrong turns at any moments. A past is followed until its
board has more than 70 squares (no past was cut by the step limit). Pasts that would come back down from more than 70 are not seen.

| result for 51 starts, up to 2 wrong turns | |
|---|---:|
| pasts walked | 9,392,854 |
| different boards with at most 12 squares met | 255 |
| of these, run forward: spirals | 51 (the starts themselves) |
| with 11 or fewer | 0 |

So a changed past almost never becomes small: about 1 in 37,000 gives a board with at most 12. Changing a small start and running it
*forwards* is much better (next table).

## 4. Random walks among spiral starts (SAMPLED)

`walk.rs` removes 0 to 3 squares and adds 0 to 2, and keeps the board if it still draws 150 wall pieces (about 12,000 steps).
Such a board can still hit a far square later, so all kept boards of sizes above 12 were run for 1,000,000 steps (300,000 where noted); "spiral-like" = no highway
by then and still drawing walls. That is OBSERVED, not proved.

| start family | size limit | runs | spiral-like boards by size | smaller than the seed? |
|---|---:|---:|---|---|
| the 51 starts with 12 | 14 | 9,048,399 (420 s) + an earlier 60 s run | 13: 1,290; 14: 5,161 (only 300,000 steps for the long run) | no |
| the 15-square start | 18 | 3,332,947 (200 s) | 15: 1; 16: 36; 17: 299; 18: 109 | no |
| Naskręcki's 18 | 21 | 3,757,774 (200 s) | 18: 1; 19: 36; 20: 336; 21: 241 | no |
| blueprint202609's 19 | 22 | 3,858,696 (200 s) | 19: 6; 20: 442; 21: 5,253; 22: 2,049 (only 300,000 steps) | no |

* 58 random boards with 13 or 14 squares and all boards in
  `thirteen_boards.txt` were given to `tools/fold.py`: every one passed.
* **The six core squares never changed**: all 6,451 boards with 13 or 14 squares contain them. In the same way every board kept
  from the 15- and the 18-square start still contains all its first 15 or 18 squares. The 19-square start does change: we found
  6 starts with 19 squares, the old one included (`nineteen_new.txt`: all pass fold.py).
* Of the 1,290 boards with 13 squares 1,213 are one of the 51 starts plus one square. The other 77 are in `thirteen_boards.txt`.
* EXHAUSTIVE for these lists: any 2 squares taken from the 1,290 boards with 13 (100,620 runs) and any 3 taken from the 5,161 boards
  with 14 (1,878,604 runs) always give the highway. Control: any 2 taken from 300 of the 14s give back 28 of the 51 starts.
* EXHAUSTIVE, window as in section 2: 2 away and 1 added for the 15- and the 18-square start (207,721 boards): no spiral.

Hit rates of the moves in the long 12-square walk (runs, still a spiral after about 12,000 steps):

| away, added | runs | spirals | rate |
|---|---:|---:|---:|
| 1, 0 | 1,090,929 | 22,901 | 2.1 % |
| 0, 1 | 1,047,142 | 23,795 | 2.3 % |
| 1, 1 | 4,547,523 | 27,207 | 0.6 % |
| 2, 0 | 273,468 | 97 | 0.04 % |
| 2, 1 | 1,090,673 | 146 | 0.013 % |
| 2, 2 | 544,229 | 20 | 0.004 % |
| 3, 1 | 182,119 | 3 | 0.002 % |
| 3, 2 | 272,316 | 0 | |

## 5. Searching from nothing: failed its own control (SAMPLED)

`anneal.rs`: simulated annealing over starts with at most K squares; the goal was to see as many wall pieces (64 turns of the wall word) as
possible before the highway. It found **no spiral at all** in these runs: K = 14 (1.7 million runs), K = 16 (3.4 million), K = 20 (2.6 million), K = 40 and 80
(0.5 million each). Even with the six core squares given it missed all 51 known starts for K = 12 (1.9 million runs), and found
nothing for K = 14 (1.0 million) and K = 11 (1.2 million). So this method says nothing about 11, and the wall count is a poor guide.

## Limits

* All complete searches stay near known starts. A start with 11 squares and a different core is not excluded by anything here.
* Not covered: squares met only later than 5 periods on the highway of the changed board; removing 3 squares and adding 2 except for the bases listed.
* We did not try L, T, plus or notched spirals, spirals with joints, or more than 2 wrong turns on all 51 starts. (3 wrong turns were tried
  only for Cai's start: 5,626,339 pasts, limits 50 squares and 800 steps: nothing with 11.)
* A first try of the long 12-square walk was stopped by accident after 13 s; it is not used here.
* The runs with a time limit do not repeat exactly on another computer.

## Files and how to run

`ant.rs` fast ant (exact highway test, wall count, three ants at once); `near.rs`, `pairs.rs`, `turns.rs`, `walk.rs`, `anneal.rs`, `resolve.rs`
programs (the first comment gives the arguments); `check.py` the independent check. `orbits.rs` is an earlier mix of `turns` and `walk`.

```
rustc -O -C target-cpu=native -A warnings near.rs -o /tmp/near          # the same for the others
awk '{print 12, $0}' twelve_boards.txt > /tmp/b.txt
/tmp/near 1 1 5 3600 0 /tmp/b.txt /tmp/n11.txt                          # closed under one swap: 51 starts
/tmp/near 2 1 5 3600 0 /tmp/b.txt /tmp/n21.txt                          # none with 11
/tmp/turns 12 2 70 1500 0 600 /tmp/b.txt /tmp/t.txt
mkdir -p /tmp/big; sed 's/usize = 1024;/usize = 4096;/' ant.rs > /tmp/big/ant.rs; cp resolve.rs /tmp/big; rustc -O /tmp/big/resolve.rs -o /tmp/resolve
/tmp/resolve 1500000 /tmp/n21.txt.unresolved /tmp/r.txt                 # all undecided boards reach the highway
LANGTON=<clone of nasqret/langton> python3 check.py twelve_boards.txt
```
