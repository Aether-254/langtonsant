# Emitters: search by repair

A second search for a corner that keeps leaving joints on a wall (see [`../README.md`](../README.md)). **No emitter found.**

The earlier search flipped random squares and lost the ant in almost every trial. `repair.rs` works in a local model (two long walls of `V` and one corner). It changes a few squares near the corner. When the ant is lost, it also changes a square that the ant met for the first time shortly before, and keeps the change if the ant is lost later than before. Corners that become regular join the pool of starting corners. All changes are made before the first step.

A run that survives 13 laps is repeated for 92 laps. The program reports `INTEREST` if the corner needs more than 2 laps to repeat or sends out joints at two different times long after the last change, and `ODD` if no period up to 24 laps is seen.

## State

| | convex | concave | concave, second run | convex, second run |
|---|---|---|---|---|
| time, 6 threads | 45 minutes | 45 minutes | 90 minutes | 90 minutes |
| trials | 14,403,072 | 18,711,956 | 42,111,370 | 30,836,806 |
| ended in a known corner | 61,309 | 96,808 | 201,926 | 78,942 |
| new regular corner, repeats every lap | 1,774 | 1,531 | 1,609 | 2,037 |
| new regular corner, repeats every 2 laps | 4,562 | 6,950 | 14,318 | 5,193 |
| `INTEREST` or `ODD` | 0 | 0 | 0 | 0 |

Most trials lose the ant within 13 laps. The counts of regular corners include repetitions.

* `results/convex.log`, `results/concave.log`: the two runs. `results/convex_partial.log` is an earlier convex run, stopped by hand.
* `check.py`, which shares no code with the search, accepts all 579 different corners of the first two runs for 40 laps. They are of 283 kinds, and 256 of these are not in `corners.txt` (not compared with other lists). Corners with a joint still close to them are left out.
* `corners_2.txt`: `corners.txt` and one corner of each of the 256 kinds, as a start for a longer concave search.
* `results/concave_2.log`: that search. `check.py` accepts all 1,390 different corners. They are of 690 kinds, and 502 of these are not in
  `corners_2.txt`. All of them repeat after 1 or 2 laps. No longer period has turned up in any run.
* `results/convex_2.log`: from `corners_2.txt`, up to 18 changed squares per trial instead of 9. `check.py` accepts all 10 different corners,
  4 of their kinds are not in `corners.txt`, but all are in `corners_2.txt`, so this run found no new kind. In four trials the corner sent out one joint more than 8 laps after the last change (these
  trials were counted, but not logged; the program now logs such trials as `RISE`).

## Third convex run: late joints explained

`results/convex_3.log`: 31,916,469 trials in 90 minutes from `corners_2.txt`, up to 12 changed squares. No `INTEREST` and no `ODD`. `check.py`
accepts all 11 different corners it can test. No kind is new compared with `corners_2.txt`.

Three trials were reported as `RISE`: one more joint is counted at lap 13, ten laps after the ant met the last changed square (lap 3). They were
replayed lap by lap. **The delay comes from the way pieces are counted.** The corner is disturbed in laps 4 to 8, and the joint 44/76 stands on the wall
from lap 9, with one `V` between it and the corner. The program counts it as a piece of its own only when there are three `V` between
them, and the gap grows by one `V` every 2 laps. After lap 8 the corner repeats every 2 laps and no second joint follows. So these are single reactions
to a changed square. The four trials of the second run were not logged and cannot be replayed, but may well be of the same sort.

The program now waits 14 laps instead of 8 before it counts a joint as late.

## Starts from random blocks

`results/convex_block.log`: 18,213,675 trials in 90 minutes on 5 threads, each from a random block of up to 8 x 8 squares near the corner, up to 60 changed squares.
No `INTEREST`, `ODD` or `RISE`. `check.py` accepts all 14 different corners it can test; 3 kinds (713/833, 797/717 and 793/753 turns) are not in `corners_2.txt`.
All of them repeat after 2 laps.

## Slow corners

With `late` as last argument the program looks for something else: corners that stay irregular for as long as possible after the ant has met the last
changed square. It climbs on that number of laps. A run that waits 10 laps or more is repeated for 92 laps and reported as `LOST` (the ant leaves the
walls), `SLOW` (regular in the end) or `ODD` (still irregular).

`results/convex_late.log`: 33,531,131 trials in 90 minutes on convex corners, up to 12 changed squares. All 944 reported runs are `LOST`, none is `ODD`
or `SLOW`. The longest wait is 15 laps. Lost runs were not followed further.

16 of the 19 runs that waited 14 or 15 laps start from `K 8`, the largest `K` in the list. In short runs (150 seconds, one thread, one seed each)
the longest waits for `K 3` to `K 8` were 9, 9, 11, 10, 11 and 15 laps. This suggests that long waits come from the size of the corner. It is a small
sample, not a proof.

## Long corners

`corners_long.txt` has 95 corners made longer with copies of the 30-turn piece `Q`: `K 6` to `K 40`, and 21 two-lap convex corners with 6, 12, 20 or 30 more copies.
The program now counts first visits up to 250 squares from the corner instead of 70.

* `results/convex_long_late.log` (mode `late`, 45 minutes, 3 threads, 8,162,120 trials): all 1,756 reported runs are `LOST`, none is `ODD` or `SLOW`. The longest wait is
  22 laps, against 15 before. Nearly all runs that waited 18 laps or more start from a corner with 30 extra copies of `Q`, the longest in the list.
* `results/convex_long.log` (60 minutes, 3 threads, 11,962,842 trials, up to 24 changed squares): no `INTEREST`, `ODD` or `RISE`, and no new corner. All regular
  ends repeat after 1 or 2 laps.

So longer corners stay irregular for longer, but no emitter turned up.

## What happens inside a long corner

A long corner contains a chain of 33 or 40 copies of `Q`, a small wall of its own. If disturbances could travel along it and be sent back at its ends, it
could be the clock of an emitter. `chain.rs` changes every set of up to 2 or 3 squares near the middle of the chain (one within the given distance of the path of
one copy, the others of five copies), runs 50 laps and prints how the corner word splits into copies of `Q` and the rest.

| corner | squares, at most | distance | runs | changed squares never met | met, corner as before in the end | lost | longest, laps |
|---|---|---|---|---|---|---|---|
| `K40` | 2 | 3 | 18,432 | 3,045 | 3,716 | 11,671 | below 14 |
| `e100_383_311q30` | 2 | 3 | 18,432 | 3,045 | 3,716 | 11,671 | below 14 |
| `e119_717_757q30` | 2 | 3 | 18,432 | 3,045 | 3,716 | 11,671 | below 14 |
| `e154_793_825q30` | 2 | 3 | 18,432 | 3,045 | 3,716 | 11,671 | 14 |
| `K40` | 3 | 2 | 907,921 | 57,020 | 171,131 | 679,770 | 18 |
| `e100_383_311q30` | 3 | 2 | 907,921 | 57,020 | 171,131 | 679,770 | 20 |

All sets were run. **No disturbance stays in the chain**, neither at rest nor moving. In the longest runs that we looked at it grows from lap to lap until the ant leaves the walls.
Other places, more squares and other chains were not tried.

This is a random search with a program that is not verified. It does not show that there is no emitter.

## Running

    rustc -O -C target-cpu=native repair.rs
    ./repair corners.txt 2700 6 12 convex > convex.log       # seconds, threads, seed
    ./repair corners.txt 2700 6 11 concave > concave.log
    ./repair corners_2.txt 5400 6 31 concave > concave_2.log
    ./repair corners_2.txt 5400 6 41 convex 18 > convex_2.log
    ./repair corners_2.txt 5400 6 51 convex 12 late > convex_late.log
    ./repair corners_2.txt 5400 6 61 convex 12 > convex_3.log
    ./repair corners_2.txt 5400 5 71 convex 60 block > convex_block.log
    ./repair corners_long.txt 2700 3 81 convex 12 late > convex_long_late.log
    ./repair corners_long.txt 3600 3 91 convex 24 > convex_long.log
    ./chain corners_long.txt K40 3 50 4 2 2400               # squares, laps, threads, distance, seconds at most
    PYTHONUTF8=1 python check.py convex.log concave.log

The number after `convex` or `concave` sets how many squares one trial may change (9 if left out). With `block` as
last argument a trial starts from a random block of up to 8 x 8 squares near the corner instead of one to three single squares.

`corners.txt` holds the corners of `../results/corners.txt` and `../../corners/buried/corners.txt` and the convex corners `K 0` to `K 8`. The program skips `K 0` to `K 2`, whose words do not fit its local model.
