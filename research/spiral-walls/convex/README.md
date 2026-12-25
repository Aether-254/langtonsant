# Convex corners for walls other than V, second try

Every known expanding spiral uses the wall `V`. For the other walls (names as in [`../forward/`](../forward/README.md)) no
convex corner is known, and without one there is no square spiral. We searched again with two new programs.

**Result: still no convex corner for any wall other than `V`.** But the new search is much stronger. It finds the corner of `V`
in about 2 seconds, from a clean corner with only 3 squares flipped. The random search in [`../corners/`](../corners/README.md) needed
4 million trials for 6 hits. The same search over the other walls finds nothing that lasts.

Nothing here is a formal proof. "Exhaustive" means that a program, which nobody has verified, tried every case in the stated
window.

## 1. Few flips from a clean corner (`tree.rs`)

Two clean half-infinite walls meet in a corner. We flip at most `k` squares near the corner or deep inside. The ant runs along wall A, round
the corner and away along wall B. Then it is put back on wall A, one lap further out, and so on, for at most 40 laps.

The program does not list the flips. A square gets its colour when the ant reads it for the first time, and then both colours are
tried. So flips that the ant never sees cost nothing, and one "filling" in the table stands for many boards.

This covers corners that repeat after any number of laps, corners that leave a trail inside, corners that leave single joints on the
walls, and walls that carry data (the A/B and X/B families): the first letters on wall B are free.

Limits, all of them:

* A flip must be less than `depth` squares from the corner along both walls, or lie under both walls (deeper than the wall's own
  pattern). The rest of the board is clean. With `cut = 6` the tip of the clean corner is cut off.
* A lap may take a fixed number of turns more than a straight one (column "longest lap allowed"). Longer laps end the case; the table counts them.
* A lap ends without success when the ant goes back along wall A (12 squares or more behind its start, 26 squares from the corner), goes more than 40
  squares outside, or is not steady on wall B at 26 + 64 squares from the corner.
* After every lap the program writes the far parts of the walls new: wall A from about 12 squares from the corner on, wall B from 26 squares on. So a report of
  a corner still has to be checked by `check.py`, which repairs nothing.
* "Finished: no" means that the time limit cut the run. Such a row is only a sample.
* Early runs (first rows, `E4` with depth 12 and 16) had the start 24 squares from the corner and no limit outside.

| A to B | flips | depth | cut | fillings run | at least 3 laps | at least 6 | longest lap allowed | most laps | laps given up as too long | finished |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `E4` to `E4` | 3 | 8 | 0 | 3,316 | 9 | 0 | +600 | 3 | 1,786 | yes |
| `E4` to `E4` | 5 | 12 | 0 | 15,716,813 | 30,511 | 0 | +600 | 5 | 12,712,168 | yes |
| `E4` to `E4` | 5 | 16 | 0 | 25,671,571 | 55,863 | 0 | +600 | 5 | 19,717,317 | yes |
| `E4` to `E4` | 5 | 8 | 0 | 28,717,056 | 32,332 | 0 | +3000 | 5 | 7,541,037 | no |
| `E4` to `E4` | 6 | 7 | 0 | 151,404,544 | 2 | 0 | +1000 | 3 | 110,447,038 | no |
| `E40` to `E40` | 3 | 8 | 0 | 1,690,973 | 58,091 | 5 | +600 | 6 | 653,999 | yes |
| `E40` to `E40` | 4 | 8 | 0 | 23,846,912 | 6,700,770 | 2,020 | +2000 | 7 | 1,082,415 | no |
| `E48` to `E48` | 3 | 8 | 0 | 560,219 | 6 | 0 | +600 | 4 | 252,442 | yes |
| `L20a` to `L20a` | 3 | 8 | 0 | 84,670 | 898 | 0 | +600 | 4 | 52,400 | yes |
| `L20a` to `L20a` | 3 | 8 | 6 | 84,670 | 898 | 0 | +600 | 4 | 52,400 | yes |
| `L20a` to `L20a` | 4 | 8 | 0 | 22,870,362 | 292,636 | 3 | +2000 | 6 | 17,347,668 | yes |
| `L20b` to `L20b` | 3 | 8 | 0 | 41,933 | 158 | 0 | +600 | 4 | 3,715 | yes |
| `L20b` to `L20b` | 3 | 8 | 6 | 36,779 | 135 | 0 | +600 | 5 | 4,641 | yes |
| `L20b` to `L20b` | 4 | 8 | 0 | 1,221,768 | 5,139 | 4 | +2000 | 6 | 71,009 | yes |
| `V32` to `V32` | 3 | 8 | 0 | 177,238 | 15,510 | 149 | +600 | 40 | 61,399 | yes |
| `V32` to `V32` | 3 | 8 | 6 | 177,264 | 15,872 | 94 | +600 | 19 | 62,868 | yes |
| `V32` to `V32` | 4 | 8 | 0 | 18,916,713 | 2,055,766 | 13,857 | +2000 | 40 | 13,609,704 | yes |
| `W16` to `W16` | 3 | 8 | 0 | 217,498 | 43,521 | 499 | +600 | 8 | 68,819 | yes |
| `W16` to `W16` | 3 | 8 | 6 | 339,827 | 101,248 | 768 | +600 | 8 | 159,012 | yes |
| `W16` to `W16` | 4 | 8 | 0 | 12,171,459 | 4,585,985 | 151,972 | +2000 | 11 | 5,844,363 | yes |
| `W24` to `W24` | 3 | 8 | 0 | 2,551,387 | 1,610,040 | 98,695 | +600 | 12 | 2,455,662 | yes |
| `W24` to `W24` | 3 | 8 | 6 | 6,048,893 | 1,963,594 | 120,153 | +600 | 12 | 5,836,955 | yes |
| `W24` to `W24` | 4 | 7 | 0 | 75,341,824 | 75,341,824 | 13,254,830 | +2000 | 16 | 71,879,448 | no |
| `W48` to `W48` | 3 | 8 | 0 | 531,705 | 1 | 0 | +600 | 3 | 83,514 | yes |
| `L20a` to `L20b` | 4 | 8 | 0 | 1,971,350 | 109,040 | 130 | +2000 | 7 | 1,110,724 | yes |
| `L20b` to `L20a` | 4 | 8 | 0 | 7,067,498 | 8,241 | 1 | +2000 | 6 | 1,793,530 | yes |
| `L20b` to `W16` | 4 | 8 | 0 | 13,518,521 | 9,387,982 | 576,111 | +2000 | 12 | 8,282,649 | yes |
| `W16` to `L20b` | 4 | 8 | 0 | 3,014,991 | 9,572 | 8 | +2000 | 7 | 786,297 | yes |

mixed pairs, 3 flips: 63 runs, 36 pairs, 55,057,557 fillings, not finished: []
most laps: V32 to W24 11, W16 to W24 11, L20b to W24 11, W24 to W16 10, L20a to W24 10, V32 to W16 9, W24 to V32 9, W48 to W24 9, L20a to V32 8, L20a to W16 8, L20b to V32 8, L20b to W16 8, W48 to W16 8, W16 to V32 7, W24 to L20a 7, W48 to V32 7, W24 to L20b 6, E48 to E40 6, V32 to L20b 5, W16 to L20a 5, W16 to L20b 5, L20a to L20b 5, W48 to L20b 5, E48 to E4 5, V32 to L20a 4, L20b to L20a 4, W48 to L20a 4, E4 to E40 4, E40 to E4 4, V32 to W48 3, W16 to W48 3, W24 to W48 3, L20a to W48 3, L20b to W48 3, E40 to E48 3, E4 to E48 2


"Fillings run" are the different cases that the ant really met. "At least n laps" counts cases that went round the corner n times.
"+600" means 600 turns more than the straight runs.

**Controls.**

* `V32` to `V32`: with 3 flips and depth 8 the program reports 6 cases that last all 40 laps. The two different ones, for example the
  clean corner with (0,-4), (3,-5) and (6,-4) flipped, were run by the second program, `check.py`. It confirms that the turns
  near the corner repeat every 2 laps (`results/check_V.txt`). The corner sends off one joint along wall B and then has 49 and 152 turns besides the clean walls, like the corner found in `../corners/`.
  With 1 or 2 flips no corner of `V` is found (`results/control_V_few_flips.txt`).
* `E4` to `E4` with a diagonal tail of 30 black squares outside the corner, and one flip: both programs go round exactly 32 times and then
  fail (`results/tail_control.txt`, `results/check_tail.txt`). This is the corner that eats its tail, known from `../corners/tails.py`.

A few cases of `V32` last 17 to 20 laps in `tree.rs` ("long" in `results/deviations.txt`). They leave one joint after the other on wall B, until
the program no longer finds a steady run. We did not follow them.

`W24` lasts longest among the others: up to 16 laps with 4 flips. The five printed cases with 14 laps or more need 600 to 2,500 turns per lap, and
the last eight laps of each all have different lengths. This looks like luck, not like the start of a corner.

## 2. Short corner words (`words.rs`)

If a corner is the same after `m` laps, the board is not needed: a square is black before the lap when this lap visits the squares
`p + sigma`, `p + 2 sigma`, ... an odd number of times (`sigma` = how far the corner moves in `m` laps). So we can list all turn words for the corner, step by step, and test
them. No window, no board, no hashing. `N` is the length of all `m` words together, counted from the first turn that differs
from wall A to the first turn from which the ant follows wall B.

For `m = 2`, the second lap may leave wall A at most 14 columns before or behind the place of the first lap. (`REACH`)

| A to B | kind | N | m | words tried (nodes) | corners |
|---|---|---:|---:|---:|---:|
| `E4` to `E4` | concave | 8 | 1 | 302 | 3 |
| `L20b` to `L20b` | concave | 6 | 1 | 305 | 1 |
| `L20a` to `L20b` | concave | 13 | 1 | 11,662 | 1 |
| `L20b` to `W24` | concave | 6 | 1 | 305 | 1 |
| `W24` to `W24` | concave | 3 | 2 | 3,393 | 4 |
| `L20b` to `L20b` | concave | 6 | 2 | 9,253 | 1 |
| `E4` to `E4` | convex | 32 | 1 | 57,737,212 | 0 |
| `E4` to `E4` | convex | 20 | 2 | 9,322,855 | 0 |
| `W24` to `W24` | convex | 14 | 2 | 3,634,770 | 0 |
| `W16` to `W16` | convex | 14 | 2 | 3,792,276 | 0 |
| `L20b` to `L20b` | convex | 21 | 1 | 671,372 | 0 |
| `L20a` to `L20b` | convex | 21 | 1 | 671,372 | 0 |
| `L20b` to `L20a` | convex | 21 | 1 | 671,372 | 0 |
| `L20a` to `L20a` | convex | 21 | 1 | 671,372 | 0 |
| `W24` to `L20b` | convex | 21 | 1 | 916,037 | 0 |
| `L20a` to `W24` | convex | 21 | 1 | 671,372 | 0 |
| `E48` to `E48` | convex | 10 | 2 | 762,335 | 0 |
| `L20b` to `L20b` | convex | 12 | 2 | 424,728 | 0 |
| `L20a` to `L20a` | convex | 12 | 2 | 2,197,926 | 0 |
| `W48` to `W48` | convex | 9 | 2 | 2,637,984 | 0 |

Controls: the program finds the known concave corners, with the same words as in `../corners/`: `E4` to `E4` (no turns), `L20b` to `L20b`
(`LLL`), `L20a` to `L20b` (`LLLRRRRLRLLL`), `L20b` to `W24` (`RLR`), and with `m = 2` `W24` to `W24` (`R` and none, in turn) and `L20b` to `L20b` (`LLL` twice). It accepts the known
303-turn convex corner of `V` (288 turns when counted as here) if it is given as a word (`./words V32 V32 convex 0 1 WORD`).
That corner is far too long to be found by this search, so an empty row only excludes really short corners.

## What this says about the other walls

* In the finished rows of the first table no other wall gets into a repeating corner after so few flips. For `V` 3 flips are enough. So if the other
  walls have convex corners, they are probably harder to reach than the one of `V`. This does not show that there are none.
* A corner of `E4` that repeats every lap and is clean outside has to leave black squares inside, and their number is 3 modulo 4 (hand argument: the
  heading changes by one for every square that changes colour, and the two lines grow by one square each).
  So at least 3 squares per lap. The corner that eats a tail removes 1.

## Not covered

More flips; corners that need a structured trail, which few flips from a clean board cannot make; laps longer than the limit; walls E44, W48b, E48b;
the exact backward search for `m >= 2`; a SAT search. A random walk that flips squares between laps was tried for `V` and gave
no hit in 7 million flips, so it was dropped.

## Files and running

    rustc -O -C target-cpu=native tree.rs; rustc -O -C target-cpu=native words.rs
    ./tree V32 V32 8 3 c0=0 show=14 w=26             # control, 2 seconds
    ./tree W16 W16 8 4 c0=0 show=14 w=26 extra=2000  # A B depth flips; 2 minutes
    python3 check.py V32 V32 1,2 "0,-4 3,-5 6,-4" 40 # second program; phases and flips as printed by tree
    ./words W24 W24 concave 3 2                      # A B kind N m
    python3 tables.py                                # the tables above from results/

`side.rs` and `../forward/wall.rs` hold the walls. In the programs every wall runs west with the outside to the north; the walls `E...` are mirrored for this.
Large parts of this work were done by AI agents.
