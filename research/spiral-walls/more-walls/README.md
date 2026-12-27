# More periodic walls, and corners between them

Continues [`../forward/`](../forward/README.md), which listed twelve one-lap walls of up to 48 steps and the two families of data walls.
Nothing here is proved in Lean (there is a paper proof for the walls made of `B` and `X_k`) and the search programs are not verified. **No finite start follows from this.**

## New walls

| name | steps per lap | squares per lap word | rise | how found |
|---|---|---|---|---|
| `X_k`, k = 1, 2, ... | 40 + 12k | 6 + 2k | 1 row per lap | k = 1, 2 by exhaustive search, the rest by the pattern |
| 32/32 | 32, 32 | 4 | 1 row per 2 laps | all boards of period 4, depth 5 |
| 36/36/56 | 36, 36, 56 | 4 | 1 row per 3 laps | all boards of period 4, depth 6 |

    X_k      RRRRL (RRLL)^k RRRR (LLRR)^k LLLL (RRLL)^k RLL RRRRLLRLRRRRLLLLRLLRLRRL        (X_0 is the known E40)
    X_1      RRRRLRRLLRRRRLLRRLLLLRRLLRLLRRRRLLRLRRRRLLLLRLLRLRRL
    32/32    RRRRLLRRRRLLRLRRRRLLLLRLLLLRLRLL   RRRRLRRRRLLLLRLRRLLLLRRLLLLRRLRL
    36/36/56 RRRRLRLLRRRRLLRRRRLLRLRLLRRRRLLRLLLL   RRRRLRRLLLLRRLRLRRLLLLRRLLLLRRLRLLLL
             RRRRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLLRRRRLLRLLLLRRRRLRLLLL

`check_walls.py` shares no code with the searches. It lays 60 laps of each wall on top of each other and finds no conflict, for `X_0` to `X_3`,
32/32, 36/36/56 and, as a control, `V`. A word with one pair of turns exchanged is rejected.

Mixed walls of `X_k` and `B = LRRL` turned up too (56, 60 and 68 steps below). All these pieces can be mixed freely, as the known family
`X_0`, `B` can: see below.

## Any row of `B` and `X_k` is a wall

[`PROOF.md`](PROOF.md) has a paper proof: for every two-way infinite row of pieces from `B`, `X_0`, `X_1`, `X_2`, ... there is a board, white outside,
on which the ant walks along the row, makes exactly the turns of the pieces, and leaves the same board moved one square left and one up. So the next lap does the same,
forever. Different rows give different boards, so the row can be read back. For `B` and `X_0` alone this is `DataWalls.lean`; **the general statement is not
checked by Lean**. It was written by one AI agent and read by another.

The idea: `X_k` for larger `k` only has more copies of the same middle column, and two neighbours share only one column, always in the same way. So only 34 cases
of five neighbouring columns are left.

* `check_tables.py` checks these tables, and `X_0` to `X_20` one by one.
* `test_plain_ant.py` runs a plain ant for 25 laps on 25 random rows of 40 pieces with k up to 8.
* `check_mix.py` shares no code with them: 150 random rows of 40 pieces, k up to 12, 30 laps each, no conflict. With one turn changed there is one.

The wall is infinite to both sides. For a finite start it would have to be bent into a closed spiral, and no convex corner is known for it.

## What was exhausted

`m1_search.rs`, walls that repeat every lap, rise at least 1, white outside, the lap within `D` rows:

| steps | squares per word | `D` | walls found |
|---|---|---|---|
| 4 to 48 (control) | 2, 4, 6 | 7 | the nine known ones |
| 52 | 2 to 12 | 8 | `X_1`, `X_0 B B B` |
| 56 | 2 to 12 | 8 | `X_1 B` |
| 60 | 2 to 12 | 6 | `X_1 B B` |
| 64 | 2 to 12 | 5 | `X_2` |
| 68 | 2 to 14 | 5 | `X_2 B` |

So from 52 to 68 steps all walls in these windows are made of `X_k` and `B`.

`board_census.rs`, all boards of a given period and depth, cycles of up to 3 laps (rise 0 allowed in single laps): period 8 with depth 3, period 6 with
depth 4, period 4 with depth 6 (7,865,856 boards), period 2 with depth 9 (that one with rise at least 1 and up to 10 laps). New are only the two walls above;
the other cycles are known words on another background.

## Corners

`repair2.rs` puts two walls together, changes a few squares near the corner and repairs, as in
[`../../spiral-joints/emitters/repair/`](../../spiral-joints/emitters/repair/README.md). Control: in 45 seconds it finds convex corners from `V` to `V`.

**Found: concave corners from `X_1` to the thin wall `E4` = `B`**, repeating every lap (15 different ones). `verify_corner.py`, a plain ant on a set of squares,
runs two of them for 60 laps; with another square flipped the corner is lost at once. `results/c_E52_E4.json` is one start.

**No convex corner was found**, and a closed spiral needs four more convex than concave ones. 5 minutes per pair, 15 to 59 million runs each:

* convex: `E4` to `X_1`, `X_1` to `E4`, `X_1` to `X_1`, `X_0` to `X_1`, 32/32 to itself (all four combinations of the two laps), 32/32 to `V` and `V` to 32/32;
* concave: `X_1` to `X_1`, 32/32 to itself (two of the combinations).

A longer and wider run (`results/corners_3.log`: up to 24 changed squares, also up to 3 squares outside the corner) found no convex corner either: `X_1` to
`X_1` (149 million runs), `E4` to `X_1` (221 million), `X_1` to `E4` (128 million), `X_1` to `X_0` (52 million). None kept going for more than 11 laps. Its control,
`V` to `V`, found a convex corner that repeats every 2 laps in 5 minutes. `X_2` to `X_1` was stopped by the self-test and not searched.

Not searched: `X_1 B` (its start fails the self-test of the program) and the wall 36/36/56. In the first log the self-test also stopped 32/32 with
the first lap first (`W32a`). The test strip was too short, the wall is fine; `results/corners_2.log` has these pairs. `X_k` and `V` cannot meet
in a corner: seen from the ant they have the wall on different sides (`arithmetic.py`, which also lists after how many laps a corner can repeat at the
earliest; 4 for `X_1` to `X_1`, 8 for 32/32 to `V`. This arithmetic was not checked separately).

These are random searches. They do not show that there is no corner.

Concave corners cannot be run backwards to get a convex one for `X_k` on a white outside, see [`../reverse/`](../reverse/README.md).

## Running

    rustc -O -C target-cpu=native m1_search.rs          # same for the other programs
    ./m1_search 2,4,6 7 4 48                            # periods, D, least and greatest number of steps
    ./board_census 4 6 0 1 3                            # period, depth, least rise, variants, most laps
    ./repair2 E52 E4 concave 300 3 18 most=14 laps=30   # seconds, threads, seed
    PYTHONUTF8=1 python verify_corner.py E52 E4 concave 6,1 "-1,0" 60
    PYTHONUTF8=1 python check_walls.py
    PYTHONUTF8=1 python check_tables.py                 # the next three take seconds
    PYTHONUTF8=1 python test_plain_ant.py
    PYTHONUTF8=1 python check_mix.py

Written with AI agents (Gemini, Claude).
