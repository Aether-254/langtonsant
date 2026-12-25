# Trains of joints running into a concave corner

A concave corner uses up both of its walls by 2 squares per lap, so it meets every fixed 44/76 joint on them. Here several single joints wait in line, on the wall before the corner, after it, or on both. The hope was that a later joint repairs the damage done by the first. Everything below is simulation in the local model of `../single_joint/`, not proof.

**Result: no train was survived.** Tested were 28 one-lap corners and 14 two-lap corners in both phases (`corners.txt`), 56 cases in all.

| joints, both walls together | layouts run | survived |
|---|---:|---:|
| 1 | 224 | 0 |
| 2 | 24,465 | 0 |
| 3 | 1,402,920 | 0 |
| 4 to 16, close together, random | 1,813,086 | 0 |

Another 1,800,377 generated layouts with 2 or 3 joints do not fit the wall period and were skipped. The random runs ended with 1,245,091 different last laps, so many of them repeat the same collision.

## What the first three rows cover

`train.rs` adds a further joint only where the ant came during the collision, plus a margin of 30 squares on the incoming wall and 6 on the outgoing wall. A joint farther away should not change the outcome. This was tested on about 10,000 layouts: the last exception on the incoming wall was at 20 squares, and there was none on the outgoing wall. The rows are therefore complete up to this tested, unproved rule. The nearest joint always starts at the same distance, because only the order of events matters.

## Controls

* All 56 corners run regularly for 50 laps without joints.
* 390 of 400 random layouts end within one lap of the end given by `local.py`. In the other ten both programs give a highway, but at different laps, because `local.py` counts a highway that leaves along the outgoing wall as finished laps.
* Two random flips near the corner do let some runs survive, so the program recognises survivors (`results_flip_control.txt`).

## A corner that eats one joint, with help

The flip control found one case with a single joint. The 113/193 corner (dx + dy = 3 mod 4) meets one 44/76 joint, two squares are flipped before lap 9, and the joint disappears. The corner becomes the 49-step corner (dx + dy = 1). This is the change the conservation law in `../multi_lap/` demands. `check_eaten.py`, a separate simulator, runs it for 130 laps. The joint without the flips and the flips without the joint both destroy the corner. The opposite change, from 27 to 167/247 with two flips, is in `../multi_lap/`.

## Not covered

Moving 62/134 joints, trains of more than three joints except by sampling, other corners, and finite spirals.

## Running

    rustc -O -C target-cpu=native train.rs
    ./train corners.txt 3 6 1000000        (up to 3 joints, 6 threads)
    ./train corners.txt 155 6 1            (random trains, 55 seconds per case)
    ./train corners.txt 99 6 60000         (flip control; the results file covers six of the corners)
    python check_eaten.py
