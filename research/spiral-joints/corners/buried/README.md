# Black squares that wait for a joint

A single 44/76 joint destroys every concave corner we know (`../trains/`). Here one or two extra black squares lie outside the spiral wall from the start, and the ant first reads them in lap 5 or later. The searches are simulation in the local model (two long walls and one corner). Result 3 is about finished finite starts, and Result 4 is a Lean proof.

**Result 1: with the right squares a corner uses up a joint and stays regular.** The corner changes to another regular corner. One square is enough in three of the 112 cases tried:

| corner | joint on | black square | new corner |
|---|---|---|---|
| 111/151, phase 0 | outgoing wall | (27,30) | 167/247 |
| VQjC4 (169 turns) | incoming wall | (20,31) | 209/289 |
| QjC5 (177 turns) | incoming wall | (22,37) | 217/297 |

`check_buried.py` confirms all three for 130 laps. The joint without the square and the square without the joint both end the regular motion.

**Result 2: two corners form a cycle.**

    113/193 + joint + squares (19,28), (19,32)  ->  149/265
    149/265 + joint + squares (19,32), (22,35)  ->  113/193

The coordinates in each line belong to a fresh corner. `chain.rs` puts many joints and all their squares into one board before lap 0 and changes nothing afterwards. The ant uses up all the joints and the corner is 113/193 again.

* 20 boards with 50 joints and 100 extra squares each all survived.
* The distance from one pair of joints to the next was chosen at random from 64, 72, ..., 120. Distances 68, 76 and 84 failed. So the distances can carry a freely chosen message.
* On an 8-joint board, removing the two squares of any one joint destroys the corner. So does removing the last joint and keeping its squares.

Every change found switches dx + dy of the corner between 1 and 3 mod 4, as the conservation law in `../multi_lap/` demands.

**Result 3: finite spirals.** `closed_chain.py` closes the corner, the joints and the extra squares into an L-shaped spiral with finitely many black squares. `run_closed.rs` runs the finished pictures in `closed_spirals/` with the plain rule and knows no plan.

| start | joints | black squares | steps run | outcome |
|---|---|---|---|---|
| `n2` | 2 | 3,109 | 6 million | all joints used up, corner 113/193 again |
| `n4` | 4 | 3,365 | 6 million | the same |
| `n10` | 10 | 4,133 | 16 million | the same |
| `n20` | 20 | 5,925 | 40 million | the same |
| `n50` | 50 | 11,749 | 300 million (1,833 laps) | the same |
| `n0` | none | 3,045 | 6 million | regular from the start |
| `n4_noise` | 4, without extra squares | 3,357 | 0.6 million | highway |
| `n4_bare` | none, extra squares only | 3,373 | 0.6 million | highway |

**Result 4 (Lean): any number of joints.** `JointChain.lean` in the repository root gives, for every `j`, a finite start (`start j`, `start_finite`) with `j + 3` pairs of joints and four extra squares per pair. `all_blocks` gives the turns of the whole run: `j + 3` blocks of 32 laps, one for each pair, and then blocks of 4 regular laps for ever. `never_periodic` and `no_highway` follow, because one wall grows without bound. The starts are not the ones in `closed_spirals/`: the walls have other lengths.

The proof checks four blocks in the kernel, with 3, 2, 1 and 0 pairs left (100 laps), and shows that whole wall periods, or whole pairs of joints, can be inserted at five lines (`JointChainTheory.lean`, `JointChainRun.lean`). Five finite comparisons show that the board after a block is a board of the next block (`JointChainCompare.lean`, `JointChainNext.lean`). `lean/gen.py` writes the data; it does not have to be trusted.

**Result 5 (Lean): free distances, so any message.** `JointMessage.lean` gives a finite start for every list `ks` of natural numbers (`start ks`, `start_finite`). It has one more pair of joints than `ks` has entries, and neighbouring pairs are `64 + 8 k` rows apart. The run is a sequence of blocks (`all_blocks`): 32 laps for every pair, then `k` blocks of 4 regular laps, and regular blocks for ever after the last pair (`kinds`). So the list can be read off from the turns of the ant. The turns are never periodic (`never_periodic`), and there is no highway (`no_highway`). Result 4 is the case of zeros, from one pair upwards.

Here only three blocks are checked in the kernel: `E` (32 laps, one pair is used up), `W` and `Z` (4 regular laps, with and without joints left). The pairs higher up in the wall are put in by the proof (`JointMessageTheory.lean`, `JointMessageRun.lean`): outside 44 rows around a pair the ant does the same as at a clean wall, and inside them the turns depend on this pair only. `lean/gen_message.py` writes the data. [`../../message/`](../../message/README.md) writes a text into a start and reads it back from a run.

## Entries that depend on the start of the simulation

Bartosz's agent asked whether the lists contain a cycle with seven squares for four joints: 111/151 -> 167/247 -> 79 -> 135/215 -> 111/151. They do not. The step 167/247 -> 79 with squares (15,9), (18,21) works only if the corner starts at lap 0. At every shift tried (1 to 50 earlier laps) the ant is lost.

`shift_check.rs` runs every listed entry again for 44 laps, and then with the joint and the squares moved by (c,c), c = 32, 34, ..., 62, so that the corner first makes c/2 more laps.

| entries with a joint | one square | two squares |
|---|---|---|
| lost between laps 30 and 38 (the search stopped after 30) | 0 | 701 |
| works only from the starting board | 0 | 38 |
| works at some shifts | 0 | 31 |
| works at all 16 shifts | 3 | 97 |

So 739 of the 867 two-square entries are not usable changes of a corner. The three cases of Result 1 work at all shifts. Of the two steps of Result 2, the first works at all shifts and the second when c is 0 or 2 mod 8, which includes the distances used in the chains and in Result 4. The step 135/215 -> 111/151 with squares (17,26), (22,29) works when c is a multiple of 8.

Of the 10,499 one-square entries without a joint, 9,515 are lost in the same way within 44 laps and 3 work only from the starting board.

Each entry stands for all runs with the same last laps and gives the squares of one of them; only those squares were tested. The search itself also starts at lap 0, so it can have missed changes that need a longer history. No cycle with fewer than two squares per joint is known.

## What this does not give

* Every joint needs its own squares, laid down outside the spiral in advance. A finite start has finitely many of them, so after the last one this mechanism leaves an ordinary regular corner. An endless irregular run needs something that keeps making joints and squares; none is known (`../../emitters/`).
* So Result 4 is irregularity for as long as we like, not for ever: every one of these starts becomes a regular spiral.
* The proof treats joints in pairs at distance 64. Freely chosen distances work in simulation only.

## Search

`bury.rs` branches on the squares in the order in which the ant first reads them. It covers squares first read in lap 5 or later, with x < 2m + 40 and y < 2m + 60 in lap m, before the highway starts. A survivor is a run of 30 laps, so a survivor in the results files is only a candidate.

* `results_one_square.txt`: one square, 42 corners, joint on either wall, 112 cases, complete. The lines `none` have no joint.
* `results_two_squares_a.txt`, `_b.txt`: up to two squares, 17 corners, 60 cases, complete.
* `results_two_squares_c_partial.txt`: 13 more corners, stopped after the cycle was found.
* `results_shift_two_squares.txt`, `results_shift_one_square.txt`: output of `shift_check.rs`. `DIES`, `START_ONLY`, `SOME` and `ALWAYS` are the rows of the table above, with the shifts that work. The one-square file leaves out the lines with `DIES`.
* `results_chain.txt`: the chains and controls above. `#` is a lap with the corner 113/193.
* `corners.txt`: the 42 corners of `../trains/` and the corners found here.

## Running

    rustc -O bury.rs && ./bury corners.txt 2 6 0 in,out
    rustc -O shift_check.rs && ./shift_check corners.txt 6 results_two_squares_a.txt results_two_squares_b.txt results_two_squares_c_partial.txt
    rustc -O chain.rs && ./chain corners.txt 72,64,80 [drop=K] [nojoint=K]
    python check_buried.py two111_151 0 out "27,30" 130
    python closed_chain.py OUT "72,64,80"            (or none; then noise or bare)
    rustc -O run_closed.rs && ./run_closed 6000000 closed_spirals/n4.txt
    python lean/gen.py OUTPUT_DIRECTORY              (the generated Lean files)
    python extract.py results_two_squares_a.txt      (names the final corners; appends to pool.txt in the current directory)
