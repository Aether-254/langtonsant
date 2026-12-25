# Concave corners of expanding spirals

At a convex corner the walls grow, so the ant never comes back to a joint in the wall. At a concave
corner (a notch) the wall is used up at 2 squares per lap, so a fixed joint is carried into the
corner. These experiments ask whether the corner can read a joint and survive.

Only the theorem in the first section is a formal proof. Everything else is computation.

## Two infinite families of concave corners (proved)

    Q = LRRLRRRRLLLLRLRRRRLRRRRLLLLRLR      C = LLLLRRRRLRLLLLRLRRRRLLLLRLR
    family 1: Q^j C                         family 2: V[0:22] Q^j C      (j >= 0)

`V[0:22] C` is the known 49-step corner. `C` (27 steps) is shorter. `Q` is the 30-step piece that
Davi Arthur Muller uses to lengthen convex corners.

`ConcaveCorner.corner_laps` (`ConcaveCornerOrbit.lean`, built with `lake build ConcaveCorners`)
proves for every `j` and both families that there is a wall, white far enough outside, along which
the ant performs `...VVV corner VVV...`, and that the board it leaves is the same wall shifted by
(2, 2). Hence every later lap is the same lap, shifted. The walls in the theorem are infinite in both
directions: it is not a statement about a finite start.

`families/cfold.rs` searches in windows bounded by backtrack `B` and extent `H` for corners that
repeat every lap. For (B, H) = (3, 13), (4, 8), (5, 6), (6, 4) and (7, 4) only these two families
exist. This is a computed result, not a proof.

An independent audit (Gemini, `families/audit/`) found that `cfold.rs` alone does not support that
statement:

- it stops when it reaches a clean wall, so it misses corners that leave the wall again;
- it lists words only up to a depth limit, without saying so;
- it compares states by 64-bit hashes.

The audit repeated the five windows without these gaps and confirmed the result there. Two programs
written before reading `cfold.rs` agree with it, one of them with exact state comparison.

In larger windows there are more corners. Every `C V^k K V^m C`, where `K` is the 303-step convex
corner, also repeats every lap. The shortest has 357 steps and needs (B, H) = (13, 17). These are
small staircases, concave-convex-concave, built from known pieces. `families/check_word.py` checks
them for `k, m < 4`.

## Finite starts with the new corners

`boards/` has L-shaped spirals built by `closed/`. `B27.txt` has 703 black squares and the 27-step
corner; `B57.txt` has 757 and `Q C`; `B49.txt` is a control; `B27_long.txt` has longer notch walls.
These four match their predicted laps (`*.words`) for 300 laps in a separate simulation, and
`verify_board.py` from <https://github.com/SyntaxDavi/langtons-ant-spirals> certifies them. That
certificate is not formally verified, but `B27` is now proved in Lean ([`l-shape-lean/`](l-shape-lean/README.md)). `B27_w30.txt` and `B57_w30.txt` match for 200 laps; the
certificate was not run on them.

Spirals built around one single joint are in [`single_joint/`](single_joint/README.md). Several joints in a row are in [`trains/`](trains/README.md). Corners that use up joints with the help of extra black squares, proved in Lean for any number of joints, are in [`buried/`](buried/README.md). Corners
that repeat every two laps, and a joint that moves, are in [`multi_lap/`](multi_lap/README.md).

## Joints carried into a concave corner

| experiment | trials | highway | original spiral again | corner changed |
|---|---:|---:|---:|---:|
| joints alone, T and staircase shapes (`collide.rs`) | 13,560 | 13,560 | 0 | 0 |
| flips near the corner, no joint (`mutate_corners.rs`) | 1,180,843 | 1,164,933 | 15,900 | 10 new spirals |
| extra flips just before or during a collision (`rescue.rs`) | 270,724 | 270,686 | 35 | 3 |

- In the first row 5,176 joints were seen to reach the 49-step corner. The others broke up earlier
  or were not recorded near it.
- These runs are not independent. A single joint reaches the corner in the same relative position
  whatever its starting distance, so many runs repeat the same collision.
- The 137-step corner from the third row was then tested in the same way (`mutant137/`, by Gemini).
  All 568 single joints that reached it, 648 pairs of joints and 30 joints made by four flips ended
  in the highway. The 568 runs contain only two different collisions, one for each side of the
  corner. `check_137.py` repeats one run per side with separate code.
- The third row shows that a collision can be survived, but only with flips made from outside. The
  corner became a 137-step corner once, and a corner alternating between 141 and 221 steps twice.
- In one mutant of the L shape the notch closes up into a step that alternates between 476 and 556
  turns and moves along the wall by 2 squares per lap (checked to 4.2 million steps). It is about 38
  squares high, so it is not the small moving joint that `../fold.rs` rules out in its windows. A
  notch moves along its wall in the same way.
  The wall it moves into is only 5 periods of `V` long. All 183,926 flips of 1 to 3 squares there
  gave no lasting joint, so its collision with a joint is untested.
- The new 27- and 57-step corners were tested too (`new_corners/`, by Gemini), on `B27_w30.txt` and
  `B57_w30.txt`, whose notch walls are 30 periods long, and on `B27_long.txt`. All 10,950 runs ended
  in the highway; in 5,030 of them a joint was seen to reach the corner. They include two and three
  joints, pairs half a period of `V` apart, and joints on both sides at once.
  `check_new_corners.py` repeats four runs with separate code.
- Every lasting joint made here is the same 88/152-step kind: the 44- and 76-step words, each taken
  twice. One such word moves the wall by 6 squares, which is 2 modulo the wall period 4, so a single
  one cannot be added by a local change to an existing clean wall. It would have to be built into the
  whole spiral. Its collision with a concave corner has not been tested.

## Running

The programs read boards from the current directory. Copy `L_594.txt`, `T_2888.txt`, `plus_1142.txt`
and `staircase_3044.txt` from the `boards` directory of SyntaxDavi's repository into `davi/`, and into
this directory for the Rust programs and `check_*.py`. Those boards are by Davi Arthur Muller
(CC BY 4.0) and are not copied here. Then for example

    (cd families && python v.py && python check_word.py)
    (cd closed && python small.py && python write.py)
    ./closed/verify boards/B27.txt 300 boards/B27.words
    python check_rescue.py
    python check_new_corners.py

Large parts of this work were done by AI agents (Claude Code and Gemini).
