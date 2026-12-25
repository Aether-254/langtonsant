# A second program for "no non-standard highway with period 140 to 154"

`../period-138/strip.cpp` says that no highway from a finite start, other than the standard one, has period 140 to 154.
Here the same question is answered by a program that was written before `strip.cpp` was read, and `strip.cpp` is reviewed.

Status words: **Lean** = proved in the kernel (recorded reports, not rebuilt here); **exhaustive** = the program finished its whole window
(a program, not verified).

## Results

<!-- table -->
| drift, up to rotation (y up) | period | result of `sweep` (any number of rows) | `strip` before |
|---|---:|---|---|
| (2,2) | 104 | exhaustive, one word, the standard highway | one word |
| (2,2) | 140 | exhaustive, no word | no word |
| (2,2) | 144 | exhaustive, no word | no word |
| (2,2) | 148 | exhaustive, no word | no word |
| (3,1) | 150 | exhaustive, no word | no word |
| (3,-1) | 150 | exhaustive, no word | no word |
| (3,3) | 150 | exhaustive, no word | no word |
| (2,2) | 152 | exhaustive, no word | no word |
| (3,1) | 154 | exhaustive, no word | no word |
| (3,-1) | 154 | exhaustive, no word | no word |
| (3,3) | 154 | exhaustive, no word | no word |
| (2,2) | 156 | exhaustive, no word | not run |
| (3,1) | 158 | exhaustive, no word | not run |
| (3,-1) | 158 | exhaustive, no word | not run |
<!-- end -->

All ten open cells below period 156 are **confirmed**: `sweep` finds no word in any of them. With the Lean conditions below: a highway from a finite start with period
below 156 is the standard one. The part from 140 on still rests on programs (now two), not on a proof. At P = 156 the Lean conditions leave only
(2,2), which is also empty; so the same statement holds **below 158**. Later the corrected `strip` gave no word either for (2,2) at 156 and 160 and for all three drifts at 158, so nothing is left below 162. `sweep` was
not run for (3,3) at 158 nor from 160 on.

## Is the list of cases complete? (Lean statements checked by reading them)

In this file y points up, and v is taken up to rotation by 90 degrees. For P < 156:
* `HighwayFrom.forty_two_mul_linf`: 42 * max(|v_x|, |v_y|) <= P. So no coordinate is above 3 (3 up to P = 167).
* Horizontal and vertical moves alternate, so v_x = v_y = P/2 mod 2. P = 0 mod 4: only (2,2), (2,0) (and (0,0), not a highway). P = 2 mod 4:
  only (1,1), (3,1), (3,-1), (3,3) up to rotation.
* `UnitDiagonal`: (1,1) in all four signs is impossible for every P.
* `axial_period_ge_168` (packet `dot-2026-12-12-axial-period-168`): a zero coordinate needs P >= 168. This is newer than the bounds 156 and 164; condition 4
  in `../period-138/README.md` is out of date, but still correct as a necessary condition.
* `halo`: a coordinate 3 is impossible for P <= 146; the next period with P = 2 mod 4 is 150.
* P < 138 is a separate Lean packet.

So for 138 <= P < 156 there remain exactly (2,2) at 140, 144, 148, 152 and (3,1), (3,-1), (3,3) at 150, 154. The four signs of (2,2) and of (3,3) are
rotations of each other. (3,1), (-1,3), (-3,-1), (1,-3) are one class; (3,-1), (1,3), (-3,1), (-1,-3) are the other; no rotation joins them, so both are needed.
In `sweep` they are run as (a,-b): `sweep 3 1` is drift (3,-1), and `sweep 1 3` is drift (1,-3), which is (3,1) turned by 90 degrees.

Above that, for 156 <= P < 168, the same statements leave (2,2) at 156, 160, 164 and (3,1), (3,-1), (3,3) at 158, 162, 166. From 168 on, axial drifts and
a coordinate 4 are possible.

"15 rows" in `../period-138` uses the Lean exclusion of spans up to 13 in x+y (14 rows). `sweep` does not use it: it has no row limit at all.

## The program `sweep.cpp`

* Cylinder Z^2/<v>, v = (a,-b). Every edge has one fixed direction, because horizontal and vertical moves alternate.
  Cells are added one at a time in helical order, from below and from above.
* A half is a set of strands. For each strand: where it enters and leaves, its exact time (length minus whole periods), and for every two
  strands the largest known lower bound on their time difference (two visits to one cell are at least 4 steps apart). A positive cycle is a contradiction.
* Lower bound for the missing half: Dijkstra over crossing counts, sharpened by complete lists of all halves with few visits (`--stage`).
* Every word has exactly one cut where the lower half has at most CF visits and one more cell brings it above CF. The top halves
  (at most P-CF-1 visits) are stored; the lower halves are run depth first and are neither stored nor merged. At the join all times are known exactly and every bound is
  checked again; a found word is checked from the definition.
* It aborts (`ABORT`, exit code 3) at 62 visits per cell, 47 strands, numbers out of 16 bits, or the memory cap. Nothing is cut silently.

* The published source is the last version. Some runs in `results.txt` used earlier builds; later changes were for speed, memory and the option `--plant`
  only. Each build passed `check.py`, and equal runs on different builds gave equal numbers of states where compared.

The idea (halves on a cylinder, exact time) turned out to be the same as in `strip.cpp`. So this is an independent **implementation**, written without
seeing the other, not a different method. An error in the shared idea would not be seen by the comparison, only by the brute-force control.

## Controls

* `check.py`: all words on any periodic background, P = 4..24, seven drifts, against a brute force from the definition (own code, `brute.py`),
  with every option set used in the real runs: 1092 runs, 371 words, 0 failures.
* `cross_walk.py`: against `walk.cpp`, a plain time-ordered search that uses nothing but the definition (no cylinder, no halves).
  This is the control for the idea that `strip` and `sweep` share. Table in `results.txt`: all lists that finished are equal.
* `cross.py`: word lists of `sweep` (two option sets) and `strip --free --list` , all lists equal (table in `results.txt`).
* White background, P = 104, (2,2): exactly the standard highway.
* `--plant WORD`: controls at the real size. Words of period 142 to 154 on other periodic backgrounds were found by running the ant (`../period-138/planted.c`); `sweep` then
  searches exactly that background, with options like those of the real runs, and must list the word. Words in `planted_words.txt`, table in `results.txt`
  (all found; two attempts stopped at a memory cap that was set too low and say nothing).
* An earlier version of `sweep` had a real bug that these controls caught: the two sides used different rotations at different cuts, so the sharpened bound cut
  too much (6 failures in `check.py`). All runs reported here were made after the correction.
* These controls stop at the periods in `results.txt` (any background) and at 104 (white). At 140 and above the argument is that two programs, written separately, agree.

## Review of `../period-138/strip.cpp`

Read line by line. **One bug found; it does not touch the published runs.**

* Bug: words that are completed while the front side is still being listed are lost. In `run`, `pre` asks for the lower bound of the missing side before it
  looks whether nothing is missing. The empty cut is not in the bound table, so the step is dropped. Example: `./strip 2 0 20 16 --free --list` gives 13 words,
  `./strip 2 0 20 10 --free --list` gives 14 (the right number; lost word `00001001111001111001`). Moving the "all counts zero" test in front of the bound test repairs it.
* Why the published runs are safe: the loss needs a last cell with at least P-CF visits. For a drift with two nonzero coordinates the last cell has both its other
  ports empty, so it has exactly one visit. The runs had P-CF >= 67. A run with a large CF, or an axial drift, is not safe in general; keep P-CF >= 32
  (more than 31 visits to a cell abort anyway).
* Steps checked and found sound: the minimum of 4 steps between visits; the quick order test before a state is built; pivots only at the groups met by the new cell
  (the old matrix is closed); merging (the whole state is compared, including cost, row and shifts); the 128-pair mask at the join; `rep` (only shifts that keep the
  checkerboard; any word can be shifted to a start that is kept); lists with all starts for `--stage`, and the use of their minima as a lower bound
  (a missing entry means "above C"); `--bound` (missing = limit + 1, also inside `--stage`); row counting for `--rows` (depth of the two sides minus 1 or 2, capped values are treated as "any").
* Number ranges: costs, counts and positions fit in 8 bits (P <= 250, 125 crossings, key byte checked). Matrix entries are checked at +-14000 before two offsets are added, and
  that last sum is not checked. In an instrumented copy the largest entry was 599 (P = 104), so there is a wide margin, but it is an assumption.
* `RSZ` and `JC`: too many rows for the table gives an honest `ABORT`.
* Assumptions: the drift has even a+b; nothing else is assumed about the word. `--rows 15` uses the Lean result on spans; `sweep` shows that it is not needed.
* `attack.py`: 5000 random option combinations on 84 small cases (P = 8..22): 161 honest aborts, 2 failures, both the bug above.
* Equal states never met in the runs compared here (`--nomerge` gives the same numbers of states), so merging is harmless and useless.

## How to run

```
g++ -O3 -march=native -std=c++17 -o DIR/sweep sweep.cpp; g++ -O3 -march=native -std=c++17 -o DIR/walk walk.cpp
g++ -O3 -march=native -std=c++17 -o DIR/strip ../period-138/strip.cpp        # strip16: add -DRSZ=16 (for attack.py)
python3 check.py DIR 24
python3 cross_walk.py DIR 3 1 26 30 34 38 42 46
python3 cross.py DIR 3 3 26 30 34 38
S="--stage 25 --stage 35 --stage 45 --stage 55"
DIR/sweep 2 2 104 54 --stage 25 --stage 35 --stage 45                         # finds the highway
DIR/sweep 3 1 154 82 --plant WORD $S                                           # WORD from planted_words.txt
DIR/sweep 2 2 152 79 $S --stage 65 --maxgb 4.8                                # all command lines are in results.txt
```
