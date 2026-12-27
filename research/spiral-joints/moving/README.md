# Moving joints

Question: can a joint in a wall of an expanding spiral move along the wall from lap to lap?
The known 44/76-step joint stands still.

Status words used here: **proved** = checked by Lean; **argument** = short proof on paper, not checked in Lean; **exhaustive** = a
program searched every case inside the stated window; **observed** = simulated for the stated number of laps.

Frame: the ant runs in direction -x along the wall, the outside is +y. `V` is the 32-step clean wall of
the known spirals (4 columns per period, one lap = shift by (2 mod 4, +2)). A joint is a defect between
two clean half-walls. `(dx, dy)` says how the left half is shifted against the right half; a joint is
**flat** if `dy = 0` and a **step** otherwise. `drift s per m laps`: after `m` laps the same picture is
back, moved by `s` columns. Negative = in the ant's direction.

## Answer in short

* **Flat joint in `V` that moves: none found.** The exhausted windows are larger than before (section 3).
* **Steps in `V` do move**, all by 2 columns per lap: down-steps of 1 to 6 rows with the ant, an up-step of 7 rows
  against it. One such object (476/556 steps) was already known, see `../corners/README.md`; the ones here are much shorter.
* **Two other reproducible walls have flat joints that move**, by 1 column per lap against the ant: the 24-step wall
  (six kinds seen, five of them checked twice) and the 4-step wall (one kind). The border between a 24-step wall and the wall of three lines moves too.
  No corners are known for these walls, so this gives no finite start.
* A conservation law mod 4 explains why the 44/76 joint cannot simply start to move.
* In the first collisions tried (moving step against standing joint, step against step) the wall always broke. Later two pairs of steps were found that merge into
  one step (section 3).

## 1. The column law

For a column `x` let `S_x` = sum of `(-1)^(x+y)` over its black squares.

> **Statement 1.** Let the ant start and end outside column `x`. If it ends on the side where it started,
> `S_x` is unchanged mod 4. If it ends on the other side, `S_x` changes by 2 mod 4. The same holds for rows.

*Proof.* The ant turns by 90 degrees at every step, so horizontal and vertical moves alternate. Each visit
to the column therefore covers exactly two squares, one above the other: it comes in sideways, moves once up
or down, and leaves sideways. Turning right makes a square black, turning left makes it white. The signs of
the two squares are opposite. If both turns are equal, the two changes cancel and the ant leaves on the side
it came from. If they differ, the change is +2 or -2 and the ant leaves on the other side. Add up all visits. QED

Statement 1 for columns is also **proved in Lean** (`ColumnLaw.lean`: `column_law_crossing`, right to left, and
`column_law_same_side`; arbitrary boards, standard axioms only). Statements 2 to 4 are paper arguments. A related potential is already
used for periodic words in `PeriodicGrowthResidue.lean` (`residue_sum_x_mod_four`).

> **Statement 2.** While the ant passes a wall once per lap, `S_x` changes by exactly 2 mod 4 in every lap, in
> every column, whatever happens to the wall. So the difference to a clean wall, mod 4, never changes.

A clean `V` has charges `+1, -1, -1, +1` (period 4), and each lap reverses the signs. The clean charges of the two
halves are the same if `dx = 0`, opposite in every column if `dx = 2`, and opposite in every second column if
`dx` is odd (all mod 4). `dx + dy` is even, because the ant keeps the parity of `x + y + heading`; so a flat
joint has even `dx`.

> **Statement 3.** If a joint in `V` moves over a column, what it leaves there below the new clean wall has
> charge = difference of the two clean charges. So a joint with `dx = 2 mod 4` that moves must leave at least two
> black squares in **every** column it crosses, for ever, and with odd `dx` in every second column. A moving joint that
> leaves nothing behind has `dx = 0 mod 4`.

The 44/76 joint has `dx = 6`. It cannot move without such a trail. The same holds for every joint, periodic or
not, whose two sides are out of phase in this way.

*For wall memories:* if squares of a clean wall are flipped so that some column charge changes mod 4 (for example any single
square), then that column never again looks as it would have looked without the flip, for as long as the laps go on: either the wall is
different there, or there is a trail below it.

> **Statement 4.** (i) A joint in `V` that repeats after `m` laps has `s = 2m mod 4`; so for odd `m` it moves, and a standing joint has
> even `m`. (ii) A joint between two different kinds of wall can repeat, up to a shift, only if both walls grow by the same number of
> rows per lap. Of the six walls in `tools/walls.py` (rows per lap 2, 1, 4, 3, 1, 1) none can be paired with `V`.

*Limits.* Statement 3 does not forbid motion. It says what a moving joint must pay. We found no argument that excludes a
flat moving joint with `dx = 0 mod 4`.

Checks: `law_test.py` (20,000 random boards, no violation) and `charge_test.py` (Statements 2 and 3 on the real
joints of `cases.txt`, 40 laps: `S1..S4` with `dx = 2` leave charge 2 in every crossed column, `D4` with `dx = 0` charge 0, `U7` with `dx = 3` charges 0 and 2 alternately as predicted).

## 2. Moving joints that exist

`cases.txt` holds one starting picture for each. All were found by `forward.rs` and checked by `verify_mover.py`, a separate
Python simulator with sets of cells: from lap 13 at the latest to lap 20 or more, the board around the joint equals the board `m`
laps before, shifted by the drift (**observed**). `forward.rs` finds the exact repeat on an infinite wall.

| cases | wall | `dx, dy` | drift | extra steps in the lap word (about) |
|---|---|---|---|---|
| `D1` | `V` | 3, -1 | -4 per 2 laps | 89 / 26 |
| `S1` to `S4` | `V` | 2, -2 | -4 per 2 laps | 56/119 up to 120/223 |
| `D3`, `D4` | `V` | 1, -3 and 0, -4 | -4 per 2 laps | 149/86, 57/160 |
| `D5a-c`, `D6a-c` | `V` | see file | -4 per 2 laps | up to 327/148 |
| `U7` | `V` | 3, +7 | +4 per 2 laps | 82 / 162 |
| `M1` to `M5` | 24 steps | 0 or 2, 0 | +2 per 2 laps | 18/2, 22/22, -2/-2, 38/6, 26/42 |
| `R1` | 4 steps, wall on the ant's right | 0, 0 | +1 per lap | 36 |
| `X1` to `X4` | 24 steps on the left, three lines on the right | 1 or 3, 0 | +2 per 2 laps | |

"About": the ends of the joint word can be cut in several ways.

* A big step is a convex and a concave corner with a short wall between them, and each corner moves 2 squares per lap. That is a
  picture, not a proof, of why all steps have this speed. The convex corners at the ends of a wall in a growing spiral move at the same
  speed, so a step keeps its distance to them.
* A down-step moving left and an up-step moving right make a plateau whose clean top grows by 4 columns per lap.
* The steps leave a trail (8 to 12 black squares per crossed column for `S1..S4`), as Statement 3 demands. The flat joints
  `M1..M5` and `R1` stay inside Statement 3's free case. `M1..M4` left no black square in the columns they crossed (40 laps).
* `collide_step.py`: 110 collisions (13 down-steps against the three standing joints 44/76, 88/152, 120/120 and against `U7`, two timings each;
  `U7` against the standing joints). In no case was there a clean wall on the far side afterwards (`results/collide_step.txt`).

## 3. Searches

### Backward search with exact states (`dfs.rs`)

Same equation and windows as `../fold.rs`: `B` = how far the ant may go back behind its furthest column, rows relative to the
clean wall of the first lap. New: states are compared exactly, not by hashes; a full table only causes repeated work; and a state that
comes back on the current path is reported as a cycle, so steps and other walls inside the window would also be seen.
"Exhaustive" means the program ended by itself with no cap, no time limit and no hash merge.

| laps `m` | shift `s` | `B` | rows | states | joints | |
|---:|---:|---:|---|---:|---:|---|
| 1 | -6 | 5 | -4..1 | 10,695,612 | 0 | exhaustive |
| 1 | -2 | 4 | -6..1 | 31,515,698 | 0 | exhaustive |
| 1 | -6 | 4 | -6..0 | 112,790,573 | 0 | exhaustive |
| 1 | -10 | 5 | -4..1 | 297,112,244 | 0 | exhaustive |
| 2 | 4 | 4 | -4..3 | 128,918,664 | 0 | exhaustive |
| 2 | -4 | 4 | -4..3 | 334,495,744 | 0 | NOT finished (time limit) |
| 2 | 0 | 5 | -4..2 | 11,238,428 | 1 | exhaustive, cycles 2 |
| 2 | 4 | 5 | -4..2 | 25,157,645 | 0 | exhaustive |
| 2 | -4 | 5 | -4..2 | 143,654,912 | 0 | NOT finished (time limit) |
| 2 | 8 | 5 | -4..2 | 13,772,130 | 0 | exhaustive |
| 1 | 2 | 6 | -6..1 | 85,983,232 | 0 | NOT finished (time limit) |
| 1 | 2 | 5 | -6..2 | 119,537,664 | 0 | NOT finished (time limit) |

Other walls, `B = 4` (10 seconds per window):

| wall | laps `m` | shift `s` | `B` | rows | states | joints | |
|---|---:|---:|---:|---|---:|---:|---|
| one line | 1 | 1 | 4 | -2..3 | 1,245 | 0 | exhaustive |
| one line | 1 | -1 | 4 | -2..3 | 4,930 | 0 | exhaustive |
| one line | 1 | 3 | 4 | -2..3 | 889 | 0 | exhaustive |
| one line | 1 | -3 | 4 | -2..3 | 4,158 | 0 | exhaustive |
| one line | 2 | 0 | 4 | -2..6 | 490,745 | 0 | exhaustive |
| one line | 2 | 2 | 4 | -2..6 | 478,507 | 0 | exhaustive |
| one line | 2 | -2 | 4 | -2..6 | 3,241,316 | 0 | exhaustive |
| three lines | 1 | 1 | 4 | -3..2 | 36,591 | 0 | exhaustive |
| three lines | 1 | -1 | 4 | -3..2 | 14,987 | 0 | exhaustive |
| three lines | 1 | 3 | 4 | -3..2 | 20,847 | 0 | exhaustive |
| three lines | 2 | 0 | 4 | -3..3 | 10,485,760 | 0 | NOT finished (time limit) |
| three lines | 2 | 2 | 4 | -3..3 | 11,534,336 | 0 | NOT finished (time limit) |
| three lines | 2 | -2 | 4 | -3..3 | 10,485,760 | 0 | NOT finished (time limit) |
| 48 steps | 1 | 2 | 4 | -3..4 | 17,353 | 0 | exhaustive |
| 48 steps | 1 | -2 | 4 | -3..4 | 410,570 | 0 | exhaustive |
| 24 steps | 1 | 3 | 4 | -2..3 | 32,130 | 0 | exhaustive |
| 24 steps | 1 | -1 | 4 | -2..3 | 71,819 | 0 | exhaustive |
| 24 steps | 2 | 2 | 4 | -2..4 | 11,534,336 | 0 | NOT finished (time limit) |
| 24 steps | 2 | -2 | 4 | -2..4 | 11,534,336 | 0 | NOT finished (time limit) |
| one line, wall on the right | 1 | 1 | 4 | -2..1 | 644 | 0 | exhaustive |
| one line, wall on the right | 1 | -1 | 4 | -2..1 | 852 | 0 | exhaustive |
| one line, wall on the right | 1 | -3 | 4 | -2..1 | 3,351 | 0 | exhaustive |
| one line, wall on the right | 2 | 0 | 4 | -2..2 | 118,070 | 0 | exhaustive |
| one line, wall on the right | 2 | 2 | 4 | -2..2 | 116,826 | 0 | exhaustive |
| one line, wall on the right | 2 | -2 | 4 | -2..2 | 747,559 | 0 | exhaustive |
| one line, wall on the right | 2 | 4 | 4 | -2..2 | 111,589 | 0 | exhaustive |

"Joints" = 0 means none in the window. Another number is not a full count, because paths that merge are followed only once.

Controls (`results/dfs_controls.txt`): for `m = 2, s = 0` it finds the 44/76 joint; in the 4-step wall it finds the
moving joint `R1` and in the 24-step wall moving joints; the numbers of states agree with `../results/fold_sweep.txt`.

### Forward search (`forward.rs`)

Every content of a small window between two clean half-walls is run for up to 60 laps on an infinite wall. This covers every `m` and `s` at once, but
only joints that fit into the window in at least one lap.

| wall | contents | columns | rows | `dy` | trials | standing | moving | unresolved | deep-read |
|---|---|---:|---|---:|---:|---:|---:|---:|---:|
| `V` | all | 4 | +1..-3 | 0 | 8,388,608 | 87,728 | 0 | 0 | 58,027 |
| `V` | all | 4 | +1..-3 | 2 | 8,388,608 | 0 | 0 | 3 | 48,290 |
| `V` | all | 4 | +1..-3 | -2 | 8,388,608 | 0 | 55,689 | 307 | 34,639 |
| `V` | neutral | 8 | +1..-3 | 0 | 51,840,000 | 2,251 | 0 | 0 | 461,791 |
| `V` | neutral | 10 | +1..-2 | 0 | 4,194,304 | 73 | 0 | 0 | 27,772 |
| `V` | neutral | 10 | +0..-3 | 0 | 4,194,304 | 22 | 0 | 0 | 65,630 |
| `V` | neutral | 24 | +0..-2 | 0 | 2,125,764 | 0 | 0 | 0 | 45,889 |
| `V` | all | 5 | +1..-2 | 0 | 8,388,608 | 43,292 | 0 | 0 | 49,879 |
| `V` | all | 3 | +1..-3 | -6 | 262,144 | 0 | 8 | 0 | 1,246 |
| `V` | all | 3 | +1..-3 | -5 | 262,144 | 0 | 14 | 12 | 900 |
| `V` | all | 3 | +1..-3 | -4 | 262,144 | 0 | 133 | 14 | 895 |
| `V` | all | 3 | +1..-3 | -3 | 262,144 | 0 | 34 | 0 | 533 |
| `V` | all | 3 | +1..-3 | -2 | 262,144 | 0 | 2,795 | 0 | 865 |
| `V` | all | 3 | +1..-3 | -1 | 262,144 | 0 | 5,319 | 1,605 | 3,234 |
| 24 steps | all | 4 | +1..-3 | 0 | 8,388,608 | 0 | 10,853 | 0 | 1,182,398 |
| 48 steps | all | 4 | +1..-3 | 0 | 8,388,608 | 0 | 0 | 0 | 0 |
| one line | all | 4 | +1..-3 | 0 | 2,097,152 | 0 | 0 | 0 | 14,538 |
| three lines | all | 4 | +1..-3 | 0 | 2,097,152 | 0 | 0 | 0 | 79 |
| 4 steps (right) | all | 4 | +1..-3 | 0 | 2,097,152 | 0 | 4 | 0 | 1,226 |
| 4 steps (right) | neutral | 8 | +1..-3 | 0 | 3,359,232 | 0 | 18 | 0 | 1,911 |
| one line | neutral | 8 | +1..-3 | 0 | 3,359,232 | 0 | 0 | 0 | 8,994 |
| three lines | neutral | 8 | +1..-3 | 0 | 3,359,232 | 0 | 0 | 0 | 1,355 |
| 24 steps / three lines | all | 3 | +1..-3 | 0 | 262,144 | 0 | 4,186 | 0 | 6,765 |
| three lines / 24 steps | all | 3 | +1..-3 | 0 | 262,144 | 0 | 0 | 0 | 234 |

Three-column runs with `dy` not 0 that gave neither moving nor unresolved cases are left out of the table (`V`: `dy` = -8, -7, 1..8).

`neutral` means: only contents with the clean charge in every column. By Statement 3 this loses no flat moving joint, as long
as the joint leaves nothing behind and fits the window. It makes the search about 290 times smaller for 4 columns and 5 rows.

Controls: the program finds the 44/76 joint and the pairs 88/152 and 120/120 in `V`, and nothing else flat.

### All speeds in larger windows (`forward2.rs`)

`forward2.rs` is `forward.rs` with one addition. A trial whose picture never repeats is followed for 72 more laps, and its turning word is cut into pieces between runs of
`V`. So two pieces that drift apart are recognised, and the speed of each is printed. This settles the "unresolved" cases above that were looked at again: the 1,605
for `dy` = -1 are a standing joint (93 steps in both laps) and a step of 45/117 steps that run away from each other.

Every content of 4 columns, rows +1..-3, for `dy` = -8 to 8, and 6 million random contents of 12 columns, rows +4..-4, for each `dy` from -8 to 11 and each possible `dx`:
382,606,336 trials, 60 laps each. **All pieces, single or in pairs, have speed 0, +2 or -2 columns per lap.** All 37,701 unresolved cases are pairs that
separate; none stays irregular. Summary: `results/forward2_speeds.txt`.

New up-steps, all moving against the ant: `U5` (repeats every lap; the other joints and steps in `cases.txt` for `V` need two), `U8` and `U11`. `verify_mover.py` confirms the three.

### Collisions of two pieces (`collide2.rs`, `collide_deep.rs`)

`pieces.txt` lists 40 joints and steps from the sweep. They give 272 pairs that run into each other. Each pair was tried at 16 distances and 2 phases with
nothing else changed, then at random with 1 to 9 squares changed near and between the two pieces.

* **Two steps can merge into one** without any help, and the wall stays whole. `U11` + `D4` becomes `U7` in all 32 settings. `U5` + `D4` becomes a step up by one row that
  repeats every lap, in 16 of the 32 settings; in the others the wall is lost. All other pairs lose the wall or go too deep when nothing is changed.
* With changed squares there are a few more outcomes, all rare: two steps leave one standing joint (`U7` with a step down by 7), two steps become a step down, a standing joint
  and a step end up with the step on the other side, or two steps run apart. The changed squares lie next to the pieces, so we cannot say that pieces went through each other.
* **Never more than two pieces were left.** An emitter, or anything else that makes pieces, would need that.

| log | trials | pairs | followed down to |
|---|---:|---:|---|
| `results/collide2_long.txt` | 413,674,497 | 168 | 14 rows |
| `results/collide2.txt` | 62,518,266 | 272 | 14 rows |
| `results/collide_deep.txt` | 138,609,571 | 272 | 70 rows |

In about one trial in six the ant goes deeper than the program follows. This hardly changes between 14 and 70 rows, so most of these runs probably leave the wall for good,
but they were not followed.

`results/collide2_long.txt` was made before two errors were found. 13 pieces could not be set up, because their picture was cut off at the bottom. And a wall word cut off
at the end of a lap was counted as a piece (15 or 17 steps), so its 549,349 cases of "speeds 2 2" and 4 of "-2 -2" are single pieces.

`verify_collide.py` replays, with the separate simulator, `U5` + `D4` at six distances and the logged example of every outcome with changed squares. One line of `results/collide_deep.txt` ("speeds 0") does not
replay, because that log keeps only 14 rows of the picture; `results/collide_deep_example.txt` has the same start with 70 rows and does. The program now logs 70 rows.

## 4. Limits

* The programs are not verified. `forward.rs` gives up on a trial if the ant reads more than 14 rows below the top of the wall ("deep-read" in the
  logs), leaves a band of about 60 rows, goes 58 columns back, or runs 160 columns ahead without finding the clean word again.
* Flat joints in `V` that need more room than the windows above, or a trail for which Statement 3 forbids the neutral start, are not excluded.
* `V` in the window `m = 2`, `s = -4`, rows -4..3 is not finished.
* No joint inside the 48-step, 20-step (one line) or three-line walls was found, but these searches are small.

## 5. Run

    python3 walls_spec.py PATH/TO/nasqret-langton/tools > walls.spec
    rustc -O -C target-cpu=native forward.rs -o forward.exe
    ./forward.exe walls.spec 0 all 3 1 3 -1 60       # V, all 3-column windows, step of -1
    ./forward.exe walls.spec 0 neu 8 1 3 0 60        # V, flat, neutral contents of 8 columns
    K=4 rustc -O -C target-cpu=native dfs.rs -o dfs.exe
    ./dfs.exe 0 2 0 4 0 0 24 60                      # wall 0 = V, m s B rows-above rows-below log2(table) seconds
    python3 verify_mover.py all 22;  python3 law_test.py;  python3 charge_test.py;  python3 collide_step.py 45
    lake env lean research/spiral-joints/moving/ColumnLaw.lean      # from the repository root, after `lake build LangtonsAnt`

If `dfs.exe` stops with "K too small", compile with a larger `K` (up to 9).
Walls: 0 `V`, 1 24 steps, 2 48 steps, 3 one line, 4 three lines, 5 one line with the wall on the right (numbering of `tools/walls.py`
by Bartosz Naskręcki, <https://github.com/nasqret/langton>).
