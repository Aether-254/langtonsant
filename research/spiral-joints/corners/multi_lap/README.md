# Joints, corners and the moving step: a conserved quantity and three tests

A *joint* is the 44/76-step defect of [`../../README.md`](../../README.md); `V` is the 32-step wall word; a *concave
corner* is a notch that moves by (2, 2) per lap. Earlier experiments ([`../README.md`](../README.md),
[`../single_joint/`](../single_joint/README.md)) always ended on the highway when a joint met a corner. Here we ask what a
surviving collision would have to look like, and look for it.

Status words: **argument** = proof on paper, not formalised, with one small finite check by computer; **exhaustive** = a
program (not verified) searched the whole stated window; **tested** = simulation of the listed cases only.

## 1. A conserved class (argument)

Turn the picture so that the wall before a corner runs in direction -x (outside +y) and the wall after it in
direction +y (outside +x). On a clean wall mark the squares where the ant starts a new period `V`.

**Finite check** (`residue_law.py`). Let the board be a clean wall. If the next lap also reads `VVV...`, its marks are the
old marks shifted by (2 mod 4, +2). All 4 offsets in x and all heights from -60 to 20 were tried; beyond that the ant only
sees white squares.

**Law.** Take any laps t, t+1, ... that begin on the clean part of the wall before the corner and end on the clean part of
the wall after it, with marks P_t and Q_t there. Then the class of Q_t - P_t in the group

    { (dx, dy) }  modulo  { (a, b) : a, b even, a + b = 0 mod 4 }

is the same in every lap. In numbers: dx mod 2, dy mod 2 and dx + dy mod 4 never change.

*Proof.* By the check P moves by (2 mod 4, 2) and, on the turned wall, Q moves by (2, 2 mod 4). Both lie in the subgroup.
Marks on one wall in one lap differ by multiples of 4 along the wall, which also lie in it. QED

It does not matter what happens in between: a corner of any period, a collision, or squares flipped by hand. The law ends
when one of the clean walls is destroyed. For a defect inside one straight wall (a joint or a step), the same proof gives
that its displacement is conserved modulo (4, 0).

Classes, written (dx mod 2, dy mod 2, dx + dy mod 4):

| object (lap words in turns) | displacement | class |
|---|---|---|
| `V`; double joints 88/152 | | (0, 0, 0) |
| fixed single joint 44/76, on either wall | (-6, 0) | (0, 0, **2**) |
| step 476/556 | (-10, 38) | (0, 0, 0) |
| step 468/548 (new) | (-12, 38) | (0, 0, **2**) |
| step 96/176 (new) | (-6, 8) | (0, 0, **2**) |
| step 182/222 (new) | (-13, 9) | (1, 1, 0) |
| moving joint 62/134 (new, see 3) | (-9, -1) and (-13, -1) | (1, 1, **2**) |
| corners 27, 79, 87, 139, 147, ... | | (0, 1, 1) |
| corners 49, 57, 109, 117, 137, 141/221, staircases tested | | (1, 0, 1) |
| corners 113/193, 165/245 (new) and others | (-3, 10), (-7, 14) | (1, 0, **3**) |
| corners 143/223, 167/247 (new) and others | (-4, 15), (-10, 9) | (0, 1, **3**) |

Horizontal and vertical moves alternate, so dx + dy is odd for every concave corner: 1 or 3. **Both occur.** The earlier
remark that all 37 tested words have dx + dy = 1 is true for those words, but it is not a rule: corners with 3 exist as soon
as two laps are allowed (section 2).

**What follows**

* A corner that repeats after m laps has one class for all its laps (141 and 221 agree).
* A corner with dx + dy = r that has taken in k fixed single joints and sent out j has dx + dy = r + 2(k + j) mod 4
  afterwards, and the same dx, dy mod 2 (moving joints of class (1, 1, 2) are different: they flip dx, dy mod 2 too). So one single joint that vanishes in a corner always turns the value 1 into 3 or
  3 into 1. It can never leave the corner as it was, nor turn a 49-step into a 57-, 137- or 141/221-step corner.
* Two single joints, or one double joint, may vanish and leave the old corner.
* A 27-step corner can never become a 49-, 57-, 137- or 141/221-step corner, by fixed joints or by flips near the corner.
* For a step or a joint in a straight wall: the total displacement is conserved modulo (4, 0). A step that swallows one single joint
  must change its dx by 2 mod 4. That is what happens to 476/556 in section 3.

**What does not follow**

* That any of the allowed changes happens. All undisturbed collisions we ran end on the highway.
* That a corner repeating after **one** lap can have dx + dy = 3. None is known, none exists in the windows of section 2, and we
  have no proof that there is none. Two simple ways to prove it fail: `residue_states.py` finds window states that are reached
  with both values (8,836 of 928,648 for (B, H) = (6, 4), 49,224 of 5,041,413 for (4, 8); none of them returns to a wall), and
  `flow_mod4.py` shows that counting passages modulo 4 allows both.
* Anything about collisions after which a wall is no longer clean.

**Tested.** `residue_law.py` follows the class lap by lap while the 49-step corner of `T_2888` is turned by flips into the 137- and the
141/221-step corner (words of 105 to 2101 turns appear in between), and during 24 collisions. It never changed as long as
the lap began and ended on clean walls (`results_law.txt`).

`../../moving/` contains a different conservation law (for single columns), found independently at the same time.

## 2. Corners that repeat after two laps

**Known steps are corners.** The 476/556 step is the 141/221 corner, one `V`, and the 303-step convex corner.

**New corners** (tested). `flips.rs` flips one, two or three squares near an object between two laps and keeps what is still regular about 30
laps later. This gives 13 two-lap corners besides 141/221; `corners_found.txt` lists the words. Several belong to a pattern.
Let `N` be the 86/166-step piece (`families2.py` prints it) and `Q`, `C` as in `../README.md`. Then

    [V[0:22]] Q^i N Q^j C        113/193, 143/223, 135/215, 165/245, ...     dx + dy = 3
    Q^i N V[22:] V^k C           123/203, 155/235, 153/233, ...              dx + dy = 3
    [V[0:22]] Q^i T C            119/199, 141/221, 149/229, ...              dx + dy = 1

(T: 92/172 steps) repeat every two laps in the local model for all i < 4, j < 6 (first line), i < 3, k < 4 (second), i < 4 (third),
30 laps each (`results_families.txt`). We expect them for all i, j, k, but have not proved it. `boards/corner_165_245.txt` is a finite
spiral (3551 black squares) with such a corner, run for 6 million steps by `check_closed.py`, which shares no code with the builder.

**Backward search** (exhaustive in the windows below). `cfold2.rs` follows the ant along an unknown board, lap 2 behind lap 1, and demands
A0(z) = A_m(z + (2m, 2m)), white outside. Full states are compared, not hashes. "Exhausted" means the queue ran empty with
no limit on word length. Window: B1, B2 = backtrack of each lap in diagonals; H1 = extent of lap 1 on a diagonal; U =
extent of both laps together.

| m | B1, B2 | H1, U | exact states | result |
|---|---|---|---:|---|
| 1 | 3, 3 | 13, 13 | 9,246,376 | exhausted |
| 1 | 3, 3 | 14, 14 | 23,718,319 | exhausted |
| 1 | 4, 4 | 8, 8 | 4,941,532 | exhausted |
| 1 | 4, 4 | 9, 9 | 17,275,413 | exhausted |
| 1 | 5, 5 | 6, 6 | 10,276,032 | exhausted |
| 1 | 5, 5 | 7, 7 | 77,785,396 | exhausted |
| 1 | 6, 6 | 4, 4 | 933,839 | exhausted |
| 1 | 6, 6 | 5, 5 | 16,751,730 | exhausted |
| 1 | 7, 7 | 4, 4 | 6,547,219 | exhausted |
| 1 | 8, 8 | 4, 4 | 45,975,595 | exhausted |
| 2 | 3, 3 | 4, 6 | 22,161,083 | exhausted |
| 2 | 3, 3 | 4, 7 | 123,620,450 | exhausted |
| 2 | 3, 3 | 5, 6 | 54,122,182 | exhausted |
| 2 | 3, 4 | 4, 6 | 180,000,000 | **not complete**, limit of states; complete up to 38 free reads, nothing found |

In every exhausted window all solutions are the known one-lap corners `[V[0:22]] Q^j C`. For m = 2 they come back as solutions with
two equal laps; this is the control. (There are at most 144 states from which a wall can be reached, and all words with up to 300
free reads were listed, so another kind of word would have shown up.) No solution leads back to the wall before, which would be a
moving step.
Second control: the program accepts the 141/221 corner, in both orders, but only in windows (6, 10; 6, 8) and (10, 6; 7, 9), far too large to
exhaust; 120 million states there cover only 19 free reads. The smallest new corner, 111/151, is accepted in (3, 6; 4, 7), next to the
exhausted (3, 3; 4, 7). So these searches do **not** contradict the new corners, and they say nothing about larger windows.

**Trains of joints.** A corner that turns each incoming joint into an outgoing one repeats only after many laps (one fixed single joint per
6 + 4n squares of wall, 2 squares per lap). We did not search for that.

## 3. Joints against steps in a long wall

`step.py` simulates two long walls with a step between them. The step moves 2 squares per lap against the ant, so only a joint
in the wall **before** it is ever met; a joint after it stays behind untouched (control: 8 runs of 50 laps per step).

| step | single joint (2 different collisions, 12 runs) | double joint (2, 8 runs) | two single joints, gaps 0..12 V | three single joints |
|---|---|---|---|---|
| 476/556 | all highway | all highway | 102 of 102 highway | 104 of 104 highway |
| 468/548, 96/176, 182/222 | all highway | all highway | not run | not run |

Layouts whose joints would overlap are left out. **No undisturbed collision survives.** Finite spirals confirm this:
`closed_step.py` builds L-shaped starts with 30 periods of `V` before the object, `check_closed.py` runs them. All 12 with a single joint and all 12
with a double joint, for 476/556, 96/176 and the 165/245 corner, end on the highway, with the lap lengths of the local model
(`results_closed_step.txt`, `results_closed_new.txt`).

**With two squares flipped during the collision** (every choice of one or two squares near the object, `flips.rs`; boards from `export.py`):

| before the flips | flip choices tried | regular afterwards |
|---|---:|---|
| 476/556 step + single joint | 469,342 | 1: the step 468/548 |
| 476/556 step + double joint | 470,998 | 41: the 476/556 step again |
| 49-step corner + single joint | 34,450 | none |
| 49-step corner + double joint | 59,902 | 5: 49 again; 1: the 117-step corner |
| 27-step corner + single joint | 23,508 | 1: the 167/247 corner |
| 27-step corner + double joint | 43,866 | 2: 27 again; 2: the 171/251 corner |

(laps 23 and 25 or 26 of a few chosen layouts; `results_flips.txt`)

The single-joint survivors are never the old object, as the law demands; double joints do give back the old object.
`check_flips.py` replays three of these cases in Python.

**A moving joint.** One of the flips near the 96/176 step splits it into the step 182/222 and a joint with lap words of 62 and
134 turns, which moves **with** the ant, 4 squares every 2 laps, while the wall behind it lies one square lower. It has
the displacement (mod 4), period and speed of case D1 in `../../moving/`, found there independently, and is probably the same
object; the squares were not compared. It does not need
a concave corner: `boards/mover_62_134.txt` is a finite spiral with four convex corners (2350 black squares) that
carries it, run for 6 million steps (`results_boards.txt`; also `boards/step_96_176.txt`, 2898 black squares). It never reaches the next convex corner, which moves away at the same speed, but it does
catch fixed joints: four finite spirals with one fixed joint 12 periods ahead of it all end on the highway
(`closed_mover.py`, `results_closed_mover.txt`).

`collide.py` lets all these objects meet in the local model, all parities:

| layout | runs | highway |
|---|---:|---:|
| moving joint, fixed joint or double joint against joints, 4 steps, 7 corners (`sweep`) | 232 | 232 |
| moving joint against two fixed joints, or two moving joints against one (`sweep3`) | 144 | 144 |
| 27 two-lap corners against a single or double joint before or after them (`corner_joints.py`) | 432 | 432 |
| 141/221 and 165/245 against up to two joints (`alternating.py`) | 256 each | all that fit |

With two flips the moving joint can pass through a fixed joint and both survive (3 of 93,653 trials).

**Longer runs.** `trace_pieces.c`, a third simulator, prints every piece of a lap that is not `V`. `mover_62_134.txt` ran for 100 million
steps: in 1,183 laps the joint went from column 188 to column -2176, always 36 periods of `V` before the next corner, while the
wall behind it grew from 20 to 1202 periods. `corner_165_245.txt` and `step_96_176.txt` ran regularly for 60 million steps.
The joint therefore moves for as long as we looked, but it is a regular motion: these spirals are not a third kind of
long-term behaviour next to highways and regular spirals.

## Limits

* The law is a paper argument with a finite computer check. Nothing here is checked in Lean. (The moving joint is proved separately, for its own finite start of 564 squares:
  [`../../moving-joint-lean/`](../../moving-joint-lean/README.md).)
* "Survives" means 26 to 80 laps in the local model, or the stated number of steps for the finite boards. One flipped 49-step corner looked regular
  for 33 laps, with a different wall after it, and then ended on the highway.
* The local model forces the first three `V` of each lap and starts from walls that fit the planned laps.
* Triples of flips are random samples; pairs are complete only for the squares visited near the object in two laps.
* The certificate `verify_board.py` of SyntaxDavi was not run on the new boards.

## Running

    python residue_law.py PATH/T_2888.txt          python flow_mod4.py          python residue_states.py WORKDIR 6 4 4 8
    rustc --edition 2021 -O cfold2.rs && ./cfold2 1 3 3 4 4 100000 && ./cfold2 2 3 3 4 6 30000000
    W1=<141-turn word> W2=<221-turn word> ./cfold2 2 6 10 6 8 0            (the two words of a corner in corners_found.txt)
    python step.py single                          python step.py single step_words3.txt
    python collide.py "[('m',0,20),('j',0,16)]" 60  python families2.py          python check_flips.py
    python closed_step.py BOARDS OUT step_words3.txt && python check_closed.py 1000000 OUT/*.txt
    python closed_mover.py BOARDS OUT

`python collide.py sweep`, `python collide.py sweep3` and `python corner_joints.py` (1 to 3 minutes each) give the tables above. `BOARDS` holds `L_594.txt` and `plus_1142.txt` from <https://github.com/SyntaxDavi/langtons-ant-spirals> (Davi Arthur Muller, CC BY 4.0; not copied
here). `cfold2` writes a scratch file of 40 to 100 bytes per state (set `STORE`).
