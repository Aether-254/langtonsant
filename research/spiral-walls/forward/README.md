# Walls and rooms, searched forwards

More walls were found later, see [`../more-walls/`](../more-walls/README.md).

Two questions from <https://github.com/nasqret/langton>: is there a spiral with another kind of wall, and is there a third
fate besides highway and spiral? In a spiral the ant runs along the wall of the lap before and builds the next one. Six walls
that can be rebuilt like this were known (`tools/walls.py` there).

Everything here is computation. The walls themselves are proved in Lean in [`../data-walls-lean/`](../data-walls-lean/README.md). Every file says how to run it in its first lines.

**Results in short.** There are more walls: twelve with at most 48 steps per period, six more than before with one turn word
each lap and two endless families. In both families the wall carries any sequence of bits, and every lap copies it. No corner
for any wall other than V was found that makes a spiral possible (convex corner). Concave ones exist, see [`../corners/`](../corners/README.md).

## 1. Walls

`words.rs` lists every turn word with at most N steps per period, whose wall is rebuilt by every lap, moved outwards by at
least one row, with white squares outside. It has no limit on the size of the wall. N = 48 is finished (EXHAUSTIVE for this
class, program not verified, exact states, no hashing). The number of steps is always a multiple of 4, so 49 to 51 are
covered too.

"West" means that the ant goes west with the outside to the north, so the wall is on its left. "Along" is how far the wall
moves east per lap, modulo its period.

| name | way | steps | squares | squares per step | rows per lap | along | known? |
|---|---|---:|---:|---:|---:|---:|---|
| E4 | east | 4 | 2 | 0.500 | 1 | 1 mod 2 | yes, "one line, wall on the right" |
| **W16** | west | 16 | 4 | 0.250 | 1 | 3 mod 4 | **new** |
| L20a | west | 20 | 2 | 0.100 | 3 | 1 mod 2 | yes, "one line" |
| L20b | west | 20 | 2 | 0.100 | 1 | 1 mod 2 | yes, "three lines" |
| W24 | west | 24 | 4 | 0.167 | 1 | 3 mod 4 | yes, "24 steps" |
| V | west | 32 | 4 | 0.125 | 2 | 2 mod 4 | yes, all known spirals |
| **E40** | east | 40 | 6 | 0.150 | 1 | 5 mod 6 | **new** |
| **E44** | east | 44 | 8 | 0.182 | 1 | 7 mod 8 | **new**, E40 with one more `LRRL` |
| W48 | west | 48 | 4 | 0.083 | 4 | 2 mod 4 | yes, "48 steps" |
| **W48b** | west | 48 | 8 | 0.167 | 1 | 5 mod 8 | **new**, W24 with every piece twice |
| **E48** | east | 48 | 4 | 0.083 | 1 | 3 mod 4 | **new** |
| **E48b** | east | 48 | 10 | 0.208 | 1 | 9 mod 10 | **new**, E40 with two more `LRRL` |

    W16  RRRRLRLRLLLLRLRL
    E40  RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL
    E44  RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRLLRRL
    W48b RRRRLRRRRLLLLRLLLLRLRRRRLRRRRLLLLRLLLLRLLRRLLRRL
    E48  RRRRLLRLRRRRLLLLRLRRLLLLRRLRRRRLLLLRLRRRRLLLLRLL
    E48b RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRLLRRLLRRL

Mirror images do not count: the mirror image of a wall on the left is a wall on the right for the ant that turns left on
white. That is why the two directions have different walls.

`check_walls.py` builds each wall from its turn word and gives it to the separate simulator in nasqret/langton. All twelve
pass its test of 8 laps along 900 columns. That test puts the ant back by hand after every lap, as four corners would do.

### Walls that alternate

`census.rs` looks for walls that repeat after several laps. Its nodes are walls with S columns per period and the ant's
parity, its edges are laps, and cycles are the walls that repeat. Squares are filled in only when the ant reads them, so all
walls are covered. The tables below give the windows that were finished (queue empty).

| S | D | laps used | walls in the graph | repeating walls, by turn words |
|---:|---:|---|---:|---|
| 2 | 4, 6 | all | 140, 8,735 | E4, L20a, L20b, and mixtures with laps that lose rows |
| 4 | 3, 4 | all | 260, 10,611 | the same, V, W24, W48, W16 (D = 4) |
| 6 | 3 | all | 2,252 | the same lines, and the 28/44 pair |
| 2 | 8 | gain a row | 4,510 | E4, L20a, L20b |
| 4 | 5 | gain a row | 25,063 | E4, L20a, L20b, V, W16, W24, W48 |
| 6 | 4 | gain a row | 53,187 | E4, L20a, L20b, E40, 28/44 pair |
| 8 | 3 | gain a row | 10,748 | E4, L20a, L20b, V, W24, W48, W48b, 32/64 pair |

Not finished (cap reached, so no statement): S = 4, D = 6; S = 10, D = 3; S = 2, D = 12; S = 6, D = 4 with 3 variants. The
rows "S = 6, D = 4", "S = 8" and "S = 2, D = 8" use 1 variant. The known walls are the positive control: each program finds
all of the six that fit in its range, and `words.rs` and `census.rs` agree wherever both apply.

Limits: a lap may only read the top D rows; a lap starts on a wall that is still whole (or, with 3 variants, white behind the
ant), at one of the squares of the top D rows or the row above; a lap may take at most 4000 steps to become regular; laps that
double the period of the wall are dropped; only cycles of up to 3 laps are listed. Without the condition "every lap gains a
row" the ant can also take rows off a line: then `XX` can lose a row (4 steps) and gain three (20 steps) in turn, and so on.

When every lap has to gain a row, the only alternating walls found are the pairs with 28 and 44 steps for 6 squares and with
32 and 64 steps for 8 squares. Both belong to the first family below.

### To and fro

The census also mixes laps to the west and to the east on the same side of the wall. Two bands of black lines are pushed
outwards by one row for every way there and back: three lines and a fourth one two rows below them, and four lines
(`band.py`, a separate simulation: 20 rows in 40 runs, OBSERVED). E4 is used one way and L20b the other way, one of the two
between the lines. Behind the band the squares are white again. If there were ends that turn the ant round every time, a
finite band would move up. With both ends moving alike this would be another highway, with ends that drift apart it would be
a growing shape that is not a spiral. A plain cut turns the ant round once or twice. No end that works for ever is known.

`ends.rs` searches for ends that repeat after every single turn: run in, a word T of at most N steps, run out, and the next
turn the same, one row higher and an odd number of columns (at most 11) to the side. It needs no board and makes no
assumption about the size of the end. EXHAUSTIVE for these N. No end that survives the check was found:

| band | end | longest word | nodes | ends found |
|---|---|---:|---:|---:|
| 1 | left | 40 | 1,561,855,339 | 0 |
| 1 | right | 36 | 112,221,082 | 16 candidates, all rejected |
| 2 | left | 36 | 240,608,589 | 0 |
| 2 | right | 36 | 102,608,437 | 0 |

The 16 candidates are for band 1, right end, 33 or 35 steps, all with the largest shift tried (11 columns per turn). The search keeps a word when
a square lies too far away to decide, so a word that it lists still has to be checked. `check_ends.py`, a separate
simulation, rejects all 16 at the first free turn. (The checker has no positive control, because no end that works is known.)

Control: the same program with V walls (`./ends 0 left 12`) finds the known concave corners with 27 and 49 steps, and
no other place to leave the first wall. Ends that repeat only after two or more turns are not covered.

## 2. Two walls that carry data

`data_wall.py`. Take the pieces

    A = RRRRLRRRRLLLLRLLLLRL  (2 squares)      B = LRRL  (2 squares)
    X = RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL  (6 squares)

* **West.** For every sequence of A and B there is a wall along which the ant's turns are this sequence. The lap leaves the
  wall for the same sequence with A and B exchanged, one row further out and one column further east. After two laps the
  sequence is back. In the picture a slot of two squares is black for B and white for A; two rows below it is the other way
  round. W24 is `AB`. (A alone alternates with B alone here; the "one line" with A on every lap is a different wall.)
* **East.** For every sequence of X and B there is a wall along which the ant's turns are this sequence. The lap leaves the
  wall for the same sequence, one row further out and one column further west. E4 is B alone.

So in these walls every lap copies a message of any length, and the message moves along the wall by one column per lap,
against the ant's direction. The marks known in the V wall are single joints.

Status: EXHAUSTIVE for all periodic sequences of up to 12 pieces, exactly and for endlessly many laps. Every piece touches at
most 7 columns and 5 rows and every lap moves one row and one column, so whether a square is right depends on at most 8
neighbouring pieces. Every such group appears in a periodic sequence of 12, so the check covers all sequences. This is a
finite check by a program. Both families, and all twelve walls above, are now proved in Lean:
[`../data-walls-lean/`](../data-walls-lean/README.md). SAMPLED: random strips of 400 pieces ran 20 laps as predicted.

This is about endless walls. No finite start with such a wall is known, because no convex corners are known.

## 3. When a corner can repeat

If the corner between two sides with the same wall (rise h rows per lap, moving t columns east per lap, period s) looks the
same after m laps, then s divides m(t + h) and m(t - h): the corner moves outwards by h squares along both sides, and the wall
must fit again. So m is a multiple of 2 for W16, W24, W48 and E48, and of 3 for E40. A search for corners that repeat every
lap cannot find one for these walls. For V, L20a, L20b and E4 there is no such condition. (`check_walls.py` prints m.)
This assumes that the wall is strictly periodic up to the corner.

## 4. Corners and closed rooms

All of this is SAMPLED unless it says otherwise, and negative.

**One corner** (`room_corner.rs`). Two half-infinite walls meet at a corner, random squares are flipped there, and the ant
runs around it. After every lap it is put back to the start of the first side. A corner that survives 8 laps runs again for up
to 80 laps in a larger room.

| wall | trials | most laps survived | repeating corners |
|---|---:|---:|---:|
| V | 145,408 | 8 | 0 |
| W24 | 91,136 | 13 | 0 |
| W16 | 156,672 | 8 | 0 |
| L20a | 96,256 | 7 | 0 |
| L20b | 93,184 | 5 | 0 |
| W48 | 189,440 | 3 | 0 |
| E4 | 449,536 | 6 | 0 |
| E40 | 156,672 | 5 | 0 |
| E48 | 201,728 | 3 | 0 |

Control: `./room_corner V32 load 1 5 V32 results/v_corner.txt` puts a corner of the 12-square spiral into the same room, and it
survives all 80 laps for the right position. But the random search does not find a corner for V either. So these numbers say
little about whether corners for the other walls exist.

**Closed rooms** (`rooms.rs`). A rectangle with sides of 30 to 89 squares, all phases of the four sides, random corners.
"Corners in a row" counts how often the ant went from a regular run along one side to a regular run along the next.

| wall | rooms | ended on the highway | most corners in a row along this wall |
|---|---:|---:|---:|
| V | 91,200 | 91,200 | 8 |
| W24 | 181,760 | 181,760 | 26 |
| W16 | 57,280 | 57,280 | 10 |
| L20a | 94,144 | 94,144 | 10 |
| L20b | 38,720 | 38,720 | 5 |
| E4 | 79,552 | 79,552 | 8 |
| E40 | 58,688 | 58,688 | 8 |
| E48 | 58,432 | 58,432 | 2 |

Control: `./rooms V32 load ../../spiral-joints/seeds.txt 2000000` runs nine known spirals in the same program. All nine are
still going after 2 million steps, with more than 600 corners in a row.

**Finite bands** (`bands.rs`). One to seven lines of 24 to 73 squares with random ends: 274,432 bands, all ended on the highway.
The ant crossed the band at most about 110 times before.

## Files and running

`rustc -O -C target-cpu=native FILE.rs`, then for example

    ./words 48                                    # 5 minutes; ./words 40 takes 10 seconds
    ./census 4 5 6000000 3 1                      # S, D, node cap, variants, least gain per lap
    python3 check_walls.py /path/to/nasqret/langton/tools
    python3 data_wall.py
    python3 band.py
    ./rooms W24 180 11 1000000                    # wall, seconds, seed, cap
    ./room_corner W24 90 7 8                      # wall, seconds, seed, laps
    ./ends 1 left 34                              # band, side, longest word

`wall.rs` holds the walls and is included by `rooms.rs` and `room_corner.rs`. `results/` has the outputs.

Large parts of this work were done by AI agents.
