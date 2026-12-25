# Walls that carry any sequence, proved in Lean

[`DataWalls.lean`](../../../DataWalls.lean) proves the two endless families of walls that
[`../forward`](../forward/README.md) found and checked by program, and all twelve single walls listed there.
Lean 4.36.0, core library only, no `native_decide`, no `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

A **lap** here is one pass of the ant along a wall that is infinite in both directions. Every lap starts far away at one end
and never turns a corner. **No finite start follows from this**: that would need convex corners, and none are known for these
walls except V.

    A = RRRRLRRRRLLLLRLLLLRL  (2 squares)      B = LRRL  (2 squares)
    X = RRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLRLRRL  (6 squares, `X6` in the file)

## What is proved

| theorem | content |
|---|---|
| `west_walls` | For every `c : Int -> Bool` and every lap `k` in `Int` there is a complete two-sided path of the ant whose turns are the pieces given by `c` (A or B, exchanged on odd laps). It gives the place and heading at the start of every piece, the board before and after the lap, white squares outside, and the wall for the exchanged sequence, one row out and one column east. Two laps move the board and the path by (2, 2). |
| `east_walls` | The same for X and B. Every lap leaves the same sequence, one row out and one column west. |
| `west_injective`, `east_injective` | Different sequences give different walls, before every lap. |
| last part of `west_walls`, `east_walls` | How to read the sequence: in the newest row the start square of a piece is black exactly for A (or X). |
| `copying_memory` | The east family in one statement that does not use the definitions of the file. |
| `every_period` | For every n >= 1 the sequence with B at the multiples of n (A or X elsewhere) gives a wall that comes back after j pieces exactly if n divides j. On every lap the turns are one word of n pieces, repeated for ever in both directions. |
| `no_translate` | These walls, n = 1, 2, 3, ..., in the west family are not translates of each other. So there are infinitely many different walls. |
| `Fam.finite_pass` | A finite version: on any board that agrees with the wall inside an explicit finite box, the ant passes n pieces in the same way, and nothing outside the box changes. |
| `Fam.periodic_turns` | A periodic sequence gives a periodic turn word on every lap. |
| `wall_...` | The twelve single walls, see below. |

`IsWall W u t h` says: there are boards and two-sided paths for all laps in `Int`, all turns of every lap are `...WWW...`, one
period moves the ant by (u, 0), every lap moves the board and the path by exactly (t, h), and the rows outside are white.

| theorem | wall | in a family? | u, t, h |
|---|---|---|---|
| `wall_W24` | W24 | west, AB | -4, -1, 1 |
| `wall_W48b` | W48b | west, AABB | -8, -3, 1 |
| `wall_E4` | E4 | east, B | 2, -1, 1 |
| `wall_E40` | E40 | east, X | 6, -1, 1 |
| `wall_E44` | E44 | east, XB | 8, -1, 1 |
| `wall_E48b` | E48b | east, XBB | 10, -1, 1 |
| `wall_L20a` | L20a, "one line" | see below | -2, 1, 3 |
| `wall_L20b` | L20b, "three lines" | no | -2, 1, 1 |
| `wall_W16` | W16 | no | -4, -1, 1 |
| `wall_V` | V | no | -4, 2, 2 |
| `wall_W48` | W48 | no | -4, 2, 4 |
| `wall_E48` | E48 | no | 4, -1, 1 |

"No" means that the word is not a product of the two pieces of a family. (V as an infinite wall was already in `WallMemory.lean`.)

**The one line.** The word of L20a is A, but the wall with A on *every* lap, three rows further out each time, is not in the
west family. There a lap of only A is followed by a lap of only B, one row further out each time. So L20a is proved on its own.

The alternating pairs with 28 and 44 steps and with 32 and 64 steps are in the west family: `ABB` / `BAA` and `ABBB` / `BAAA`
(`pair_28_44`, `pair_32_64`).

## How the proof works

The first part of the file is a theorem about any two pieces (`Fam`), or one piece. The numbers of a family are the words, the
widths, the direction, the shift (t, h) per lap and a box that a piece stays in. `Fam.Ok` is the finite check: the numbers are
right, and for every square of piece 0 and every choice of the neighbours, the turns of all laps at this square alternate
R, L, R, L, starting with R on white. The kernel does this check by `decide +kernel`. The rest is general:

* the wall before lap k is defined as "white everywhere, then all turns of all earlier laps"; at each square only a few laps count;
* everything seen from piece i of lap m is the same picture for a shifted sequence (`wall_tr`, `orbit_tr`), so piece 0 is enough;
* the laps drift by t columns, so the pieces that matter for one square change from lap to lap. The window is 3 pieces and 4 laps
  for the west family, and 6 pieces and 5 laps for the east family.

## Limits

* Infinite walls only. Nothing is said about corners or finite starts.
* `every_period` counts pieces. That the turn word itself has no shorter period in steps is not proved.
* `no_translate` is proved for the west family only.
* That there are no other walls is not proved here. For that see the program search in `../forward`.

## Run

    lake env lean -DwarningAsError=true DataWalls.lean      # 1 to 2 minutes, up to 4 GB of memory; needs WallMemory built
    lake env lean scripts/DataWallsChecks.lean              # statements, axioms, controls; needs DataWalls built

`scripts/DataWallsChecks.lean` also has controls: the same check, run on the families with a wrong shift or with the wrong rule
for exchanging pieces, fails.

Large parts of this work were done by AI agents.
