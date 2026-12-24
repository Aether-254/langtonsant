# Walls are a memory (Lean proof)

Lean files: `WallMemory.lean` (infinite walls), `WallMemoryFinite.lean` (finite starts); axiom check `scripts/WallMemoryChecks.lean`.

## What is proved (Lean kernel, no `sorry`, no `native_decide`)

### Infinite walls

The clean wall is the turn word `V` (32 steps, 4 squares) for ever in both directions. A joint takes
the place of one `V`. It is `J0` (44 steps, 6 squares) on even laps and `J1` (76 steps, 6 squares) on
odd laps:

    V  = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR
    J0 = RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR
    J1 = RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR

* `wall_memory`: for **every** two-sided sequence `c : Int -> Bool` (block `i` is `V` or a joint) there
  is a wall that comes back every two laps, moved by (0, 4), for ever. No gap between joints is needed:
  joints may be adjacent, and there may be infinitely many. The turns of every lap are exactly the
  words of the blocks. The board is white from row `2k` on before lap `k`.
* `read_even`, `read_odd`: before every lap, bit `i` is the colour of one square.
* `wall_injective`: different sequences give different boards (block 0 at the same place), before every lap.
* `infinite_memory`: the same as one short statement.
* `one_joint`: one joint in a clean wall, turns `... V V J0 V V ...` and `... V V J1 V V ...` in turn.
* `finite_pass`: the ant needs only a finite box. On any board that agrees with the wall in the box of
  `n` blocks, a pass over these blocks does the same and changes nothing outside the box.

Why it works: a square of block `i` is only visited by blocks `i-1`, `i`, `i+1`, in at most five
successive laps. So everything follows from 8 x 6 x 4 small cases (`chk_ok`), checked by the kernel in
seconds.

### Finite starts

`spiral_memory`: for every bit string of length `N` there is a **finite** start such that

1. the turns of the ant never become periodic, for any period, so there is no highway;
2. in every double lap (16 walls), for ever, bit `t` is the colour of one given square at the start of the lap;
3. in every double lap, for ever, bit `t` is one given turn of the ant.

The lap times and the reading times depend only on `N`, not on the bits. So the ant repeats all `N` bits
in its turns, lap after lap.

The start is the 12-square spiral after `q = 4N + 2` double laps, with six rows of one wall replaced by
a wall with joints. Bit 1 is written as joint, `V`, joint and bit 0 as `V`, joint, joint. `lap_step`
and `laps` hold for any block word with the same total length as a number of clean blocks (`Pat`).
The rest of the lap is the one proved in `TwelveSquareSpiral.lean` (P. Cai, offroad-ant). The new part is
that it never touches the changed columns.

## Limits

* In `WallMemory.lean` the wall is infinite in both directions. A "lap" is one new pass along the whole wall, by an ant
  that has been coming from the far end for ever (time runs over all integers). This is not a run from a
  finite start.
* In `WallMemoryFinite.lean` the start is finite but large (about 2,700 black squares for one bit, 3,500
  for two, counted by `verify.py`). A finite start holds finitely many bits. The spiral still grows
  regularly, and the bits are stored, not changed: this is a memory, not a computation, and not a new
  kind of long-term behaviour.
* It is not proved that a wall can be written by flips during a run.
* Only joints of this one kind, in walls of the kind `V`, are covered. Joints that meet a corner are not.

## Check without Lean

`python3 verify.py` (15 seconds) finds the two joint words in the real 19-square spiral, runs 120 random
walls (120 blocks, 20 laps each), and builds the finite starts for all strings of one and two bits and reads
the bits for 8 to 12 double laps. It is a plain simulator. This is a test of the definitions, not a proof.

## Build

With both modules in a Lake library (they need `TwelveSquareSpiral` only; each takes under a minute):

    lake build WallMemoryFinite
    lake env lean scripts/WallMemoryChecks.lean
