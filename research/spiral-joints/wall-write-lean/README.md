# Writing on a wall while the ant runs (Lean proof)

Lean files: `WallWrite.lean` (write, rewrite), `WallWriteX.lean` (erase); axiom check `scripts/WallWriteChecks.lean`.
They use `WallMemory(.Finite).lean` and `TwelveSquareSpiral.lean` (P. Cai, offroad-ant).

`WallMemoryFinite` showed that a wall keeps any bits for ever, but there the bits were built into the start.
Here the run starts from the **12 black squares** of the expanding spiral, and the bits are written later, by flipping
a few squares from outside during the run, in many places at once.

## What is proved (Lean kernel, no `sorry`, no `native_decide`)

One wall of the spiral is divided into slots of six clean blocks `V` (24 squares). `N >= 1` is the number of slots.
`writeTime N` is the start of double lap `6N + 4` (step 85793 for `N = 1`, 151409 for 2, 235457 for 3).

| theorem | statement |
|---|---|
| `write_once` | At step `writeTime N` flip three given squares for each set bit, for **any** string of `N` bits, all at once. The ant never becomes periodic (no highway of any period), and at each later double lap `j`, for ever, one new square per bit shows the bit. |
| `write_sparse` | The same, but with reading times that depend only on `N`: from time `T j` on the square `(-16 - 24t, 56 + 24N + 4j)` is black for ever exactly if bit `t` is 1. All these rows are still white just after the flips, so the ant itself writes every copy. |
| `write_balanced` | With two slots for a bit there are always exactly `3N` flips, and all lap times and reading times depend only on `N`. Each bit is one square at each lap start and one turn of the ant in each double lap, for ever. |
| `toggle_tape` | Each slot is a switch. For any plan that uses a slot at most once in three double laps: three flips inside the slot for each use, no other flips, and the wall shows for each slot whether it was used an odd number of times. So three flips write a bit, **three other flips clear it**, as often as we like, in each slot independently. |
| `rewritable` | For every endless sequence of `N`-bit strings: the strings are written one over the other, one every three double laps, with three flips for each bit that changes; just before each new string the wall shows the last one. |
| `write_erase` | Write any string, wait as long as we like, then flip **four** squares for each bit to be erased. These slots become clean wall again, the other bits stay. If all set bits are erased, then all turns are, from some time on, exactly those of the spiral that was never touched. |
| `settled_words` | The settled slots are `V J J V V` (bit 1) and `V V V V V V` or `V J V J V` (bit 0), with the known joint words of 44 and 76 steps. |

Printed axioms: `propext`, `Classical.choice`, `Quot.sound` for all of them (`settled_words`: `propext` only).

### The flips

Slot coordinates: the ant passes the slot in direction `-x`; the slot has columns `-24 .. -1`; row 0 is the row in which
the next pass starts. In double lap `m` the slot square `(x, y)` is `(x - 5 - 24t, 33 + 4m + y)` before the first pass and
`(x - 5 - 24t, 35 + 4m + y)` before the second.

| change | squares | made | settled after |
|---|---|---|---|
| `V V V V V V` to `V J J V V` | `(-9,-4) (-9,-2) (-12,-1)` | start of a double lap | 3 double laps |
| `V J J V V` to `V J V J V` | `(-13,-2) (-14,-3) (-17,0)` | start of a double lap | 3 double laps |
| `V J V J V` to `V J J V V` | `(-12,0) (-14,-1) (-16,0)` | start of a double lap | 3 double laps |
| `V J J V V` to `V V V V V V` | `(-7,-4) (-10,0) (-12,-3) (-12,-2)` | after the first pass | 3 double laps |

### How the proof works

A slot is a finite machine (`tab`, 12 states; `tabX`, 8 states). A state is the colours of the squares of the slot down to the depth that
the ant still reads (at most 9 rows) and the turns of the ant in the next two passes. The kernel checks each pass (`tab_ok`, `tabX_ok`):
the turns fit the colours, the colours after the pass are those of the next state, the ant enters and leaves the slot as in a clean
wall, and at the edges of the slot it does the same as in a clean wall. So slots do not disturb each other (`pass_all`), and the
rest of a lap never touches their inner columns. Old rows below the window differ from the clean spiral, but nobody reads them again.
That the wall is clean before the first flip is also proved from the 12 squares (`good_start`).

## Simulation (programs, not proofs)

* `verify.py` runs a set-of-squares ant from the 12 squares and checks the squares and times of the theorems: all strings for
  `N <= 3` (`write_once`, `write_sparse`), `N <= 2` (`write_balanced`, with the times printed by Lean), random plans with 1, 3
  and 5 slots (`toggle_tape`), all strings and all erased sets for `N <= 3` (`write_erase`). All pass.
* `search.cpp`, results in `search.txt`: all sets of `n` flips in a window of a strip of 16 blocks (rows -6 .. 1, columns as in the
  header of the program; a pass of more than 4096 steps counts as lost).
  - Clean wall: no set of 1 or 2 flips gives a joint. Of the 64,864 sets of 3 exactly two do, before even and before odd passes. Both give a double joint
    (before an odd pass: with the 76-step words on even passes).
    One of the two has the same shape, up to rotation, as the known three squares in the 19-square spiral.
  - From `JJ` and from `J V J`: no set of 1, 2 or 3 flips gives a clean wall. From `JJ`, of the 21,374,050 sets of 4: none before an even pass, five before an odd pass.
  - No run ended as "unsettled".
* `slot.py spacing`: in a long clean wall (40 blocks, 4 slots, all 16 patterns) both triples work at every slot distance from 3 to 8
  blocks. At 3 blocks neighbours touch: `J J J J`. A double joint needs three blocks, so 1 and 2 cannot work.
  The Lean proof uses distance 6, which leaves room for `V J V J V`.

## Limits

* The flips come from outside. The ant does not write its own bits, and this is no computation.
* The number of slots is chosen first; the first writing time grows with it (the wall must be long enough). For each `N` one wall is used.
* In `write_once`, `toggle_tape`, `rewritable` and `write_erase` the lap times depend on the bits, because a slot with joints takes
  longer. `write_sparse` and `write_balanced` have times that depend only on `N`.
* `toggle_tape` and `rewritable` say what the wall shows at the start of a double lap. "No highway" is proved for the runs with
  finitely many flips (`write_once`, `write_sparse`, `write_balanced`, `write_erase`).
* A slot must rest for three double laps after each use. Slot distances below 6 blocks are simulated, not proved.
* The minimal numbers of flips (3 to write, 4 to erase) are for the stated windows only, and not proved.

## How to run

    lake env lean -DwarningAsError=true WallWrite.lean      # about 1.5 minutes, about 3 GB
    lake env lean scripts/WallWriteChecks.lean              # needs the compiled WallWrite, WallWriteX
    python3 verify.py                                       # seconds
    python3 slot.py table                                   # prints the table `tab` of WallWrite.lean (`tabX` was made in the same way)
    python3 slot.py spacing
    g++ -O2 -o search search.cpp && ./search 0 3 0          # START n PHASE; n = 4 takes some minutes
