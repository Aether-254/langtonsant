# Finite starts with a non-square spiral, proved in Lean

An expanding spiral can keep a notch (a concave corner) for ever. Here this is a theorem of the Lean
kernel for three finite starts. No `sorry`, no `native_decide`; the axioms are `propext`,
`Classical.choice` and `Quot.sound`.

| file | outline | black squares | concave corners | turns on lap `k = 0, 1, 2, ...` |
|---|---|---:|---:|---|
| `LShapedSpiral.lean` | L | 703 | 1 | `V^(1+k) K3 V^(8+k) K4 V^(4+k) K3 V^(1+k) K3 V^2 C V^2 K3` |
| `LShapedSpiralT.lean` | T | 855 | 2 | `V^(5+k) K4 V^(11+k) K3 V^(1+k) K3 V C V K3 V^(1+k) K3 V C V K4` |
| `LShapedSpiralPlus.lean` | plus | 1025 | 4 | `V^(3+k) K3 V C V K3 V^(1+k) K3 V C V K3 V^(1+k) K4 V C V K4 V^(1+k) K3 V C V K3` |

`V` is the 32-step wall word, `C` the 27-step concave corner, `K3` and `K4` convex corners of 303 and
333 steps (see `LShapedSpiralBase.lean`). The L start is `../boards/B27.txt`.

## What is proved

For each of the three starts (namespaces `LSpiral.L27`, `LSpiral.T`, `LSpiral.Plus`):

* `all_laps`: on every lap `k`, from `k = 0` on, the ant makes exactly the turns in the table.
* `never_periodic`: the sequence of turns is not eventually periodic, for any period `P > 0`.
* `no_highway`: the same in the model of `LangtonsAnt.lean`: no highway of any period or drift.
* `lStart_finite`, `cells_count`: the start is finite, with the stated number of black squares.

For the L also `outline`: the position and heading at the start of each of the six walls on every lap.
The two walls of the notch keep their length, and the notch moves out by (2, 2) per lap.

The three `no_highway` theorems were also exported (`leanexport`) and accepted by `nanoda`, a separate
type checker, with only the three axioms above allowed.

Not proved: that these starts are the smallest, anything about joints in these walls, and anything
about other wall lengths. In the T and the plus the notch walls have only one `V`.

## How the proof works

The proof is the one of `TwelveSquareSpiral.lean`, with the data as parameters.

1. Two laps are taken together (a double lap), because `V` advances 4 squares and a wall moves out 2.
2. A fold map of the plane (`fo` in both coordinates) moves the outer parts 4 squares inward and
   leaves a middle strip fixed. The turns at a square on double lap `m + 1` are the turns at the folded
   square on double lap `m`. Four walls grow and cross the strip. A wall next to a concave corner has
   constant length and lies outside the strip, so it is part of a fixed word. Nothing new is needed
   for the notch.
3. So the statement for all laps follows from a finite check: a replay of the first laps
   (34224 steps for the L, 40080 for the T, 74304 for the plus) and a comparison of two boards.

The strip must be 13 squares wide between the corners. This is the case from lap 10 (L, T) or 16 (plus).
The laps before are replayed.

A note on speed: the kernel hashes a big number by its low 64 bits. When a board is stored as one
number, all boards of a replay can then have the same hash, and the check becomes quadratic. Changing
the low bits at each step (`flipN`, `mark`) made one 1600-step piece about 20 times faster.

## Files and running

    lake env lean scripts/LShapedSpiralChecks.lean      # after building the seven modules

Modules: `LShapedSpiralBase`, `LShapedSpiralData`, `LShapedSpiral`, `LShapedSpiralTData`,
`LShapedSpiralT`, `LShapedSpiralPlusData`, `LShapedSpiralPlus`. They import `TwelveSquareSpiral` and
`HighwayCounterexample`. Together they take about four minutes of processor time. The L needs about
1.6 GB of memory (resident size, sampled); the other two were not measured in their final form.

* `gen.py OUTDIR` writes all of these except `LShapedSpiralBase.lean`. Its output is not trusted.
* `shape.py` has the simulator and the search that found the T and the plus:
  `python3 shape.py xcxxcxxcxxcx 1,2` (`x` convex, `c` concave corner).
* `fold.py` finds the fold map and the cuts of the walls.
* `check_start.py` reads the starts and the words from the Lean files and compares 60 laps with a
  separate simulation. This is a test, not part of the proof.

The generic part is adapted from `TwelveSquareSpiral.lean` (P. Cai / offroad-ant, MIT). The 30-step
piece in the corner words is due to Davi Arthur Muller.
