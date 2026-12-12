# Every sufficiently late board has eight black cells outside any fixed finite set

Run `bash artifact/dot-2026-12-12-low-eight/check.sh` in the checkout
with Lean 4.36.0. The check compiles the specified sibling dependencies
and these six modules in a fresh temporary directory. The only Lake
roots are `PeriodicGrowthResidue` and `Symmetry`. Neither a singleton
classification nor any assumption about an eventual highway is needed.

## Main statements

In `LangtonsAnt.LowBlack`:

- `escaping_eight s xs`: for **every** state s and fixed finite list of
  ignored positions xs, there is a T such that every time n ≥ T admits
  a duplicate-free list of eight black cells, all outside xs.
- `outside_eight` states this in terms of arbitrary covers.
  `eventual_eight` is the whole-board floor, without ignored cells.
- `Cluster.excess_eight c`: any cofinal low-black cluster with budget k
  and persistent marks m satisfies m.length + 8 ≤ k.
- `seven_bound` bounds the number of times with at most seven black
  cells outside xs. Its bound may depend on the seed and xs.

In `LangtonsAnt.VirginCorner`, `excursion` says that an ant starting
west of an initially white half-plane, reaching at least its second
column and ending west of the half-plane, leaves **at least four**
black cells on the two outermost visited columns together. All other
parts of the initial board may be arbitrary. `late_frontiers` states
the stronger opposed-frontier condition for late returns to any fixed
box containing the initial support and initial head.

## Proof outline

1. **VirginPatch.** Crop the six cells (x,y) with x=0,1 and y=0,1,2.
   A run begins and ends to their west, never goes east of x=1 and
   does not go above the patch in these two columns. Excursions may
   enter from west or south. Record outside masks as six bits in row
   order, with (0,0) least significant. For each invariant axis parity
   a short list of accepted masks contains the all-white mask. The
   kernel checks that each allowed re-entry from each accepted mask
   exits in at most six steps with an accepted mask or breaches a
   forbidden wall. The calculation is over the six Boolean fields,
   lifted one real ant step at a time by `step_safe`. If the left
   column ends white and (1,2) black, only mask 34 is possible:
   (1,0) black and (1,1) white.
2. **VirginWall / VirginFront.** If the penultimate column ends white,
   trace-hull domination places the patch at the highest outer mark.
   Thus two outer marks have the same checker sign. The signed outer
   column sum is zero mod four, so the column has at least four marks.
   If the penultimate column is not white, stripe pairing gives at
   least two marks on each of two different columns.
3. **VirginSides.** Rotate this result. If every closed quadrant through
   a head in the radius-R square contains a black cell outside the
   radius-(R+1) square, either both east and west or both north and
   south reach distance at least R+2 in the corresponding coordinate.
   Each supplies four distinct marks beyond R. For the opposed lists
   the *same* coordinate is >R in one and <−R in the other; the proof
   applies `List.nodup_append` using that strict disjointness. The
   original quadrant witnesses need not be distinct.
4. **VirginKeys / LowEight.** A fixed pose and a specified closed
   quadrant determine at most one time by `Hamming.clear_unique`.
   Ignoring finitely many cells only doubles the bound per ignored
   bit. Thus every late return to the fixed square has the required
   quadrant witnesses. Any putative snapshot with ≤7 marks outside
   xs has bounded head by the signed trail displacement estimate, so
   the square can be fixed once and for all. Infinite-support seeds
   cannot have such snapshots even once.

The eight cells may vary with n. This is a **pointwise floor**, not
a proof that the black count tends to infinity or that the trajectory
eventually follows the standard highway.
