# A joint that moves for ever (Lean proof)

Lean files at the root: `MovingJoint.lean` (infinite wall), `MovingJointFinite.lean` with `MovingJointFiniteData.lean` (finite start).
Axiom check and negative controls: `scripts/MovingJointChecks.lean`. The joint itself was found by computer search,
see [`../corners/multi_lap/README.md`](../corners/multi_lap/README.md), section 3; it was first seen in a spiral with 2350 black squares.

The clean wall is the turn word `V` (32 steps, 4 squares) for ever. The moving joint takes the place of one `V`: it is `M0`
(62 steps, 9 squares) on even laps and `M1` (134 steps, 13 squares) on odd laps:

    V  = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR
    M0 = RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR
    M1 = RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR

Behind the joint the wall lies one row lower.

## Proved (Lean kernel, no `sorry`, no `native_decide`)

The ant runs in direction -x, the outside is +y. Lap `k` starts its blocks in row `2k`.

**Infinite wall** (`MovingJoint.moving_joint`, for every integer lap `k`):

* The turns of lap `k` are exactly `... V V V M0 V V V ...` (`k` even) or `... V V V M1 V V V ...` (`k` odd).
* The board after the pass is the board `wall (k + 1)`, on which the next lap runs. Rows from `2k - 1` on are white before lap `k`.
* `n` double laps move the board, and the whole trajectory, by exactly **(-4n, 4n)**: `wall (k + 2n) (a, b) = wall k (a + 4n, b - 4n)`.
* On every lap the board is that of the clean wall `V^inf` where `a + b >= 6`, and that of the same clean wall moved by (-5, -1) where
  `a + b <= -20`. All that differs lies in this diagonal strip. The joint is where the strip meets the edge of the wall.
* The outermost row `2k - 2` has a leftmost black square, in column `-2k - 2`: there the wall steps down. So the joint has a
  place on the board, and this place moves 4 squares per 2 laps along the wall, with the ant.
* `really_moves`: after `n > 0` double laps the wall is *not* the first wall moved straight out by (0, 4n). For clean walls and for all
  walls with fixed joints it is (`WallMemory.wall_two`).
* `finite_pass`: a pass over finitely many blocks needs only a finite box of the board, and changes nothing outside it.

**Finite start** (`MovingJointFinite`): 564 black squares (`cells`, `start_564.txt`), ant at (0, 0) facing north.

* `all_laps`: the turns on lap `k = 0, 1, 2, ...` are exactly

      V^(2 (k/2)) M V^6 K3   V^(1+k) K3   V^(5+k) K6   V^(1+k) K3        (k/2 rounded down)

  with `M = M0` for even and `M1` for odd `k`; `K3` (303 steps) and `K6` (393 steps) are convex corners.
* `joint`: on every lap `k` the joint begins at column `2 (k mod 2) - 4 (k/2)`, row `2k`, after `2 (k/2)` clean periods; behind it, one row
  lower, are always exactly six clean periods and the corner.
* `joint_column`: in double lap `m` the 62 turns of `M0` start at (-4m, 4m), and later the 134 turns of `M1` at (2 - 4m, 4m + 2). The joint is in
  every lap and moves west for ever.
* `never_periodic`, `no_highway`: the turns never become periodic, for any period; so there is no highway.

How the proof works. Infinite wall: a square is only met in at most four successive laps; far from the diagonal strip the turns are those of
`WallMemory`, and in the strip two laps move everything by (-4, 4), so 25 x 4 squares remain, which the kernel checks. Finite start: the joint keeps its
distance to the corner, so `M V^6 K3` is one fixed word, and the method of `LShapedSpiralBase.lean` (after `TwelveSquareSpiral.lean`)
applies: 16 laps are replayed in the kernel, and laps 14 and 15 are the pattern for all later double laps.

## Tested, not proved

* `verify.py` (plain ant on a set of squares, reads words and start from the Lean files): the finite start for 80 laps (548,480 steps), the infinite wall
  for laps -3 to 4 on a window.
* `find_start.py` finds spirals of this kind with `e` periods between the joint and the corner; it gave one for every `e = 0, ..., 11` (500 to 644
  black squares; 12 laps each). Only `e = 6` is proved.

## Not proved

* Nothing is said about the 2350-square start with 36 periods in which the joint was first seen.
* Nothing is said about a moving joint that meets a fixed joint or another corner. In the tests of `../corners/multi_lap/` these end on the highway.
* The statement that the joint does not touch the corner is for this one spiral (six periods).

## Running

    lake env lean -DwarningAsError=true MovingJoint.lean        (about 1 minute; imports must be built)
    python3 gen.py OUTDIR      writes MovingJointFiniteData.lean and `checks.part`, the middle part of MovingJointFinite.lean
    python3 verify.py 80
