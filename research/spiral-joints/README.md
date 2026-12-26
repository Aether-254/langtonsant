# Joints in the walls of the expanding square spiral

Exploratory searches, not proofs. Nothing here is used by the Lean development.

Question behind them: is there a finite start that ends in neither a highway nor a regular
spiral? A possible route is to use the spiral's walls as memory. That needs defects ("joints")
that survive, and probably some that move or react with each other.

A clean wall is the 32-step turn word `V = RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR`, which advances
4 squares. A joint is a fixed word between two runs of `V`.

## Update (2026-12-25)

* The memory is now proved in Lean, for infinite walls and for finite starts: [`wall-memory-lean/`](wall-memory-lean/README.md).
* A joint that moves exists. It changes the height of the wall by one row, so it is outside the search below, which asks for
  the same height on both sides. Found in [`corners/multi_lap/`](corners/multi_lap/README.md), proved in
  [`moving-joint-lean/`](moving-joint-lean/README.md). No moving joint with the same height on both sides is known in this
  wall; [`moving/`](moving/README.md) has larger searches and a conservation law.
* Three pieces that meet at once can become one step ([`collisions/`](collisions/README.md)), and concave corners can swallow steps
  ([`corners/steps/`](corners/steps/README.md)). Neither makes new pieces.
* So the answer to the question above is still open: the moving joint keeps a fixed distance to the next corner, and the
  spiral with it is regular.

## Results (2026-12-24)

**Memory works in simulation.** Flipping three squares of a clean wall can add a lasting pair of
joints. In the 19-square spiral all 16 four-bit patterns, with slots 24 squares apart, written after
1.2 million steps, were still readable after 4 million more, in 6 of the 12 wall sections. With closer slots some patterns fail.

A joint here is copied into the new wall on every lap, so it changes the ant's path for good. This
differs from flipped squares that the ant passes once and never visits again, after which its path is
the unmodified one. Maren Ellwood proved in Lean that a set of marks of the second kind stays forever:
<https://github.com/hggy6frdch-hue/langton-wall-memory> (not rebuilt here).

**Forward search: no moving joint.** 2,711,691 trials on nine spirals (`results/movers_*.txt`) and
157,500 on corner mutants of the 19-square spiral (`results/mutants_19.txt`). Every trial ended in
the highway or in a regular spiral, and every joint found had drift 0. Some of these experiments are
random samples, and at most three squares were flipped at a time (more for combined joints).

**Backward search: no moving joint in the windows that were exhausted.** See below.

## Backward search (`fold.rs`)

Take the wall direction as -x and the outside as +y. One lap of clean wall is the previous one
shifted by (2 mod 4, +2). A joint that repeats after `m` laps with shift `s` must satisfy

    A0(x) = A_m(x + (s, 2m)),   with white squares above the wall,

where `A0` is the wall before and `A_m` the wall after `m` laps. The program follows the ant along an
unknown wall, branches when it reads an undetermined square, and checks the equation as soon as a
column is final. Equal window states are merged, so an empty queue means the whole window class was
searched, for joints of any length.

For `m = 1`, `s` is 2 mod 4, so a joint that looks the same every lap necessarily moves.

Window limits: the ant never goes back more than `B` columns behind its furthest column, and stays in
the given rows (relative to the clean wall of the first lap).

Control: for `m = 2`, `s = 0`, `B = 4`, rows -4..2, the search is exhaustive and finds only the known
44-step/76-step joint (listed twice, from two branch points).

Exhausted with no joint (positive `s` is against the ant's direction, negative `s` along it):

| laps `m` | shift `s` | `B` | rows |
|---:|---:|---:|---|
| 1 | 2 | 5 | -4..1 |
| 1 | 2 | 4 | -6..1 |
| 1 | -2 | 5 | -4..1 |
| 1 | -2 | 4 | -6..1 |
| 1 | -6 | 5 | -4..1 |
| 1 | -10, -14 | 4 | -4..0 |
| 1 | 6 | 6 | -4..1 |
| 2 | 4, -4, -8, -12 | 4 | -4..2 |

Not exhausted (state cap reached, no joint found so far): `m = 1`, `s = -6` with rows -6..0 and
-6..1; `s = -10, -14` with any larger window; `m = 2` with rows -4..3. See `results/fold_sweep.txt`.

Limits of these statements: the program is not verified; states are compared by 64-bit hashes; joints
that need a larger window, repeat only after three or more laps, or join walls other than `V` are not
covered.

Concave corners, where joints do meet a corner, are treated in [`corners/`](corners/README.md).

## Files

* `fold.rs`, `run_fold_sweep.sh`: backward search
* `search.rs`, `corner.rs`: flips in the middle of a wall and next to joints and corners
* `memory.rs`: writes bit patterns into a wall
* `movers.rs`, `mutants.rs`: forward searches that measure the drift of every joint
* `seeds.txt`: starting boards, as `id x y heading black-squares...`

Compile with `rustc -O -C target-cpu=native FILE.rs` and run in this directory, for example
`./movers 19 6000`, `./mutants 19 60000`, `./memory 19 1200000 4 4000000 6`.

## Starting boards

Coordinates from <https://github.com/nasqret/langton> (`data/boards.json`, 0BSD).

| id | author | source |
|---|---|---|
| `12` | Peiyuan Cai | https://github.com/Peiyuan-Cai/langton-ant-spiral-12 |
| `12b` | offroad-ant | https://github.com/gtjmpaamgdgtpdj/langton-ant-97 |
| `14` | Peiyuan Cai | https://github.com/Peiyuan-Cai/langton-ant-spiral-12#how-we-got-from-fourteen-to-twelve |
| `15` | Not a chance and a friend | https://x.com/aa12312412516/status/2135832678465520070 |
| `16` | Bartosz Naskręcki | https://nasqret.github.io/langton/#16 |
| `18` | Bartosz Naskręcki | https://hexagonmath.org/abs/2612.06705v1 |
| `19` | blueprint202609 | https://github.com/blueprint202609/langton-ant-19 |
| `97` | offroad-ant | https://github.com/gtjmpaamgdgtpdj/langton-ant-97 |
| `741` | Benjamin Gundersen | https://github.com/404RubberDuck/langton-ant |
