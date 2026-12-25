# Corners for the other walls

Every known expanding spiral uses one wall, the 32-step wall `V`. Five more small walls can be rebuilt lap after lap
(`tools/walls.py` in <https://github.com/nasqret/langton>), but no corner was known for them. A square spiral needs a
convex corner that is rebuilt on every lap, or on every `m`-th lap. We looked for one.

**Result: no convex corner for the five other walls was found.** We did find concave corners for four of them, some
necessary conditions, and a finite board that carries a spiral of single black lines for as many laps as we like, but
not forever.

A stronger search in [`../convex/`](../convex/README.md) finds the convex corner of `V` in seconds, and still none for the others.

Nothing here is a formal proof. "Hand argument" means a short argument on paper that nobody has checked in a proof
assistant. "Exhaustive" means that an unverified program emptied its queue in the stated window.

## Walls

`r` = rows gained per lap, `s` = shift of the pattern along the direction of travel per lap, `P` = period of the pattern,
`L` = squares gained in one period of the turn word (`wallinfo.py`, `rot.py`, `rot_data.py`).

| name | walls.py | steps | side of the wall | `r` | `s` | `P` | `L` |
|---|---|---:|---|---:|---:|---:|---:|
| `V` | all known spirals | 32 | left | 2 | 2 | 4 | 4 |
| `24` | 24 steps | 24 | left | 1 | 1 | 4 | 4 |
| `48` | 48 steps | 48 | left | 4 | 2 | 4 | 4 |
| `line` | one line | 20 | left | 3 | any | 1 | 2 |
| `three` | three lines | 20 | left | 1 | any | 1 | 2 |
| `right` | one line, wall on the right | 4 | right | 1 | any | 1 | 2 |

`right` can only be joined to itself. The other five can be mixed.

## Necessary conditions (hand arguments)

A corner from wall A to wall B that repeats after `m` laps has moved by `m r_A` outwards of A and `m r_B` outwards of B.

1. **Phase.** This move must fit the pattern of both walls. Convex: `m s_A = m r_B (mod P_A)` and `m s_B = -m r_A (mod P_B)`.
   Concave: both signs change.
2. **Parity.** `x + y + heading` never changes parity, so `m (r_A + r_B)` is even.

These two give the smallest possible `m` (`residue.py`):

| convex, A \ B | `V` | `24` | `48` | `line` | `three` |
|---|---:|---:|---:|---:|---:|
| `V` | 1 | 4 | 2 | 4 | 4 |
| `24` | 4 | 2 | 4 | 2 | 1 |
| `48` | 2 | 4 | 2 | 4 | 4 |
| `line` | 4 | 1 | 4 | 1 | 1 |
| `three` | 4 | 2 | 4 | 1 | 1 |

For concave corners exchange A and B. `right` to `right` allows `m = 1`. So a corner of wall `24` with itself never repeats
on every lap: it needs an even `m`. A corner that joins `V` to any of `24`, `line` or `three` needs a multiple of 4.
The table assumes that the wall next to the corner stays clean. A joint that is left behind can change the phase.

3. **Equal corners.** Take a square or rectangular spiral whose four walls are the same, without joints, and gain an odd number of rows. Then
   its four corners cannot all be the same corner turned by 90 degrees. *Reason:* between two equal corners the heading changes by one, so by
   the parity rule every side is odd. But two opposite sides differ by `r` within one lap, which is odd.
   This concerns `24`, `line`, `three` and `right`; `V` and `48` have even `r`. An outline with more corners escapes if the
   number of concave corners is odd and both kinds of corner have the same parity, for example an L.
4. **Trail.** The number of black squares that a corner leaves behind in `m` laps is known modulo 4 (`residue.py`, walls other
   than `48`, whose inside is not white). For `m = 1` it is odd, so no corner that repeats every lap is clean.

## Concave corners exist

`grow.rs` found concave corners in seconds. `check_corners.py`, written separately, repeats them on straight walls of 700
squares for 40 laps without any help, and then checks the last `m` laps as an infinite object, as `check_word.py` does for `V`.

| A to B | `m` | turns between the two clean walls, shortest found |
|---|---:|---|
| `three` to `three` | 1 | `LLL` |
| `right` to `right` | 1 | none: the walls meet directly |
| `line` to `three` | 1 | `LLLRRRRLRLLL` |
| `three` to `24` | 1 | `RLR` |
| `24` to `24` | 2 | `R` and none, in turn |

Longer ones are in `corners.txt`, among them 2-lap corners of `V` such as 99 and 59 turns. One entry of `corners.txt`
(`line` to `three`, 222 turns) fails the second check. It is an artefact of `grow.rs`, which repairs the ends of the walls.

A concave corner alone does not make a spiral: a closed outline has four more convex than concave corners.

## A spiral of single lines that lasts as long as its tails

Turning time around makes a convex corner out of a concave one. The trail then lies outside, and the corner eats it. For `right`
the trail is one diagonal line. `tails.py` draws an L-shaped outline, one square thick, with a diagonal tail of `N` squares
at each of its five convex corners.

| `N` | black squares | regular for | laps |
|---:|---:|---:|---:|
| 14 | 206 | 5,815 steps | 15 |
| 50 | 386 | 34,399 steps | 51 |
| 200 | 1,136 | 376,699 steps | 201 |

All walls are single lines and the ant takes the 4-step path along them. A separate program in C gave the same step counts.
With endless tails the pattern should go on forever; we have not proved this. When finite tails are used up the pattern breaks. So
this does not answer the open question. It is an L because of condition 3: rectangles with such corners failed in our trials.

## Convex corners: forward search (sampled)

`grow.rs` puts random squares where two clean half-infinite walls meet. It sends the ant along them lap after lap, for up
to 48 laps, and repairs the walls only 48 squares or more away from the corner. A corner of any size and any `m <= 10` can appear.

Positive control: for `V` to `V` the convex corner with `m = 2` (49 and 152 turns, plus a joint left on the wall) is found in 6 of
4,158,400 trials with seed 5 (`results/convex_V_V_seed5.txt`) (always the same corner), and never in the 1,287,200 trials with seed 101. So this search
finds a corner that exists only with some luck.

| A to B | trials | at least 3 laps | longest failed run, laps | 48 laps |
|---|---:|---:|---:|---:|
| `24` to `24` | 4,775,600 | 2,092,205 | 13 | 0 |
| `48` to `48` | 791,000 | 13 | 3 | 0 |
| `line` to `line` | 9,669,400 | 60,190 | 6 | 0 |
| `right` to `right` | 9,750,000 | 27,171 | 7 | 0 |
| `three` to `three` | 11,419,400 | 49,534 | 8 | 0 |
| `24` to `48` | 873,200 | 17 | 3 | 0 |
| `24` to `V` | 1,031,800 | 59,562 | 9 | 0 |
| `24` to `line` | 2,213,800 | 3,124 | 6 | 0 |
| `24` to `three` | 1,672,000 | 17,714 | 7 | 0 |
| `48` to `24` | 277,400 | 73,554 | 10 | 0 |
| `48` to `V` | 364,000 | 8,036 | 7 | 0 |
| `48` to `line` | 576,400 | 1,481 | 5 | 0 |
| `48` to `three` | 605,000 | 1,533 | 5 | 0 |
| `V` to `24` | 994,000 | 311,928 | 12 | 0 |
| `V` to `48` | 803,400 | 10 | 3 | 0 |
| `V` to `line` | 1,417,400 | 3,470 | 6 | 0 |
| `V` to `three` | 1,435,200 | 6,104 | 6 | 0 |
| `line` to `24` | 915,000 | 365,029 | 12 | 0 |
| `line` to `48` | 871,600 | 33 | 3 | 0 |
| `line` to `V` | 633,600 | 33,905 | 9 | 0 |
| `line` to `three` | 1,063,800 | 6,815 | 6 | 0 |
| `three` to `24` | 1,029,400 | 344,148 | 16 | 0 |
| `three` to `48` | 908,600 | 8 | 3 | 0 |
| `three` to `V` | 710,000 | 48,036 | 9 | 0 |
| `three` to `line` | 1,459,400 | 1,589 | 6 | 0 |
| `V` to `V` | 5,445,600 | 180,235 | 9 | 6 |

These are random samples. They do not exclude anything. A lap is given up when it needs more than about 2,000 turns more than a
straight one (700 for the runs marked so), so very long corner words are missed.

## Convex corners: backward search (exhaustive in small windows, `m = 1` only)

`back.rs` generalises `../../spiral-joints/corners/families/cfold.rs`. Unknown squares are branched on when they are read. The board after the lap, moved
back by `sigma`, must be the board before, with white squares outside. `f` is the linear form that is constant along `sigma` and
grows along both walls, scaled to whole numbers. Window `(B, H)`: the ant goes back at most `B` values of `f`, and uses at most `H` neighbouring lattice points on
a line `f = const`.

Controls: the program finds the known concave corner of `V` and the new ones above. It accepts the known 303-turn convex corner of
`V` in the window (13, 17) and rejects it in (12, 17) and (13, 16). That corner was checked by following its word, not found by search: such a window
is far too large to exhaust.

| corner | exhausted windows (B, H) | corner found | state cap reached, nothing found so far |
|---|---|---|---|
| convex, `24` to `three` | (3, 14), (4, 10), (5, 7), (6, 5), (7, 4) | none | (3, 16), (4, 12), (5, 8), (6, 6) |
| convex, `line` to `24` | (9, 4) | none | (9, 5), (9, 8), (10, 4) |
| convex, `line` to `line` | (3, 14), (4, 10), (6, 5), (7, 4) | none | (3, 16), (4, 12), (5, 7), (5, 8), (6, 6) |
| convex, `line` to `three` | (9, 4) | none | (9, 5), (9, 8), (10, 4) |
| convex, `right` to `right` | (3, 13), (4, 10), (6, 5) | none | (3, 16), (4, 12), (5, 7), (5, 9), (6, 6) |
| convex, `three` to `line` | (11, 5), (12, 4) | none | (9, 8), (10, 6) |
| convex, `three` to `three` | (3, 16), (4, 10), (5, 7), (6, 6), (7, 5) | none | (4, 12), (5, 8) |
| concave, `24` to `line` | (9, 4) | none | (9, 8), (10, 4) |
| concave, `V` to `V` | (3, 10), (4, 8) | yes | - |
| concave, `line` to `line` | (3, 12), (4, 8), (5, 5), (6, 4) | none | (5, 6) |
| concave, `line` to `three` | (9, 4) | yes | (9, 8), (10, 4) |
| concave, `right` to `right` | (3, 10), (4, 8) | yes | - |
| concave, `three` to `24` | (3, 10), (4, 8) | yes | - |
| concave, `three` to `line` | (9, 4) | none | (9, 8), (10, 4) |
| concave, `three` to `three` | (3, 10), (4, 8) | yes | - |

Limits: states are compared by a 128-bit hash. Only corners that are the same on every lap are covered, so `24` to `24` and every pair with `m > 1` in
the table above are not covered. Returning to clean wall A ends a branch, which loses nothing, because all departures from A are
starting points. The search shows whether a corner exists in the window; it does not list all of them.

## Not covered

Other walls, walls that change into each other from lap to lap, sides with joints that are not left behind by the corner, corners with
`m > 1` in an exhaustive search, and corners longer than the limits above.

## Running

    rustc -O -C target-cpu=native grow.rs && rustc -O -C target-cpu=native back.rs
    python3 residue.py                          # conditions 1, 2 and 4
    ./grow three three concave 10 1             # A B kind seconds seed
    ./grow V V convex 60 5                      # control; the number of trials depends on the machine
    ./back three three convex 4 10 3000000      # A B kind B H state-cap
    ./run_back.sh . ; ./run.sh .                # everything, about 90 minutes; logs in results/
    python3 collect.py > corners.txt && python3 check_corners.py corners.txt
    python3 tails.py

The walls come from `tools/walls.py` in Bartosz Naskręcki's repository.
