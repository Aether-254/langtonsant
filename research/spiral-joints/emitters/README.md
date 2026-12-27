# Emitters: can a spiral get more and more joints?

In every known expanding spiral the number of pieces per lap that are not the wall word `V` stays bounded. We looked for an
**emitter**: a corner or step that leaves a new joint on the wall every `m` laps. Then the laps would contain more and more
joints, and the spiral would not be regular.

**Result: no emitter was found.** All of this is computation or paper argument; nothing here is proved in Lean, and the
searches are small windows or random samples, so they do not exclude emitters.

* A corner **can** leave one joint, once, after squares near it were flipped (section 1).
* An emitter that leaves the known joints needs a cycle of at least 6 laps, and one joint per cycle is impossible (section 2).
  All corners found so far repeat after 1 or 2 laps.
* All 694,370 ways to flip one or two squares near the corners of nine known spirals (section 3 says exactly which) end on a highway or in a regular
  spiral. The same holds for every run of the larger random searches that was followed to an end.
* By-products: a second family of convex corners, (383 + 30j)/(311 + 30j) turns, and staircase corners (section 4).

A second, guided search is in [`repair/`](repair/README.md). It is unfinished and has found no emitter so far.

Names: a joint 44/76 is a word of 44 turns in one lap and 76 in the next. 62/134 is the joint that moves with the ant. A letter
`l` or `r` behind a number marks a corner to the left (convex) or right (concave).

## 1. The corner of `convex_V_V_seed5.txt` (OBSERVED, 80 laps)

`../../spiral-walls/corners/results/convex_V_V_seed5.txt` has a convex corner with 152 and 49 turns "plus a joint left on the wall".
`seed5.py` replays it on walls of 900 squares and repairs nothing:

* The corner is the known 69/181 corner of the 12-square spiral. The numbers 49 and 152 come from another way of cutting
  `V` off the ends.
* The first three laps are irregular. From lap 3 on there is one more piece on the outgoing wall: the **moving joint 62/134**.
* It is left **once**. It runs away from the corner (4 squares per 2 laps, and the corner moves the other way by the same amount).
  No second one appears in 80 laps.

So a corner can send out a moving joint, but here only as a reaction to the flipped squares.

## 2. Arithmetic (argument on paper, `arithmetic.py`)

Take a convex corner between two `V` walls, A before and B after it. Suppose the corner looks the same after `m` laps, moved by T, and has left
in that time `a` fixed joints on A, `b` fixed joints and `c` moving joints on B. Mark the squares where the ant starts a `V`. As in
[`../corners/multi_lap/`](../corners/multi_lap/README.md), the marks on a clean stretch move by 2 outwards and 2 mod 4 along the
wall in every lap. Behind a fixed joint they are displaced by (-6, 0), behind a moving one by (-9, -1) or (-13, -1).

The marks next to the corner have to move by T on both walls. On B this gives `2b + c = 0 mod 4`, on A `2a + c = 0 mod 4`, and
T = (2m + c, 2m) in size. So

* **c is even, and a, b and c/2 are all even or all odd.** The number of laps `m` does not matter.
* One joint per cycle is impossible. With fixed joints alone, each wall gets an even number.
* Fixed and moving joints on B together would collide, because later moving joints catch the fixed ones left before. So without collisions the smallest
  emitters are two fixed joints on one wall, or four moving joints on B.
* Moving joints left on A were not counted here. If the corner leaves none on B (c = 0) they keep their distance to it, so there is no room for new ones. With c > 0
  the corner gets ahead of them by c squares per cycle. Counting d of them gives T = (2m + c, 2m - d) in size, `2a + c - d = 0 mod 4` and `2b + c + d = 0 mod 4`.
  Without collisions a = b = 0, so the smallest case is d = 2 and c = 22 (two joints fill 9 + 13 squares), and then B needs 4m - 2 >= 11 * 22, that is m >= 61.
  This does not change the bounds below. (An earlier version said that a moving joint on A always runs into the corner or keeps its distance. A review found the gap.)
* Room: the corner moves 2 squares per lap, a fixed joint fills 6 squares. So two fixed joints on one wall need **m >= 6**: at least 3
  laps per joint on each wall. Moving joints also run away from the corner, so four of them (9 and 13 squares in turn) need m >= 11. A corner with a period
  of 1 to 5 laps cannot be an emitter of these joints.
* For an emitter in a **straight** wall the rows on both sides must agree, so it cannot send out only moving joints of the known kind
  (c = 0), and the number of fixed joints on each side is even.
* **Concave corners are excluded** as emitters of the known joints. Seen from the wall, a concave corner moves at -2 as the end of A and at +2 as
  the start of B (speeds as in the next subsection). So it runs over every fixed joint on either wall and meets every moving joint on A. A moving
  joint on B keeps its distance, so there is no room for a second one behind it. The number of these joints therefore stays bounded.
* Check on real boards: when flips make a corner leave a single fixed joint on A, the corner itself must change its class. That is what happens (section 4).

This covers emitters that repeat exactly, with the joints 44/76 and 62/134. It says nothing about irregular ones or about joints
with other displacements.

### Why growth is needed for endless collisions (argument)

Take the direction of the ant as forward and count in squares per lap. A fixed joint has speed 0, the moving joint +2, a step
-2. A straight wall ends at a convex corner, which moves at +2, or at a concave one (-2). It begins behind a convex corner (-2) or behind a
concave one (+2). So on each wall there are only the speeds -2, 0 and +2, for the pieces and for both ends. Two neighbours meet only if the one behind
is faster. If no collision creates new pieces, they end up sorted by speed and nothing meets any more. So endless collisions need pieces that
are created again and again (an emitter somewhere), or a piece with another speed. Neither is known. This assumes the wall `V` and
constant speeds between collisions.

## 3. Search (SAMPLED)

`emit.rs` takes whole finite spirals, waits until their laps are regular, flips squares near a corner or joint of the next
two laps and runs on. Turns are cut into runs of `V` (at least two) and the pieces between them. Classes:

* **same**: the last laps have the pieces of the spiral before the flips;
* **regular**: same pieces every `m <= 16` laps, all runs of `V` between them change linearly and none shrinks, so the number of pieces stays bounded;
* **gap shrank**: regular pieces, but a run of `V` gets shorter, so two pieces will meet. These runs go on until after the meeting;
* **UNUSUAL**: laps go on for 200 laps without becoming regular. A growing number of pieces would land here;
* **lost**: 2,500 turns without `V V`. One in 64 of these (all of them in log X) is followed up to 3 million steps: highway
  (at the edge of the 2048 x 2048 board, last 10 periods of 104 turns alike), or unresolved.

New corners are added to the pool of starting spirals and are flipped again.

<!-- table -->
| log | trials | same again | regular, other pieces | gap shrank, then regular | lost | of these followed | highway | UNUSUAL or unresolved | laps before regular / lost, below |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| runX.txt | 694,370 | 5,798 | 1,032 | 0 of 0 | 687,540 | 687,540 | 687,540 | 0 | 16 / 0 |
| runA.txt | 3,006,000 | 87,448 | 7,576 | 0 of 0 | 2,910,976 | 45,486 | 45,485 | 1 | 16 / 16 |
| runB.txt | 2,187,000 | 119,808 | 5,180 | 0 of 0 | 2,062,012 | 32,243 | 32,243 | 0 | 16 / 16 |
| runC.txt | 1,071,000 | 154,980 | 756 | 1 of 6 | 915,264 | 14,296 | 14,296 | 0 | 24 / 16 |
| runF.txt | 804,000 | 118,426 | 691 | 0 of 2 | 684,883 | 10,678 | 10,678 | 0 | 24 / 16 |
| runD.txt | 1,257,000 | 187,996 | 1,491 | 0 of 6 | 1,067,513 | 16,706 | 16,706 | 0 | 24 / 24 |
| runE.txt | 1,272,000 | 189,750 | 1,185 | 0 of 4 | 1,081,065 | 16,896 | 16,896 | 0 | 24 / 24 |
<!-- end -->

| log | starting spirals | changed squares |
|---|---|---|
| X | the nine spirals of `../seeds.txt` | every single square and every pair of squares, see below |
| A | the same | 1 to 4 squares |
| B | the same | 1 to 5 squares or a random block |
| C, F | moving joint 62/134, step 96/176, corner 165/245, L shapes with corners 27 and 49 | 1 to 3 squares or a block, also up to 10 squares further out |
| D, E | all of these and the three boards of `results/new_corner_boards.txt` | as C, up to 4 or 5 squares, up to 12 or 14 squares further out; given up only after 8,000 turns |

**EXHAUSTIVE window (log X).** For each of the nine spirals, at one moment when its laps are already regular: for every corner of the next two laps, take all
squares that the ant visits there from 40 turns before to 40 turns after the corner word, and flip every one and every pair. That is 694,370 starts. All of them were
run to the end: 687,540 end on a highway, 5,798 in the old spiral and 1,032 in another regular spiral. No emitter, no other fate. (Program not verified. Other moments, and squares that are not visited, are not covered.)

**The unresolved run** in A was followed separately: after 3,831 turns without `V V` the ant finds the same spiral again.

**Two pieces that meet.** In log C (the "1 of 6": the program stopped too early there, which is corrected now), a flip of two white squares outside the moving-joint spiral leaves, about 9 laps later, a fixed joint
44/76 before a corner, and that corner 333 becomes 413/341. The moving joint reaches the fixed one in lap 75, and in lap 81 the ant leaves on the
highway (`results/meeting_board.txt`, also run by `check.py`). The other 17 meetings in C, D, E and F were lost too (not followed to a highway).

## 4. New corners

`results/corners.txt` lists every corner word that turned up and was not in the starting spirals, with words, displacement and class
(`catalog.py`). Main points:

* 57 corners (51 of them new), all with period 1 or 2 laps. A period of 6 or more, which an emitter needs, never appeared.
* **Convex:** 383/311, 413/341 and 371/443 turns are new here (displacement (-34,-5)/(-30,-5), (-39,-6)/(-35,-6),
  (-40,-7)/(-44,-7)). They belong to a second family beside
  303 + 30j: **(383 + 30j)/(311 + 30j)**, lengthened by the 30-turn piece `Q`. `family.py` tests the words in a local model for 24 laps: all fit for
  j = 0..7, and shorter ones (j = -1, -2, -3) do not (`results/family.txt`; tested, not proved). They have
  the other class than 303 + 30j with the same j (dx + dy mod 4 is 1 for 383/311 and 3 for 303). When one of them replaced a corner 303, 333 or 363, a single fixed joint
  44/76 was left on the wall before it, as section 2 demands (`results/new_corner_boards.txt`, `results/meeting_board.txt`).
* **Convex with a moving joint:** 267/275, 347/195, 227/379 and 307/299 are the known corner 69/181 with the moving joint 62/134 one to three `V`
  before it. The joint keeps that distance.
* **Staircases:** corners of 717 to 863 turns made of 303-like corners and a concave corner close together.
* **Concave:** 145/225, 197/317, 229/349, 237/277 and 269/309 were known from `../corners/multi_lap/` and are found again, which is a
  control for the search. The others are new words, many of them with the moving joint one to three `V` behind the corner.
  Both move at the same speed, so the distance stays.
* In all of them dx + dy mod 4 is the same in both laps, as the law in `../corners/multi_lap/README.md` says.

New words are rare: near the corners of the nine small spirals, 5 million trials (logs A, B) gave six new convex words, and only 383/311 and 371/443 are
not a known corner plus a moving joint.

## Checks

* `check.py` is a separate simulator. It ran the boards in `results/new_corner_boards.txt` for 60 laps and found them regular with period 2. It also ran the
  113 new spirals from logs A, B, C, D and F, and the 28 from E, for 40 laps: all regular. (`emit.rs` writes them as POOL lines; those lines are left out of the logs here.)
* Control for "UNUSUAL": with `MAXM=1` a spiral with period 2 may not count as regular. Then the 2-lap corners land in "UNUSUAL" (4 in 66,000 trials).
* `check.py` also found an error in a first version: a joint before a concave corner was called regular, but the corner reaches it later, and
  after 50 laps the ant leaves on a highway. Since then a shrinking gap does not count as regular.

## Limits

* Random samples, up to 4 or 5 flips or one random block of 8 x 8 squares, near the corners and joints of the next two laps.
* Only walls of `V`. A run is given up after 2,500 or 8,000 turns without `V V`. This loses some spirals: of 45,486 followed runs in
  log A one came back to a spiral, after 3,831 turns.
* "Same" is decided after at least 5 laps (more when squares further out were changed), "regular" after at least 24 laps. Both are OBSERVED for that long, not
  certified for ever.
* A piece is what lies between two runs of at least two `V`.
* An emitter with a cycle of more than about 60 laps would not show a clear pattern within 200 laps, but it would still be reported as UNUSUAL,
  because the number of pieces changes.
* The argument in section 2 is not formalised.

## Running

    rustc -O -C target-cpu=native emit.rs
    ./emit ../seeds.txt show 12 14                       # pieces of 14 laps of the 12-square spiral
    ./emit ../seeds.txt 700 1 0 LOG                      # X: seconds (a limit, about 5 minutes needed), seed, 0 = all single squares and pairs
    ./emit ../seeds.txt 240 2 4 LOG                      # A: seconds, seed, flips at most
    NOISE=2 ./emit ../seeds.txt 180 3 5 LOG              # B
    ANY=1 NOISE=4 FAR=10 ./emit shapes.txt 200 14 3 LOG             # F (C: 300 seconds, seed 4)
    LOST=8000 ANY=1 NOISE=3 FAR=14 ./emit all.txt 300 6 5 LOG       # E (D: 420 seconds, FAR=12, seed 5, 4 flips)
    python3 boards.py ../corners/multi_lap/boards/*.txt ../corners/boards/B27.txt ../corners/boards/B49.txt > shapes.txt
    cat ../seeds.txt shapes.txt results/new_corner_boards.txt > all.txt
    python3 check.py results/new_corner_boards.txt 60
    python3 seed5.py 80; python3 arithmetic.py; python3 family.py
    python3 words.py LOG; python3 catalog.py LOG...; python3 table.py LOG...

Large parts of this work were done by AI agents.
