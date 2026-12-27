# Corners by turn word, onto any row of pieces

`cornerwords.rs` lists every way the ant can go round a corner that is the same on **every lap** (m = 1), turn by turn. It uses no board and no window. It continues
`words.rs` in [`../../convex/`](../../convex/README.md), which did this from the wall `B` to the wall `B` up to 32 turns.

**No convex corner on a white outside was found, up to 48 turns.** Not checked by Lean, and the program is not verified.

New here: the outgoing wall does not move relative to a convex corner, so it may be any fixed row of the pieces `B`, `X_0` to `X_3`, not only a wall that repeats.
The incoming wall must be all `B`: the corner makes 2 new columns of it per lap.

| outside | turns up to | nodes | corners |
|---|---:|---:|---:|
| white | 32 | 6,586,771 | 0 |
| white | 40 | 159,833,203 | 0 |
| white | 48 | 3,606,512,136 | 0 |
| one endless black diagonal, `tail=-1` | 40 | 188,574,244 | 223 |

The turns are counted from the end of the last whole `B` of the incoming wall to the start of the first piece of the outgoing one. All these runs went through the whole tree.

## How

The lap before is this lap moved back by (1, 1). So a square was visited before by what this lap does further out on the same diagonal, the farthest first. The turns of one lap along
a diagonal, from the outside inwards, must therefore alternate and start with `R`. This is checked while the word grows. Rules for giving up early are explained in the source.

## Controls

* Without the rules for giving up early (`prune=0`), and with half of them (`prune=1`), the numbers of corners are the same: 24 turns, white outside and a black diagonal in eight places.
* With a black diagonal outside it finds the known convex corner that eats its tail ([`../../corners/`](../../corners/README.md)).
* `concave` finds concave corners from `B` to `B` and from `X_1` to `B`, which are known to exist.
* `check_cornerwords.py`, a plain ant that shares no code, runs 288 listed lines (some are the same corner written differently, or in two lists) for 60 laps each. All last. With one square flipped they
  are lost at once, except 9 where the flipped square is one the ant does not need.

## Corners that eat a tail

With one endless black diagonal outside there are convex corners **from `B` to rows with `X_k`**, not only to `B`. One of them has 39 turns:
`RRLRRRRLRRRRLLLLRLLRRRRLLRLRRRRLLLLRLLR`. They need an endless tail, so they give no finite start.

## Limits

* Only corners that repeat every lap. The corner of `V` repeats after 2 laps and has about 200 turns, far more than this method can reach.
* `X_k` with k > 3 next to the corner on the outgoing wall was not tried.
* No joints, and no other walls than `B` and `X_k`.

## Running

    rustc -O -C target-cpu=native cornerwords.rs
    ./cornerwords convex 40                          # 20 seconds on 5 threads; 48 turns take 7 minutes
    ./cornerwords convex 40 tail=-1 show=100000 > tail40.log
    ./cornerwords concave 24 a=X1 show=100
    PYTHONUTF8=1 python check_cornerwords.py tail40.log

Written with AI agents (Claude).
