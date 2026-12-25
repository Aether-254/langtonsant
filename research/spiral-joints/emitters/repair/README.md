# Emitters: search by repair

A second search for a corner that keeps leaving joints on a wall (see [`../README.md`](../README.md)). **Unfinished. No emitter so far.**

The earlier search flipped random squares and lost the ant in almost every trial. `repair.rs` works in a local model (two long walls of `V` and one corner). It changes a few squares near the corner. When the ant is lost, it also changes a square that the ant met for the first time shortly before, and keeps the change if the ant is lost later than before. Corners that become regular join the pool of starting corners. All changes are made before the first step.

A run that survives 13 laps is repeated for 92 laps. The program reports `INTEREST` if the corner needs more than 2 laps to repeat or sends out joints at two different times long after the last change, and `ODD` if no period up to 24 laps is seen.

## State

* `results/convex_partial.log`: convex corners, 6 threads, stopped by hand after about 13 of 45 minutes, so there is no summary line and no count of trials. No `INTEREST` and no `ODD` line. All corners repeat after 2 laps.
* `check.py`, which shares no code with the search, accepts the 8 different corners in it for 40 laps. Four kinds are not in `corners.txt`: 211/203, 283/131, 243/235 and 315/163 turns. They have not been compared with other lists. Two more corners are left out, because a joint was still close to them.
* Concave corners: only test runs of up to 90 seconds, not kept. The long run has not been done.

This is a random search with a program that is not verified. It does not show that there is no emitter.

## Running

    rustc -O -C target-cpu=native repair.rs
    ./repair corners.txt 2700 6 12 convex > convex.log       # seconds, threads, seed
    ./repair corners.txt 2700 6 11 concave > concave.log
    PYTHONUTF8=1 python check.py convex.log concave.log

`corners.txt` holds the corners of `../results/corners.txt` and `../../corners/buried/corners.txt` and the convex corners `K 0` to `K 8`. The program skips `K 0` to `K 2`, whose words do not fit its local model.
