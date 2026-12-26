# Emitters: search by repair

A second search for a corner that keeps leaving joints on a wall (see [`../README.md`](../README.md)). **No emitter found.**

The earlier search flipped random squares and lost the ant in almost every trial. `repair.rs` works in a local model (two long walls of `V` and one corner). It changes a few squares near the corner. When the ant is lost, it also changes a square that the ant met for the first time shortly before, and keeps the change if the ant is lost later than before. Corners that become regular join the pool of starting corners. All changes are made before the first step.

A run that survives 13 laps is repeated for 92 laps. The program reports `INTEREST` if the corner needs more than 2 laps to repeat or sends out joints at two different times long after the last change, and `ODD` if no period up to 24 laps is seen.

## State

| | convex | concave |
|---|---|---|
| time, 6 threads | 45 minutes | 45 minutes |
| trials | 14,403,072 | 18,711,956 |
| ended in a known corner | 61,309 | 96,808 |
| new regular corner, repeats every lap | 1,774 | 1,531 |
| new regular corner, repeats every 2 laps | 4,562 | 6,950 |
| `INTEREST` or `ODD` | 0 | 0 |

Most trials lose the ant within 13 laps. The counts of regular corners include repetitions.

* `results/convex.log`, `results/concave.log`: the two runs. `results/convex_partial.log` is an earlier convex run, stopped by hand.
* `check.py`, which shares no code with the search, accepts all 579 different corners of the two runs for 40 laps. They are of 283 kinds, and 256 of these are not in `corners.txt` (not compared with other lists). Corners with a joint still close to them are left out.
* `corners_2.txt`: `corners.txt` and one corner of each of the 256 kinds, as a start for a longer concave search.

This is a random search with a program that is not verified. It does not show that there is no emitter.

## Running

    rustc -O -C target-cpu=native repair.rs
    ./repair corners.txt 2700 6 12 convex > convex.log       # seconds, threads, seed
    ./repair corners.txt 2700 6 11 concave > concave.log
    PYTHONUTF8=1 python check.py convex.log concave.log

`corners.txt` holds the corners of `../results/corners.txt` and `../../corners/buried/corners.txt` and the convex corners `K 0` to `K 8`. The program skips `K 0` to `K 2`, whose words do not fit its local model.
