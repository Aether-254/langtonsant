# Is there a second highway? Periods 138 and up

A *highway word* is a cyclic word of reads (white = turn right, black = turn left) of length P that
moves the ant by a nonzero drift v each period and is consistent on a white background: every cell is
read white, black, white, ... in time order, over all periods. Every eventually periodic run from a
finite start gives such a word, and every such word comes from a finite start
(`PeriodicWordRealization.lean`, kernel). The standard highway has P = 104, v = (2,2) up to rotation.

## Result

Status words: **Lean** = proved in the kernel; **exhaustive** = `strip` finished its whole window (a program, not verified).

| drift (up to rotation) | period | rows | result |
|---|---:|---|---|
| (2,2) | 140, 144, 148, 152 | 15 or more | exhaustive, no word |
| (3,1) | 150, 154 | any | exhaustive, no word |
| (3,-1) | 150, 154 | any | exhaustive, no word |
| (3,3) | 150, 154 | 15 or more | exhaustive, no word (needs about 12 GB of memory) |
| (2,2) | 156, 160 | 15 or more | exhaustive, no word |
| (3,1), (3,-1) | 158 | any | exhaustive, no word |
| (3,3) | 158 | 15 or more | exhaustive, no word |

Together with the Lean conditions below this says: **a highway from a finite start whose period is below 162 is the standard one.** The part
from 140 on rests on an unverified program; the part below 138 is Lean, as recorded in the repository. Fewer than 15 rows
are excluded by Lean (condition 5) for a diagonal drift.

The first runs for (3,3) were not valid. They used `--bound` together with `--rows`, and in this combination the
program pruned too much: a missing table entry counted as 255 instead of as "above the limit". This is corrected, and
`check.py` now has a control that fails with the old code. Both (3,3) runs were repeated with the corrected program. They
merge equal states (no `--all`); in 43 small cases this never lost the existence of a word (`check_merge.py`). The other runs in the table do not
use `--bound`.
Their outputs are in `results.txt`.

**Second program.** [`../period-156/`](../period-156/README.md) has a separately written program that confirms all ten cells above and also
excludes (2,2) at 156 and (3,1), (3,-1) at 158. Only (3,3) at 158 and (2,2) at 160 rest on `strip` alone.
The same directory has a review of `strip.cpp`. It found one more bug: with a large `CF`, words that were completed while the
front side was still being listed could be lost (`./strip 2 0 20 16 --free --list` gave 13 words instead of 14). It cannot happen
for a drift with two nonzero coordinates and the values of `CF` used here. It is corrected now, and `check.py` passes again.

## Where "below 138" comes from

| Range | Trust | Where |
|---|---|---|
| P <= 13, and every odd P | pure kernel, default library | `PeriodicWordSmall.lean`, `PeriodicWordReduction.lean` |
| P <= 37 | `native_decide` (5481 axioms, partly run on Kaggle) | `PeriodicNative/Small37.lean` |
| P < 126, < 128, < 132, < 136 | kernel, separate packets | `artifact/dot-2026-12-12-period-124`, `-dawn`, `-period-131`, `-period-135` |
| **P < 138 is 104 and standard** | kernel, separate packet; no `native_decide` | `artifact/dot-2026-12-12-period-137`, `consistent_period_below_138` |
| P < 150 is 104, or drift (2,2) with P = 136, 140, 144, 148 | kernel, separate packet | `artifact/dot-2026-12-12-halo-150-roster` |
| P = 140, 144 | reduction proved in Lean; the finite checks were closed only by the interpreter | `artifact/dot-2026-12-12-paired-140-144-reduction` |

So the statement "below 138" is supported by the evidence in the repository. Two remarks.
* It is not in `README.md` or `drafts/proof-status.md`; those stop at P <= 37. It is only in `artifact/`.
* The two bold/next rows together already give more than either says: every P < 140, and every P < 150
  except drift (2,2) at 140, 144, 148. P = 138 itself was therefore already excluded.

What was checked here: the SHA-256 lists of 15 packets of this chain match, their Lean files contain no
`sorry`, `native_decide`, `axiom` declaration, `unsafe` or `implemented_by`, and the recorded axiom
reports name only `propext`, `Classical.choice`, `Quot.sound`. **The packets were not rebuilt** (hundreds of
large modules); the kernel label rests on the recorded reports.

## Necessary conditions used here

From Lean (packets above and the root library), for a nonstandard highway word:
1. P is even; the ant alternates horizontal and vertical moves, so P = 0 mod 4 gives an even drift in
   both coordinates and P = 2 mod 4 an odd one.
2. |v_x|, |v_y| <= P/42 (`forty_two_mul_linf`). So below 168 no coordinate exceeds 3.
3. v = (1,1) up to rotation is impossible at any P (`UnitDiagonal.lean`).
4. Axial drift needs P >= 168 (`dot-2026-12-12-axial-period-168`; an earlier packet left 156 and 164).
5. For a diagonal drift the path spans at least 14 in x+y, that is at least 15 rows
   (certificates for spans up to 13, `dot-2026-12-12-certified-width-twelve`, `DiagonalCapture.lean`).
6. A coordinate 3 needs P >= 150 (`dot-2026-12-12-halo`).

So below 162 the open cases were: (2,2) at 140, 144, 148, 152, 156, 160 and (3,1), (3,-1), (3,3) at 150, 154, 158
(up to rotation; there is no mirror symmetry, so (3,1) and (3,-1) are different).

## The search (`strip.cpp`)

It does not extend the word in time. It works on the cylinder Z^2/<v> and adds cells across the drift,
from both sides, like a transfer matrix:
* Across a cut it keeps the crossings of each cut edge in time order, which entering crossing leads to
  which leaving crossing, and for every two crossings the best known bound on their time difference.
* Times are real step counts with the fixed period P: one step per visit, a return to the same cell
  takes at least 4 steps, and a copy one period later is exactly P later. A negative cycle of these bounds is a
  contradiction. This was the key pruning: at P = 60 it cut the stored halves from 31313 (order only) to 1779.
* Lower bounds for the missing side come from the crossing counts alone (Dijkstra). With `--rows L`
  only words on at least L rows are sought, and `--stage c` first lists all halves with at most c visits
  and feeds their true least costs into that bound. At P = 104 with 15 rows this cuts 80947 halves to 2239.
* A half with at most CF visits meets a half with the rest. The join is exact: same crossings, no contradiction,
  one closed loop that advances by one period. Every word found is checked again from the definition.

Limits: P <= 250; more than 31 visits to one cell, more than 125 crossings on a cut, or numbers out of
range stop the program with `ABORT` and exit code 3. `COMPLETE` is printed only if nothing was cut.
Merging of equal states compares full byte strings (with `--all` nothing is merged at all). The join uses a hash only as an index and
compares the real data afterwards. The program itself is not formally verified.

## Controls (`check.py`)

All passed (`FAILURES 0`), run with the published source.

| Control | Result |
|---|---|
| All periodic words on any periodic background, P = 8..20, drifts with abs(a)+abs(b) <= 7, against an independent brute force from the definition (`brute.c`), every row window, with and without `--stage` | same sets of words, 0 differences |
| Longer words found by running the ant on random periodic backgrounds (`planted.c`), drifts (2,2), (3,3), (3,1), (3,-1) up to rotation, P = 30..68 (2,2) or 30..50 (others) | every one of them listed (table in the output of `check.py`) |
| `--rows` with `--bound`, drift (3,3), P = 26 and 30, any background, words on at least 3 to 12 rows | no word lost (the old program lost many) |
| The repository's period-44 word with drift (0,4) over an infinite background (`DualFrontCountermodel.lean`) | listed, among 17954 words |
| White background, P = 104, drift (2,2) | exactly one cyclic word, the standard highway; none on 12 or more rows |

These controls test completeness at periods up to 68 (any background) and 104 (white). They do not test it at 140-154;
there the argument is that the code is the same.

## How to run

```
g++ -O3 -march=native -std=c++17 -o strip strip.cpp            # add -DRSZ=16 for less memory with --rows 15
gcc -O3 -o brute brute.c; gcc -O2 -o planted planted.c
python3 check.py .                                              # controls
./strip 2 -2 104                                                # finds the highway, about 10 s
S="--stage 25 --stage 35 --stage 45 --stage 55 --stage 63"
./strip 2 -2 140 --rows 15 $S                                   # about 1 min; likewise 144, 148, 152
./strip 3 -3 150 75 --rows 15 --bound 90 --stage 25 --stage 35 --stage 45 --stage 55   # -DRSZ=16; 154: CF 77
./strip 3 1 150 80 --all                                        # any number of rows
```
