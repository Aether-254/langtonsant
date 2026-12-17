# Three predecessor reads give a six-unit bound

Import `SnowWindward` for the upper bounds or
`SnowWindwardSharp` for the varying-seed witnesses, namespace
`LangtonsAnt.Oblique.Clock.Snow.Wake.Windward`.

In [T,T+n), G counts first-ever discoveries and D counts
those among them at sites that were black at time zero.
Suppose **T ≥ 3**. No support hypothesis is needed below.

## Charging a possible first return

The predecessor reads at T−3,T−2,T−1 select ordinary rows
already checked by Hail. Here R is white, L black:

| Suffix | Zero-based row | Credit |
| --- | ---: | ---: |
| RRR | 18 | 5 |
| LRR | 34 | 3 |
| RRL | 19 | 6 |
| LRL | 77 | 6 |
| ·LR | 31 | 5 |
| ·LL | 49 | 6 |

The dot is either read. `predecessor` proves

    5G + hold(T+n) ≤ 3n + 6D + credit + hold(T).

The reserve `hold` is 2 if an exceptional old black read
still lies ahead, and 0 otherwise. Such a read has no
positive-time predecessor at the same site, so it can occur
only on the first positive return to the initial head.

* `windows`: 5G ≤ 3n+6D+8, always.
* `quiet`: **5G ≤ 3n+6D+6** if no such exception lies in
  [T,T+n). Neither an earlier nor a later exception matters.
  `disjoint` shows at most one disjoint window can exceed
  this latter bound on a given run.
* `settled`: **5G ≤ 3n+6** if every black read in that
  window has a positive-time predecessor. This excludes
  fresh black marks as well. `eventual` obtains this bound
  for every sufficiently late window on each finite board.

## Sharpness as the seed varies

For the even line with B initial marks, T=8B+10 and n=3,
G=3 and D=0. In fact every black read from T onward has a
positive-time predecessor. The intercept 6 is least on these
domains even with an arbitrarily large fixed lower bound on T
(`finite_sharp`, `quiet_sharp`). These witnesses vary the
start board with the lower bound; this packet alone makes
no lower-bound claim for one fixed orbit's eventual windows.

Run `bash check.sh` for strict replay and axiom audit.
