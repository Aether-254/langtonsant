# Bounded axis-aligned chords and oblique translating tails

For a finite-support Langton ant, the following are equivalent
(`LangtonsAnt.Oblique.chords_iff`):

1. There is a uniform bound D on the length of every horizontal and
   every vertical chord of the visited set, including the transient.
   In other words, whenever two visited sites have the same x, their
   y coordinates differ by at most D, and vice versa.
2. Some tail is a translating highway whose translation has **both**
   coordinates nonzero.

This criterion makes no assumption about slope, speed, heading, read
period, chronological ordering of chord endpoints, or the number of
intervening visits. It is not a proof of the highway conjecture:
bounded chords from arbitrary finite support remain unproved, axis
translations are not excluded, and the resulting periods are not
asserted to be standard.

## Other equivalences

For a fixed coordinate orientation, call a pair comparable if p.x ≤ q.x
and p.y ≤ q.y. Then for finite support these are equivalent:

* After some finite time, all comparable visited pairs have bounded
  Manhattan distance (`Narrow`).
* There is a translating tail with opposite nonzero coordinate signs
  (`narrow_iff`).
* Some tail lies between B and B+W in a projection a·x+b·y for **positive
  integers** a,b (`narrow_iff_rational`).

No rational direction has to be supplied to force the translation.
One quarter turn handles the other sign case (`nonaxial_iff`). The
converse uses only the geometric and heading translation from
`HighwayFrom`, not an additional read-period hypothesis.

## Explicit bounds

Suppose a time tail lies in B ≤ a·x+b·y ≤ B+W for a,b>0. Put

    k = min(a,b),  r = ⌊a/k⌋−1,  H = ⌊W/k⌋.

More generally, the hypothesis `Cone s r H` just requires
(r+1)(q.x−p.x) + (q.y−p.y) ≤ H for comparable visited pairs.

Define V(d)=0 for d<0 and otherwise

    V(d) = 3 + 2 V(d−1) + 2 V(d−r−1).
    C = ∑_{0≤j≤H} V(min(j,H−j)).
    L = ⌊(max(H−r,0)+1)/2⌋.
    M = max(H−r−1,0).
    K = ∑_{0≤j<L} V(min(2j+1,M−2j,⌊M/2⌋)).

`Tube.effective` produces a positive period P, translation (m,n), and
an exactly periodic read tail, satisfying

    m·n < 0,     a·m + b·n = 0,
    |m| ≤ L^K,   P ≤ |m| C.

The kernel statement uses a disjunction for the sign test. For any
already translating tail with m≠0, the period estimate `Tube.period`
holds **even on an infinite initial board**. It is the existence of
a translation and the bound on |m| for one chosen tail that use finite
support. For coprime a,b, `Tube.primitive` also bounds b and a+b solely
in terms of H, by the corresponding horizontal and period caps with
r=0. Thus only finitely many reduced normals are possible at bounded
normalized width.

These numerical coefficients are kernel-checked in `ObliqueExamples`.
They are conditional bounds, not witnesses. For example, `tube_two_one`
gives (m,−2m), |m| ≤ 6^1302 and P ≤ 4878|m| for a=2, b=1, W=13.

| a | b | W | r | H | L | K | C |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 13 | 1 | 13 | 6 | 1302 | 4878 |
| 2 | 1 | 15 | 1 | 15 | 7 | 2853 | 13356 |
| 3 | 1 | 20 | 2 | 20 | 9 | 7779 | 52683 |
| 3 | 2 | 20 | 0 | 10 | 5 | 1563 | 6813 |
| 4 | 3 | 27 | 0 | 9 | 5 | 1359 | 2718 |
| 7 | 6 | 48 | 0 | 8 | 4 | 540 | 1695 |
| 5 | 2 | 34 | 1 | 17 | 8 | 9780 | 36522 |

For a uniform chord bound D, `Chords.effective` gives a period bound
L^K C with r=0, H=2D(D+1), in the original or rotated coordinates.

## Proof map

* `ObliqueRank` takes the largest weighted distance from a comparable
  southwest site to each visited site. This intrinsic rank lies in
  [0,H], increases by at least one northward and r+1 eastward, and
  reflects under a half turn. `ObliqueVisits` applies the earlier
  wrong-colour charge in these two directions. `ObliqueColumns` uses
  injectivity of rank along a column to bound its total traffic by C.
  Every column is eventually avoided, forcing escape to one end.
* `ObliqueEdges` bins east crossings by half the source rank. Distinct
  crossing sites on a cut have equal parity, hence source ranks at
  least two apart. A bin is charged at the better endpoint of its
  single edge. This gives K. `ObliqueAlphabet` subtracts the minimum
  entry row **separately on each cut**, leaving L possible heights.
* `ObliquePadding` proves that complete signatures on identical fresh
  half-planes are prefix-free: a last, infinite visit cannot coincide
  with one that exits. Thus padding to length K costs no extra symbol.
  `ObliquePump` finds a collision within L^K columns; the difference of
  local origins supplies the vertical translation. `ObliqueTail` bounds
  the period, and `ObliqueTube` proves exact tangency.
* `ObliqueGrid` uses connectedness to find a horizontal edge across
  every occupied column gap. With chord bound D, pairs separated by
  at most j columns are within D(j+1) rows, and conversely. Thus at
  horizontal separation >D(D+1) the vertical separation exceeds D.
  `ObliqueOrientation` shows that the vertical order of such a pair
  persists on every larger horizontal interval. A rising and falling
  pair would contradict each other on their common outer interval.
  The same reasoning with axes exchanged gives the required comparable
  diameter in one orientation. `ObliqueChords` also absorbs arbitrary
  finite transients into the chord bound.

## Reproduction

Run `bash artifact/dot-2026-12-12-oblique/check.sh` with Lean 4.36.0.
Only `+PeriodicWord` is built in the main project. The required strip
and effective-bound modules plus all files here are then checked from
source in a temporary directory. The 31 axiom reports must match
`axioms.txt`; they use subsets of propext, Classical.choice, Quot.sound.
Run `sha256sum -c SHA256SUMS.txt` in this directory to verify integrity.
