# Opening-square rigidity and a larger price interval

Import `SnowRisePlus`. The theorems are in
`LangtonsAnt.Oblique.Clock.Snow.Square`. Count the distinct
sites V queried in [0,n), including W that were initially white.

## Opening-square rigidity (arbitrary boards)

If **10 W + V > 7 n + 20**, then n ≥ 6, the first four turns
are right turns, and query number five (index 4) revisits an
old site and reads black. In fact those four turns return the
head to its starting position. The theorem `forced` includes
the read, the revisit and the explicit inequality V+1 ≤ n.

For V=n, **5 W ≤ 3 n + 10**. This additive constant is sharp:
the duplicate-free two-mark board `hook` has n=V=10 and W=8.
For any finite board with B marks, V=n implies 2 n ≤ 5 B + 10.

`SnowSquare` reuses the existing Glaze table. If the first black
read occurs at i=0,1,2, it restarts after that step in the L row,
with credit 16. At i=3 it uses the RRRL row, credit 14. These
are upper bounds independent of what preceded that suffix.
There is no new trajectory search.

## Larger optimality interval (fixed exact count)

Use duplicate-free finite starts with exactly 1 ≤ B ≤ 15 marks.
Let (t,m) be the same optimizer as in `discovery-rise`:

    k = min(5, floor((B−1)/2)) if B ≤ 13; otherwise k = 6,
    t = 8B + 3 − 11k,            m = 6B + 4 − 7k.

For q > 0 the largest value of qV − pn is qm − pt throughout

* 7/11 ≤ p/q ≤ **2/3** for all these B;
* 7/11 ≤ p/q ≤ **3/4** for B = 1,3,5,7,9,11.

`fixed` proves the exact least constant. `unique` gives the
unique time-volume pair on the open interval. In particular
`nine_fourteen` includes B=13 and B=15, and `two_three` applies
to all six counts in the second range.

`ties` is an iff on measured pairs. At the left end retain the
previous 7/11 face. The only upper-end alternatives to (t,m) are

* n=V=t−4 at 3/4 for B = 1,3,5,7,9,11;
* (n,V)=(t−3j,m−2j), 1 ≤ j ≤ t−m, at 2/3 for the other counts.

This does not imply that each arithmetic alternative can be
realized. B=16 is not covered by this upgrade.

`Square.sandwich` in `SnowSupport` interpolates
between the two supporting inequalities without a determinant
restriction and keeps the equality conditions. Run `bash check.sh`
for manifest verification, Lean replay and the axiom audit.
