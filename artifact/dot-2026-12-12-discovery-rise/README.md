# Exact fixed-count prices just above 7/11

Import `SnowRiseTie`. The statements are in
`LangtonsAnt.Oblique.Clock.Snow.Rise`.

Fix a duplicate-free finite initial board with exactly B black
sites, 1 ≤ B ≤ 16. Let V be the number of distinct sites queried
in [0,n). For integers p ≥ 0, q > 0 consider the largest qV − pn
over all such boards and all n.

Choose

    k = min(5, floor((B−1)/2))     if B ≤ 13,
        6                         if B ≥ 14;
    t = 8B + 3 − 11k,             m = 6B + 4 − 7k.

The answer is **qm − pt**, attained by (t,m), throughout

* **7/11 ≤ p/q ≤ 2/3** for B = 1,…,12 or 14;
* **7/11 ≤ p/q ≤ 9/14** for B = 13, 15 or 16.

`Window` states the assumptions. `sample` proves attainability,
`value` checks subtraction is exact, and `fixed` gives the least
constant in qV ≤ pn + C. In the *open* interval, `unique` proves
that (t,m) is the only maximizing time-volume pair. This is not
a uniqueness result for the board.

## Equality at the endpoints

`ties` is an iff for any **measured** pair (n,V). In addition to
(t,m) the only possibilities are:

* At 7/11, precisely the previous face (`Face`): replace k by any
  allowed smaller offset j, 0 ≤ j ≤ 6, 2j < B, and B ≥ 14 when
  j = 6. Every such pair exists by `Offsets.sixteen`.
* At 2/3 in the first range, (t−3j,m−2j) for 1 ≤ j ≤ t−m.
* At 9/14 in the second range, (t−14,m−9).

The last two tests make no assertion that all arithmetic
alternatives are realizable. These are certified intervals, not
a claim that the next change of optimum occurs at their upper end.

## Why it works

`earliest` chooses the first pair on the old 7/11 face.
For earlier times the old inequality has positive *integer*
slack. Combine this with V ≤ n and the bound on t−m (3 or 7)
to get the second supporting inequality, `planes`. The two
supports have determinant one; `blend` interpolates with natural
coefficients and keeps track of exactly which equalities matter.
No new trajectory search is needed.

Run `bash check.sh` for the manifest check, Lean 4.36.0 replay
and comparison with the recorded axiom audit.
