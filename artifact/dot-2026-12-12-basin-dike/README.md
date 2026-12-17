# Dike: telescoping the signed peak tariff

Entry `import BasinDikeReport`, namespace `LangtonsAnt.Basin.Dike`.
Only direct dependency `BasinLeveeReport`. Run `bash check.sh`
or use Lean 4.36.0 with built dependencies on `LEAN_PATH` and
`bash check.sh --direct`.

For either sign let m≥1 and suppose `Marina.Run s q x r m`:
every signed rank-r site in columns [x,x+m) is queried, no
rank r−1 query occurs in x−2…x+m, the initial ant is west of
x−1 and all initial sites from x−1 east are white. No hypothesis
is made on either exterior rank-r site. No finite-support or
translation assumption is needed.

* `interior` sums Levee's charge on a subinterval whose adjacent
  low columns are inside the run. Both junction values remain
  explicit; for n contacts and K peak queries the inequality is
  3K ≥ 11n + V(right) − V(left).
* For m≥2, the left peak alone pays 3K ≥ 9 + V(inner left)
  in the lower sign, or 6 + V(inner left) in the upper sign.
  The right peak pays 6 − V(inner right) or 9 − V(inner right)
  respectively. If a junction value increases the amount owed,
  it requests this very peak and forces four visits. The two
  endpoint constants sum to 15 in either sign, so the exact
  sum gives 3K ≥ 11(m−2) + 15 = 11m−7. No endpoint junction
  was declared neutral. At m=1 the two actual return-loop
  visits suffice for the same inequality.
* `high` gives K=ceil((11m−7)/3) distinct times on rank r+2,
  in columns x+1…x+m. `price` gives **C=2(m+K+1)** distinct
  times inside `Quay.Fence` (x…x+m on ranks r through r+2,
  x+1…x+m+1 on rank r+3). This always covers the Weir count
  and satisfies **28m ≤ 3C+8**. For m=1,2,3,4,5,6,7 the
  respective guarantees are 8,16,26,36,44,54,64.
* `window` gives C≤H−L and 28m≤3(H−L)+8 when all fenced times
  are in [L,H). The count is of actual query times, not points,
  and is not a deadline before the first arrival.
