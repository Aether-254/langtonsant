# Four-rank pricing in a nonperiodic band

Entry `import BasinLockReport`, direct dependency
`BasinMillReport`, namespace `LangtonsAnt.Basin.Lock`.
This is a symbolic proof about physical query times. No
read periodicity, translation, recurrence, transience or
fixed upper bound on future queries is assumed.

## A clipped wall

Fix rank x+y when q=false or x−y when q=true. For the low
rank r assume `Marina.Rim s q A B r`: A≤B, start strictly
west of A−1, initially white half-plane x≥A−1, and no
rank r−1 query in columns A−2 through B over the forward
orbit. Write W=B−A. The observed slab of columns is [A,B).
Its fence uses [A,B] on ranks r through r+2, [A+1,B+1] on
rank r+3. Square brackets here include both ends.

`contacts` counts all occupied low columns in the slab (N)
and their starts (R), where a contact at A starts a clipped
run even if column A−1 is occupied. Mark a side at X as cut
if both X−1 and X are occupied at rank r; let D be the sum
for X=A,B. Some C distinct **query times** in the fence pay

- N+R ≤ W+1, 8N ≤ C,
- 9N ≤ C+2 min(R,D),
- 28N ≤ 3C+3R+5 min(R,D).

A complete run receives Mill's price. A clipped one receives
Dike's; even if both ends are cut the one run is discounted
only once. An internal split is justified by actual absence,
not absence from a chosen list. For a partial sample of N
distinct contacts, `charge` still gives at least `count W N D`
times, in particular 9N ≤ C+2D and 31N ≤ 3C+3(W+1)+5D.

Every low query in the slab has a unique time. For any prefix
[0,n), `returns` takes N to be the number observed, defaults
to D=2 and subtracts the number already counted in the fence.
The truncated difference is a lower bound on distinct future
query times in the same fence, including time n. No assertion
that these outstanding queries are consecutive.

## Two walls, on any eventual band

`physical` starts with a finite-support board. After time T
suppose all ranks lie in [L,H], H−L≥7. Then some X works
simultaneously for all B≥A≥X and all prefix lengths n from T.
Count N queries in [T,T+n) at either rank L,H whose original
column lies in [A,B); J queries at ranks L+4 through H−4
(in any column, empty if H−L=7). At least

    max(0, 8N+J−n, 9N+J−n−8, ceil((31N+3J−3n−6W−26)/3))

distinct future times at or after T+n are in `side`: the lower
fence above with r=L, or its quarter-turned upper counterpart.
At rank H−d, d=0,1,2, the upper counterpart uses original columns
[A−d,B−d], and at H−3 uses [A−2,B−2]. The two fences are
rank-disjoint, both in [A−2,B+1]. `repayment` keeps the stronger
sum of the two wall charges less the actual prefix side count,
under explicit freshness `Fresh`. In particular, if all later
columns exceed B+1, `released` proves the three budget
inequalities with zero deficit. This is a return obstruction,
not a proof of clearance or capture.

For a fresh serial replay and axiom audit use Lean 4.36.0 with
an absolute LEAN_PATH supplying the prerequisite chain, then
run `bash check.sh --direct`.
