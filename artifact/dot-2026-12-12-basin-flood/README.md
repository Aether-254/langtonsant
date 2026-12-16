# Flood: crowding forces distinct diameter-nine columns

Import `BasinFloodReport`, namespace `LangtonsAnt.Basin.Flood`.
The direct prerequisites are `BasinWharfReport` and
`BasinShelfReport`. The signed cone input `Cone.Checked` is an
explicit parameter, so this symbolic package requires **no**
generated table. It can be discharged by the separate checked
table package. No ten-unit barrier is used or established here.

## Finite statement

For `density`, let x≤t and let the head start strictly west of x.
Let N be the first arrival at t+12. In the extended slab of
columns x,…,t+11 suppose that

* each site **queried** at a time i<N was white **initially**;
* the vertical diameter of the queries **strictly before N** in
  each individual column is at most nine (`Limit`).

For any two pre-N queries at (x,y) and (t,z), let K count the
**distinct columns** of that extended slab with vertical diameter
exactly nine. Then, given the signed cone input,

    |y−z| ≤ t−x + 10 + 36 K.

`Roster` is a duplicate-free list W with exactly those columns:
each has a pair of witnessing times i<j<N with absolute vertical
separation nine. Thus K is W.length, not a count of pairs or of
individual visits. The endpoints y and z can be queried in either
order. There is no finite-support, eventual direction or permanent
strip assumption. The terminal head position is not a query.

`first_fan` gives one roster simultaneously for every pair in
[A,B], with the slab [A,B+12) and first arrival at B+12. The
stronger local charge bound is

    |y−z| + due W (x−1) ≤ t−x + 10 + due W t.

`fan` allows any terminal pose at or beyond B+12 if the queried
initially white condition extends to all x≥A before N. The proof
of `transfer` applies the geometric argument to an erased eastern
half-plane with **identical** positions through N. The roster and
diameter comparisons concern the original prefix.

## Proof and multiplicity

At a first crossing of column X at height Y, the position in X−1
just before entry turns north-to-east on white or south-to-east
on black. The first case supplies a query in X−2 at Y−1. In the
second, the initially white site was previously queried, and its
horizontal neighbor on that visit must be in X−2 at Y (`approach`).
This is a statement about actual queried points, not a reflection
of the turn rule.

Descend westward from a signed query at t. If a signed predecessor
of cost at most one exists, take it. Otherwise the two-column
argument `drop` costs at most eight: the first eastern launch and
its western exit one level below it are both observed, and the
first-turn checkerboard constraint removes the final unit in
`launch_height`. This works for each sign separately. If the
twelve-column window [t,t+12) has no nine-gap, the signed cone
test and two adjacent corner constraints instead give the two-step
cost two (`flat`). If a two-step descent would cross the left
endpoint, `Slab.debit` uses the actual one-column estimate:
at most eleven in the clean case and at most fifteen otherwise.
The initial endpoint x=t uses the diameter cap alone.

A witness column c contributes the integer potential

    allot c t = 6 min(6, max(0, floor((t+13−c)/2))).

This is nondecreasing in t, between 0 and 36. When t≤c<t+12,
the decrease from t to t−2 is at least six, **including** the
first eligible t=c−11. Hence each exceptional two-step excess
of at most six is paid by a real drop of the summed potential.
These decreases telescope even if the same column is repeatedly
used, since the descent intervals do not overlap except at their
endpoints. The t=x+1 boundary is covered by keeping due at x−1,
not by assuming that the full two-step descent still lies in the
slab. No bound of one exceptional window per column is needed.

Run `bash check.sh` here or `bash check.sh --direct` with Lean 4.36.0
and the matching prerequisite oleans on LEAN_PATH. The checker
verifies the manifest, rebuilds all six modules with warnings fatal,
and audits the theorem dependencies.
