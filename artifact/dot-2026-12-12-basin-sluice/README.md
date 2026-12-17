# Three free odd queries in every nonsingleton maximal run

Entry: `import BasinSluiceReport`. Direct prerequisite:
`BasinCatchmentReport`. Namespace `LangtonsAnt.Basin.Sluice`.
The twelve modules are symbolic; no tables or measured bounds
are used.

## Scope of the local statement

Take the signed rank (x+y for q=false, x−y for q=true) and
the exact `Buoy.Line s q x r m` hypotheses, with m≥2:

* The starting first coordinate is strictly below x−1, and
  initially the half-plane of columns ≥x−1 is white.
* In rank r every column x,…,x+m−1 is queried, and the two
  neighbors x−1 and x+m are never queried at that rank.
* In rank r−1 none of columns x−2,…,x+m is ever queried.

A participating even time is a query on that run of rank r,
or on rank r+2 in columns x+1,…,x+m. Its successor lies on
rank r+1 in columns x,…,x+m or rank r+3 in columns x+1,…,x+m+1.
These odd sites and the intervening ranks lie in the same
`Quay.Fence` used for separated runs. `third` gives at least
three distinct odd query times in this fence **not** immediately
following any participating even time. They need not be visits
to distinct sites, nor need each precede a participating time.

Thus `halo` gives at least 2(m+n)+3 distinct query times
in the fence whenever n distinct query times on the selected
peak slab (rank r+2) have been established. No bounded duration,
last visit, finite support or translating-tail hypothesis is
required. This does not treat an arbitrarily chosen subrun
as maximal and does not assert attainability.

## Proof outline

Let k+2 be the first low query, and call an even component
a maximal chain of participating queries two ticks apart.
Suppose at most two free odd times are available.

1. The peak at k has a strictly earlier query. Before k+2
   a link between two participating peaks must turn black
   at an internal hub. Its prior white query uses one of
   those peaks, so the first participating time d cannot
   link to d+2. In particular a second component is needed.
2. Once the second component begins at u≤k, every later
   participating query must have its two-step predecessor:
   otherwise its preceding odd time would be a third free
   time. Strictly directed motion between peaks before k+2
   forces the query at k to repeat the one at d, while all
   peaks strictly between d and k are new when visited.
3. From k the forced reads are BWWWWB. There is a later
   low in a different column because m≥2, and it cannot
   occur before k+8. Backward propagation now forces both
   k+6 and k+8 to participate. This is where the possibility
   of an exit to a peak outside the selected slab is ruled
   out; no internal-hub hypothesis was presumed.
4. If u=k, the identical physical approach hub at d−1 and
   k−1 has two white reads. An intervening visit must exist
   and cannot follow any participating even time. This gives
   a third free odd time, even allowing intervening excursions.
5. If u<k, the peak at k−2 is white and is visited again at
   k+6. No intervening black query is there, so k+6 is black
   and k+7 returns to the hub at k−1. At both hub visits the
   two neighbors participate, forcing two black reads. Between
   them all ranks are at most r+2, so no intervening white
   read can lie on that rank-r+3 hub. This too is impossible.

## Replay

Lean 4.36.0 with the dependency and its prerequisites on an
absolute LEAN_PATH. Run `bash check.sh --direct` for the
fresh serial build and ordinary axiom audit.
