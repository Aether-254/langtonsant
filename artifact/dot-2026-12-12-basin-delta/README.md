# Periodic wall-contact pressure

Entry: `import BasinDeltaReport`. Direct external dependency:
`BasinDamReport`. All declarations below are in
`LangtonsAnt.Basin.Delta`. No new numeric tables.

* Rank is x+y for q=false, x−y for q=true. A March has positive
  period P, positive x displacement k, and exact x-translation
  and rank equality at that period. `onward` produces it on
  `run s T` from a physical HighwayFrom s T P v with v.1=k and
  v.1+Grid.sign q v.2=0. Primitivity is not assumed.
* `phases s q P r d` lists the indices 0≤i<P with signed rank in
  [r,r+d]. These count query **times**, not distinct sites, and
  exclude the terminal index P. Bounds on the first P ranks suffice.
* With finite support, `March.lower` proves **8A≤B and
  36A≤3B+8k**, where r is a lower bound, A counts indices at r
  and B counts those in [r,r+3]. `March.upper` does the same
  for an upper bound r and [r−3,r], by rotating the whole state
  a quarter turn (not reflecting a changing board). No contact
  need occur at a chosen bound. For the lower wall, `March.rate`
  only requires an initial white half-plane x≥X.
* `physical` sums the two bounds on a finite-support diagonal
  translating tail, using the actual state at T. For L≤rank≤H
  with H−L≥7, let E count all phases at L or H, and M those in
  [L+4,H−4], empty when H−L=7. Then **8E+M≤P and
  36E+3M≤3P+16k**. The four-rank bands are disjoint by the
  explicit width hypothesis. This is a necessary condition, not a
  classification or an existence claim.

## Endpoint accounting

After b periods, n consecutive periods fit in [west,east) where
west=x₀−P+bk and east=x₀+P+(b+n)k+1. Choose b once so west−1
is initially white from that column eastwards and strictly east
of the head. Finite support supplies such a cut even after
recentering at T. Exposure and the west margin make every selected
low phase a distinct physical column. They give nA selected contacts;
nothing about unselected visits is assumed.

The width charged by Dam is nk+2P+1. Its four-rank fence allows
columns up to east+1, including later returns. Positive drift
places **every** credited time strictly before (b+n+2P+3)P, so
at most (b+n+2P+3)B times can be charged. `March.slab` records
the exact finite inequality. Uniformity in n then removes the
two fixed endpoint errors; no limiting density assumption is used.

## Replay

Use Lean 4.36.0. Run `bash check.sh` from this packet with the
published prerequisites available to Lake, or `bash check.sh --direct`
with their checked modules on LEAN_PATH. Direct replay checks all
sources afresh in dependency order and audits the public theorems.
