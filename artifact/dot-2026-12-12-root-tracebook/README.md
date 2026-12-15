# Exact short traces by site and ink budgets

Entry point: `import TraceBook`, namespace
`LangtonsAnt.RangePower.Root.TraceBook`. Use Lean 4.36.0, Python 3,
and compiled `AdaptiveCheck`, `PeelLists` plus their dependencies
on an absolute colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

A window of n queries counts positions at T,…,T+n−1. It does not
count the additional terminal position at T+n. All ink bounds below
refer to the board **at the start of this window**, not some earlier
initial board of the same orbit.

## Exact grid

For a budget m of distinct queried sites and M initially black
sites, `exact_ink` says that a window of length n exists iff n is
at most the displayed entry. The last column also gives the exact
answer with no restriction at all on the board (`exact_free`).

| m / M | 0 | 1 | 2 | 3 | 4 | 5 | 6 | ≥7 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 | 3 |
| 4 | 5 | 6 | 6 | 6 | 6 | 6 | 6 | 6 |
| 5 | 6 | 7 | 7 | 7 | 7 | 7 | 7 | 7 |
| 6 | 7 | 8 | 12 | 12 | 12 | 12 | 12 | 12 |
| 7 | 10 | 11 | 13 | 13 | 13 | 13 | 13 | 13 |
| 8 | 11 | 17 | 17 | 18 | 18 | 18 | 18 | 18 |
| 9 | 12 | 18 | 18 | 19 | 19 | 19 | 19 | 19 |
| 10 | 20 | 21 | 22 | 25 | 26 | 26 | 26 | 26 |
| 11 | 21 | 22 | 23 | 26 | 27 | 27 | 27 | 27 |
| 12 | 22 | 23 | 27 | 29 | 29 | 32 | 32 | 32 |
| 13 | 25 | 26 | 28 | 30 | 31 | 33 | 33 | 33 |
| 14 | 26 | 32 | 32 | 33 | 37 | 37 | 40 | 40 |
| 15 | 27 | 33 | 33 | 34 | 38 | 38 | 41 | 41 |
| 16 | 35 | 36 | 37 | 41 | 41 | 45 | 45 | 46 |
| 17 | 36 | 37 | 38 | 42 | 42 | 46 | 46 | 47 |
| 18 | 37 | 38 | 44 | 45 | 49 | 49 | 52 | 55 |

* Every maximum is attained on a finite board, starting north
  at the origin, using exactly m distinct sites (`canonical`).
  `exampleSeed m M` gives an explicit list of black cells.
* For an unrestricted maximum the least sufficient initial ink is
  min(7, max(0, floor(m/2)−1)) by `threshold`. On **every**
  extremal window at least this many distinct queried sites start
  black and at least this many start white (`both_colors`).
* `window` only needs the limited color count within the covering
  list; the rest of the board can be arbitrary. The list and the
  limited color may be selected retrospectively.
* In particular **every 56–62 query window requires at least 19
  distinct sites**, and one north-facing seed with at most eight
  black cells attains 19 for every one of those lengths (`plateau`).
  The 60-query case is `sixty`. No upper profile for m=19 is asserted.

## Exact exterior offsets

Fix an arbitrary list of at most m sites, chosen even after observing
the window but held fixed throughout it. Entries may repeat. Let E
count all query **times outside** this list. For natural q,a,K,
`exterior` gives the exact additive constant in the universal law

    q n ≤ a E + K

whenever q·width ≤ a·gain:

| m | width | gain |
| --- | ---: | ---: |
| 0–1 | 4 | 4−m |
| 2–3 | 8 | 6−m |
| 4 | 20 | 10−m |
| 5–12 | 48 | 18−m |
| 13–18 | 56 | 19−m |

Write U(m) for the final column of the grid. The least K is

* q U(m) except at m=3,5,7,9;
* max(q U(m), q U(m+1)−a) at those four odd values.

This is still necessary on canonical finite boards with at most
seven black cells (`exterior_finite`). Equivalently `occupancy`
gives the least K in a V ≤ d n + K for V=n−E and q=max(a−d,0)
under the same slope condition. These are exact **intercepts at
the specified slopes**, not a claim of optimal asymptotic slopes.
The affine offsets imply a strict uniform improvement over the
displayed long-window gains for 1≤m≤18 via the previous adaptive
result (`strict_outside checked`); no small explicit onset is implied.
For example:

    m=9:   3 n ≤ 16 E + 62
    m=11:  7 n ≤ 48 E + 189
    m=17:    n ≤ 28 E + 47
    m=18:    n ≤ 56 E + 55

For still larger lists the earlier opposite-pair peeling argument
gives the following non-sharp extensions (`odd_peel checked`,
`even_peel checked`):

    m≤17+2k: n+65  ≤ 28 · 3^k (E+4)
    m≤18+2k: n+169 ≤ 56 · 3^k (E+4).

## How the proof works

Normalize the start to the north-facing origin. If its first
query reads black, reflect and complement the board. A tape tracks
k discovered sites and the number c of fresh black reads in this
normalization. The original constrained color accounts for either
c or k−c of them, so its budget is at least min(c,k−c). Check the
clock at fresh queries, **before** adding the new site. On a known
query the tape determines the unique continuation. On a fresh
query check both colors or close when nineteen sites are required.
Knowing a previously queried bit never changes its initial charge.

For the exterior theorem, append one site for every exceptional
time. Each full block of the indicated width costs at least the
indicated gain. The exact table bounds the final shorter block.
Zero-exception and four explicit one-exception tests certify the
intercepts in the reverse direction.

The untrusted `book.py` writes eight batches plus a merge and
the finite witness tests. There are 491,804 scan nodes, 64 kernel
reductions and 93 checked joins. The 152 grid entries are replayed
using 31 initial black lists directly on the ant, independently of
the adaptive tape. The replay script checks hashes and all axiom
reports.
