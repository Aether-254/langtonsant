# Sliding-window support and uncrossing

Entry point `import SlideBook`, namespace
`LangtonsAnt.RangePower.Root.TraceBook.Slide`. Use Lean 4.36.0
with `TraceBook` and its dependencies compiled on an absolute
colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Write R(i,L) for the number of distinct sites at query times
[i,i+L). The terminal head position is not included.
`load s L n` is the sum of R(i,L) for 0≤i<n, so each site
counts once **per window** containing it. All universal
conclusions allow arbitrary initial boards.

* `submodular` bounds the support sum for the union and
  intersection of overlapping time windows by the original
  support sum. In `interpolate`, rotate the right endpoints of
  a batch of windows by a sequence of these uncrossing moves.
  If length x always needs r sites and length y always needs R
  sites, then at any x≤L≤y the sum over y−x consecutive starts
  is at least R(L−x)+r(y−L) (`across`).
* The short-trace grid gives the following lower bounds on
  sums. `repeat_blocks` extends each to an arbitrary start count
  using an individual floor for the remainder.

| width L | consecutive starts | sum at least |
| ---: | ---: | ---: |
| 4–8 | 4 | 2L+8 |
| 8–20 | 12 | 4L+40 |
| 20–48 | 28 | 8L+120 |
| 48–56 | 8 | L+96 |

* For example, `load_eight` gives **at least 151** for
  eight consecutive windows of 55 queries. Starting at T,
  these cover query times T,…,T+61. A canonical finite
  seed with ≤8 black cells gives at most 152 (`squeeze`).
  These bounds do not identify the minimum as 151 or 152.
* Among n starts, at most ceil(n/8) of the length-55 windows
  use ≤18 sites (`rare`), since two such starts differ by
  at least eight. More generally, maxima on m+1≤18 sites
  require a separation ≥cap(m+1)−cap(m) (`separated`).
* `eight_price` allows eight independently chosen retrospective
  lists of ≤18 sites, one fixed within each 55-query window.
  At least seven **window/query pairs** fall outside their
  respective lists, not necessarily seven different times.
* For each even m≤16 the grid gives cap(m+1)=cap(m)+1.
  After a cap(m)-query window covered by ≤m sites, the next
  two queries must be at two distinct sites outside that
  cover (`two_new`). For even 4≤m≤16 a shift by two also
  forces the new equal-length window to use at least m+2
  sites (`two_shift`).

These statements are symbolic consequences of the checked
grid. No new trajectory search is used.
