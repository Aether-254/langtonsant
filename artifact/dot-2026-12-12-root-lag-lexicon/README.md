# Effective memory widths and delayed black evictions

Entry point `import LagLexicon`, namespace
`LangtonsAnt.BlackCountBound.Lag`. Use Lean 4.36.0 with
`SuffixLexicon`, `DuoHue` and their dependencies compiled
on an absolute colon-separated LEAN_PATH:

    sha256sum -c SHA256SUMS.txt
    bash check.sh "$PREREQUISITE_PATH"

Fix a positive memory width W, write r=W mod 4, V=W−r
(`round W`). M and E denote the release **black-only**
`missCount` and `evictionCount`. Arguments (a,n) mean the
half-open n-transition window [a,a+n). No finite-support
assumption is used until the final black-population result.

## Exact stream identities

* M_W(a,n)=M_V(a,n) for all a,n (`round_misses`). Indeed
  every return to the current position has a lag divisible
  by four, and membership of this position in the pre-query
  history is unchanged.
* For V>0 and a≥V, E_W(a+r,n)=E_V(a,n) (`delay`).
  The only candidate to be evicted at transition j+V is
  the site queried at j. Delaying to j+V+r cannot introduce
  a new visit to that site in the additional r transitions.
  Its bit is unchanged, and the eviction test is equivalent.
* For 1≤W≤3, every black read misses and every white read
  is evicted black W transitions later. Then
  M_W(a,n)+E_W(a+W,n)=n (`small_pair`). This does not use
  an event estimate at width zero.

## Interval bounds

For a≥V the W-miss interval and the **delayed** W-eviction
interval together pay at least floor(n/L(V)), where L is the
exact physical language size from `SuffixLexicon`. A local
dictionary covering the n+1 aligned-width snapshots is also
allowed (`pair_bound`). For both counters on [a,a+n) itself,

    floor(max(n−r,0)/L(V)) ≤ M_W(a,n)+E_W(a,n).

This trims the r-step seam (`same_window`). When a≥W the
old floor(n/L(W)) also applies, so `effective` takes the
maximum. For 1≤W≤3 the same-window lower bound is n−W;
for W=7 already floor(max(n−3,0)/16) works from a≥4.
The version with denominator floor(14·17^V/10^V) uses
an upper bound on L(V), not its exact value.

## No trimming for growth

Let Δ_V be the change in the V-width live black count from
a to a+n, and G the signed right-minus-left turn count. Then

    floor(n/L(V)) + Δ_V ≤ G + 2 M_W(a,n)

(`growth`). The **full** n appears here; only the original
width-W miss count is needed. For a finite initial board
G is the difference of the endpoint black populations, so
`finite_prefix` improves both terms in the release C2 form:

    B_N ≥ B_W − V + floor((N−W)/L(V)) − 2 M_W(W,N−W).

Here N≥W and the two lists must enumerate the full black sets
without duplicates. The denominator cannot increase by this
change (`monotone`, `full_gain`). The measured local vocabulary
also cannot grow when projecting suffixes to the same right
endpoints (`fewer`); a prefix projection is used instead for
the global languages.
