# How many sites can Langton’s ant discover?

The ant queries its current site **before** each move. Count distinct sites
queried at times `[0,N)`; the final position at time `N` need not be new.
Write `V` for that count, `W` for how many were white initially, and
`B` for the exact number of distinct initially black cells, even if unused.
An optimum over finite seeds allows a **different starting board and pose**
at each budget and horizon. All coefficients and budgets below are natural.

## Start with the quantity you want

**Exact pointwise algorithms.** [Quay](./dot-2026-12-12-discovery-quay/README.md)
computes `V(B,N)` with `maxVolume B N` and `H(B,R)` with `maxTime B R`
for all natural inputs. `result B N N` and `result B R (Beacon.upper B R)`
give the respective attaining seeds. The finite search may be expensive;
the formulas and brackets below do not require running it.

1. **A uniform price** `qV ≤ pN + aB + C`. Assume `3q ≤ 5p`.
   [Weave](./dot-2026-12-12-discovery-weave/README.md) (`exists_iff`)
   decides whether *some* C works. For `q ≤ p`, zero works. For `q > p`:
   * `11p ≤ 7q`: require `6q ≤ 8p+a`;
   * `11p > 7q`: require **both** `6q < 8p+a` and `2(q−p) < a`.

   [Skyline](./dot-2026-12-12-discovery-skyline/README.md) (`least`,
   `optimal`, `counterexample`) computes the least C or reports none. A rejected C
   has a certified finite counterexample. The finite search bound
   is not a speed guarantee. For a fixed B over all N, see
   [Glaze](./dot-2026-12-12-discovery-glaze/README.md) (`fixed`, `11p ≤ 7q`)
   or [Hook](./dot-2026-12-12-discovery-hook-price/README.md)
   (`price15`, `B ≤ 15`, `q > 0`).

2. **Maximum volume** `V(B,N)`. [Surf](./dot-2026-12-12-discovery-surf/README.md)
   (`Wins`, `best`) includes attainment. For `2B ≤ N ≤ 8B`, set
   `S = 3V(B,N)−2N−2B`, `D = min(N−2B, ⌊(8B−N)/11⌋, ⌊√N⌋)`.
   [Breakwater](./dot-2026-12-12-discovery-breakwater/README.md)
   (`measured`) proves `D ≤ 3S+5` and `S ≤ 11D+29`, **not** an exact
   formula. [Sounding](./dot-2026-12-12-discovery-sounding/README.md)
   (`threshold`) gives the sharp inverse quadratic coefficient when
   `V(B,N) < N`. [Tide](./dot-2026-12-12-discovery-tide/README.md)
   (`decisions`) distinguishes bounded additive error from eventual
   zero error at fixed density.

3. **Longest prefix with at most R repeats**, `H(B,R)`.
   [Beacon](./dot-2026-12-12-discovery-beacon/README.md)
   (`exists_last`, `iff_plateau`) characterizes it by
   `H ≥ R` and `V(B,H) = V(B,H+1) = H−R`. For `R ≤ 2B`, see
   [Ladder](./dot-2026-12-12-discovery-ladder/README.md)
   (`uniform`, `leading`) for growth and
   [Coast](./dot-2026-12-12-discovery-coast/README.md)
   (`criterion`) for exactly when `qH ≤ aB+pR+C` has a uniform intercept.

## Exact values versus brackets

* **No repeats.** [Near](./dot-2026-12-12-discovery-near/README.md)
  (`within_two`) places `H(B,0)` in `[L,L+2]` for
  `L = 2B+1+⌊√(8B+4)⌋`. Through B=15, Hook’s `diagonal15`
  is exact: 4 at B=0, 39 at B=14, otherwise `⌊(5B+10)/2⌋`.
* **Near an attained rail endpoint.** Let `k ≥ 0`,
  `B ≥ 1+3k+⌊max(k−1,0)²/2⌋`, `n = 8B+3−11k`.
  [Jetty](./dot-2026-12-12-discovery-jetty/README.md) (`interval`, `pinned`)
  at `N=n+δ`, `0 ≤ δ ≤ 10` (only through 5 if k=0), gives
  `V(B,N)=⌊(7N+10B+23)/11⌋` except at δ=2,7,8, where it may be one
  less. For `R=2B−1−4k+d`, Beacon’s `chart` gives offsets `H−n` of
  **0**, [1,2], **5**, [6,8] respectively for d=0,1,2,3.

## One fixed orbit

Let `G = V(T+n)−V(T)` count sites new to the *full prefix*.
[Breaker](./dot-2026-12-12-discovery-breaker/README.md) proves
`2G ≤ n+4` for every finite-support start, every sufficiently late T,
and all n. This improves the earlier [Reserve](./dot-2026-12-12-discovery-reserve/README.md)
bound and does not imply translation. The offset 4 is optimal uniformly
over clean windows of varying finite seeds; slope or per-seed sharpness
is not asserted.

For an arbitrary board and window, let `D` count newly discovered sites
that were black initially. [Tiller](./dot-2026-12-12-discovery-tiller/README.md)
proves `2G ≤ n+4D+7`, with sharp offsets 6 if T>0 and 4 if T≥3 and
the window avoids the first positive-time return to the initial head.
[Strait](./dot-2026-12-12-discovery-strait/README.md) gives the exact test
for `qG ≤ pn+aD+C` when `5p ≤ 3q ≤ 6p`: require `6q ≤ 8p+a`
and, respectively, `10q ≤ 13p+C` (all windows), `9q ≤ 12p+C`
(positive starts), or `6q ≤ 8p+C` (regular windows, even with any
fixed lower bound on the start). The prefix test is the same as the
all-window test.
On arbitrary boards, [Diagram](./dot-2026-12-12-discovery-diagram/README.md)
(`Floe.all_iff`) gives an exact test for `qW ≤ pN+C`:
`5q ≤ 8p` and `C ≥ max(0, 4q−4p, 7q−8p, 9q−11p)`.

Each linked README names the Lean imports, namespace and replay command.
