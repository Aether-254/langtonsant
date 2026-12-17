# Longest observation under a cap on repeat queries

Import `SnowBeacon`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Beacon`. Let H be the
greatest N for which some finite seed having exactly B distinct
initial marks makes at most R repeat queries in [0,N).

* `exists_last`, `Last.unique`, `Last.classify`: H exists and is
  unique for **all** B,R; feasible lengths are exactly 0 through H.
* `Last.step`: granting k additional repeats raises H by at least k.
* `Last.forced`: every successful seed at H makes exactly R
  repeats and its next query is a repeat.
* `iff_plateau`: inverse endpoints are exactly the plateaus
  V(B,H)=V(B,H+1)=H−R with R≤H, where V is the maximum number
  of distinct queries among exact-B starts. Witnesses at different
  budgets need not agree.

## Explicit endpoint chart

For k≥0, B≥1+3k+floor(max(0,k−1)²/2), set
R=2B−1−4k+d and H₀=8B+3−11k. Then `chart` proves:

| d | H−H₀ |
|---|---|
| 0 | 0 |
| 1 | 1 or 2 |
| 2 | 5 |
| 3 | 6, 7, or 8 |

These are bounds, not assertions that every listed alternative
occurs. Equivalently when R≤2B+2 use k=floor((2B+2−R)/4);
the budget condition remains necessary to invoke this result.
In particular, for odd R within this chart, `pinned` gives
H=floor((11R+10B+23)/4). This formula is an upper bound without
the chart hypotheses by `Fits.bound`.

Run `bash check.sh` for a strict replay and axiom audit.
