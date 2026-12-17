# The remaining inverse-price boundary is one spike question

Import `SnowPylon`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Pylon`.
For an exact count B of distinct initial marks let H(B,R) be
the maximum horizon with at most R repeats among queries in
[0,H). As in discovery-coast, only **R ≤ 2B** is priced.

A spike at B means H(B,2B)=8B+5. Equivalently, the maximum
volume at (B,8B+5) is 6B+5 (`end_volume`). A spike would
require B≥1. **Whether any spike exists remains unresolved.**

## Reduction

Assume natural coefficients with 4p ≤ 11q and 8q+d = a+2p.
Then `criterion` proves the global price qH ≤ aB+pR+C for all
restricted B,R holds exactly when all of the following hold:

* 4q ≤ C;
* 3q+p ≤ d+C;
* for every B≥1 with dB < q, a spike at B implies 5q ≤ dB+C.

The first two tests come from H(0,0)=4 and H(1,1)=11.
For d>0, the third has only the finite candidate range
1 ≤ B ≤ floor(max(q−1,0)/d) (`shortlist`). Neither the
spike test nor a numerical optimizer was run. If d≥q or p≥2q,
`simple` gives the exact least C directly:
max(4q, max(3q+p−d,0)).

## Boundary d=0

The test is now over all positive B if q>0, not a finite
shortlist. For p<2q, `dichotomy` gives the least C as 5q
**if** a spike exists, or max(4q,3q+p) **if none exists**.
At p≥2q the earlier unconditional 3q+p result applies.
All maxima and prices allow different finite seeds at different
budgets. Run `bash check.sh` for strict replay and axiom audit.
