# Finite optimization of the strict inverse price

Import `SnowDune`, namespace
`LangtonsAnt.Oblique.Clock.Snow.Ratchet.Ladder.Price.Dune`.
As in discovery-coast, H(B,R) is the maximum number of queries
[0,H) achievable with at most R repeats over all initial states
with exactly B distinct black sites.

Take natural coefficients with **2q < a and 8q < a+2p**.
We restrict to **R ≤ 2B**. To test

    q H(B,R) ≤ aB + pR + C,

`finite` proves that one need only consider

    B + 2(C+1) ≤ 900q² + 100q.

The proof retains half the unit margin from the strict slope
conditions. Twice the error from the square-root term costs
at most B+900q²+100q, leaving a net unit charge on B.

## Entry points

* `least q a p` maximizes the nonnegative part of qH−aB−pR.
  It uses `Quay.maxTime` for the pointwise horizons, selects R
  from 0 to 2B and B from 0 to 900q²+100q.
* `optimal`: the proposed price holds for all restricted
  budgets exactly when C ≥ least q a p.
* `marks`, `repeats`, `champion`: selected B, R and actual
  initial seed attaining that truncated excess. `attainment`
  and `counterexample` give the physical counts. At the selected
  horizon there are exactly R repeats, and the next query is old.

No numerical search is run by the verification. The finite
procedure is not asserted to be fast. The reduction does not
include the boundary 8q=a+2p or unrestricted repeat budgets.
Run `bash check.sh` for strict replay and axiom audit.
