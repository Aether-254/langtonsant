# Clipping arbitrary observers and transferring saturated clocks

Import `ClipPrice` and `ClipSaturation` (namespace
`LangtonsAnt.FinitePassage.Span.History.TraceLimit.Clip`).
Replay with `bash check.sh PATH` supplying **TraceTail**,
**CostLedger** and dependencies. These are analytic results with no
search or assumption of immediate capture.

## The observer envelope

For arbitrary initial thresholds p,z consider the box h=hull(p,z)
obtained by enlarging each of them. If z encloses the initial ink,
then h does too, even if p does not. No changes to the actual
trajectory are made.

* `intersection`: the untagged record bit at h is exactly the AND
  of those at p and z, at every departure. `uniform`: for fixed
  trajectory and z, one H works for **all** p to give equality of
  the h and p clocks from H onward.
* `debt` counts deleted records in a specified finite window.
  If z is the tight head-and-ink baseline (`Grid.Least`), every
  deleted bit must disagree with **every** legitimate observer.
  Thus the same h minimizes Hamming distance to p on every window
  simultaneously. For any z, the maximal debt over all p is exactly
  the discrepancy count between the head-only anchor and z, at
  most their initial L1 gap. The anchor itself attains this maximum.
* `exchange` is an exact target-relative accounting: deleted 1s
  cause new errors at target 1s and remove errors at target 0s.
  `total` bounds the increase uniformly by gap(anchor,z), not
  gap(p,z). The optimal repair statement concerns distance to the
  original record, not distance to an arbitrary target.

## A single-period cap and a clock that is already saturated

Suppose the physical trajectory translates from time T with period
P and drift v. `tally_cap` proves that on any observer, even one
that misses the initial ink or head, the P departures starting at
t have at most |v|₁ marks whenever T+P≤t+1. Each new arrival has
a translated predecessor by that endpoint. The first compared
arrival is at t+1. This is an **upper bound**, not a guarantee of
immediate saturation at arbitrary oversized thresholds.

If P>0 and a containing observer z has a P-periodic record from T,
then its count is exactly |v|₁ on every P-block from T. Consequently
`Clock.includes` gives pointwise agreement of every smaller observer
p with z at every t with T+P≤t+1. No enclosure hypothesis on either
is used in this clock-transfer theorem.
