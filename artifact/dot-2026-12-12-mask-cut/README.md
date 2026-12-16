# Cutting the inner search and the actual-source deadline

Entry point `import PunchTime`, namespace
`LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch`.
Use `bash check.sh PATH` with **PunchGain** and dependencies.
Only symbolic proofs are replayed. There is no concrete mask search.

Use m=shrink l, q₀=|m|, L=2p its shortest even multiple, d=anchor m,
a=fee m, D=gaps p a and M=2(p−a)D. As in PunchGain, put
M′=M−2D, N′=count m=2^M′, N=2^M. This is an exact index-space
reduction by a factor 4^D, not a statement about measured runtime.

## A smaller executable inner test

* `before` searches for the first positive k at which the full
  length-M name recurs, now only through H=maxHit m:
  N′ for even q₀, floor(N′/2) for odd q₀.
* On a short miss, the last possible compared read is LH+M−1 for M>0.
  As before, on a hit P=Lk, `examine` checks the physical return
  (black lists at state times 0 and P, positions at M,...,M+P−1)
  and ordered mask plus mass (departures [P,2P) with arrivals through
  state time 2P inclusive). Thus max(LH+M,2LH) suffices as a state-time
  horizon per index. Compression shortens the search, not M itself.
* `limited_exact` proves equality with the old first-match attempt
  on every guarded in-range r for m=shrink l. A first match beyond H
  need not be impossible; it cannot pass both tests. `fastPool_eq`
  gives ordered list equality with the earlier `thin m` across the
  full domain, not merely agreement on the existence of some witness.
  `fastWords` and `fastPeriods` preserve the previous output lists.
* `fastFind_iff` is a global occurrence decision by the first success.
  `fastResult` gives a translating seed with at most M′ black entries,
  least physical and read period Lk from time zero, and literal mask l
  from departure Lk+L−d−1. A returned (r,k) uses the **expanded**
  transcript index r, not the compressed loop counter.

## Bound on the original trajectory

`source` applies to every legitimate view v with nonempty mask l
repeating exactly at departures T,T+1,... . It proves that some pair
(r,k) in `fastPool l` and i≥0 satisfy

    0<k≤H,   i+k≤N′,   P=Lk,   U=T+d+1+L(p+i),
    T≤U≤T+B,   U+P≤T+d+1+B,   B=L(p+N′).

The original trajectory physically translates **from U**, with its
own displacement, and its reads from U agree term by term with the
seed's reads from zero. Its eventual read periods and eventual physical
periods are both exactly the multiples of P. Neither U nor T is asserted
earliest. The pair can depend on the trajectory and need not be the
first success returned by `fastFind`.

`bound_lt` proves B is strictly smaller than the former L(p+N) on
every occurring m. The odd-length improvement of H limits k only;
the proof does not replace N′ by H in the bound on i+k.
