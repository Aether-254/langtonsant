# Unconditional pauses in the four-sided record signal

Import `PassageEnclosed`. Namespace `LangtonsAnt.FinitePassage.Span`.
Run `bash check.sh "$LEAN_PATH"` with Lean 4.36.0 and an absolute path
containing built `AxisTenTransfer` and `PassageQuiet` and their
dependencies. There is no new numerical certificate.

## What is counted

Fix an arbitrary closed axis-aligned initial rectangle containing
every initially black site. Enlarge it by the initial head position
and every subsequent arrival. A record tick is a departure whose
arrival strictly enlarges one of its four sides. There is at most one
enlargement per tick. Write E(T,N) for the number of such ticks among
departures T,…,T+N−1 (arrivals T+1,…,T+N). Let X,Y be the two side
lengths at T, measured as differences of endpoint coordinates, and put
m = min(147,X)+min(147,Y).

The unconditional bound `twenty_one_events` is

    21 E(T,N) + m ≤ N + 615.

In particular the additive allowance is 321 when both initial spans
of the window are at least 147. This counts all four sides; it does
not give a coefficient of 42 for the sum of the two axes or assert
any bound on the number of newly visited interior cells.

## Why opposite directions do not double the time budget

On each side of one axis, `anchored` extends the fresh-cut bill
F(r) = due(r) + 4·max(r−13,0) back to the actual initial head. If
both sides are expanded by r,l, let e,w be the distances from the
head at the start of the window to the old right and left edges.
If one side is never expanded, set its approach distance to zero.
With the two expansion observations in either order, `joint_clock`
gives

    4(F(r)+F(l)) + 2(e+w) + 2 min(r+e,l+w) ≤ N+1+2(r+l).

The return leg is charged as well as the approaches. Using
F(r) ≥ max(11r−80,7r−28) gives the per-axis bound

    42(r+l) + 2 min(147,X) ≤ N+615.

Adding the two axis estimates and using the exact record/extent
identity gives the stated four-sided inequality.

## Consequences without any tail hypothesis

* `quiet_twenty`: in every 12,320-step interval, at least one of
  the 616 aligned blocks of 20 steps has no records. If X,Y ≥ 147
  then 322 such blocks (6,440 steps) suffice.
* `quiet_iff_enclosed`: throughout a quiet block, the head stays
  in the closed enclosure as it stood at the start of that block.
  This need not mean that the head stops, retraces its path, or
  avoids new sites inside the enclosure.
* `finite_enclosed_twenty` chooses one fixed initial box for a
  finite-support board and gives the geometric conclusion for every T.
* `quiet_twenty_count`: among any N candidate starts T,…,T+N−1,
  at least (N+20m−12680)/21 start a quiet 20-step interval (round up,
  and ignore a negative bound). Overlapping intervals are counted,
  and the final candidate may use the subsequent 19 ticks. Thus the
  lower density of such starts is uniformly at least 1/21.
  `quiet_count` gives the general count formula for arbitrary lengths.

No periodicity, nonperiodicity, strip, or preferred escape direction
is assumed; no universal standard-highway conclusion follows.
