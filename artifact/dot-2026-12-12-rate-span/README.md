# A shared diameter budget and an exact frontier-event dichotomy

Import `PassageQuiet`.  Namespace `LangtonsAnt.FinitePassage`,
and `.Span` for historical intervals and the record indicator.
Run `bash check.sh "$LEAN_PATH"` with an absolute search path to
the built `PassageEnvelope` and its dependencies (Lean 4.36).

## Opposite sides share one charge

Let C(N) be `recordCharge N`, the larger of 2L and
4 max(0, L−floor(log₂(floor(log₂ L)+3))−2), where
L = floor(log₂ floor(log₂ N)) and log2(0) = 0.

* `interval_records`: suppose [a,b] initially covers the head and all
  black x coordinates. Unless one full translating block with read
  agreement is already witnessed by N, for **any** i,j ≤ N,

      C(N) · ((xᵢ−b)₊ + (a−xⱼ)₊) ≤ N.

  The steps on the two sides are not charged to separate horizons.
  No restriction on y is needed.
* `rectangle_diameter` bounds L∞ separation of any two observations.
  The charge applies once to the excess over the initial diameter;
  taking two independent bounds about the origin would pay twice.
* `Span.width_growth` gives the same estimate for the increase in
  historical x-span during [T,T+N] with **C(N)**, not C(T+N).
  Here [a,b] need only cover initial ink; the running head is
  automatically included. The charge is conditional on no witness
  by the end of the window. Turn the frame to measure y-span.

## First entries beyond the historical rectangle

Start with any finite rectangle covering the initial ink. Include the
head at time zero and enlarge just enough to include each new position.
A record event at tick t means the arrival at t+1 actually enlarged
this rectangle. Count arrivals at T+1 through T+N; `events` stores their
offsets 0 through N−1.

* `event_change` equates this count to the increase in the sum of
  horizontal and vertical spans. `event_bound` gives C(N)·count ≤ 2N
  unless witnessed by T+N. In particular, L·count ≤ N.
* `sparse_iff`: zero upper Banach density of these events is **equivalent**
  to no translating tail. In elementary integers: for every k, all
  windows of sufficiently large length N have k·count < N, uniformly
  in T. The explicit threshold 2^(2^(k+1)) suffices.
* `event_schedule`: for a physical translation of period P and drift
  v, the Boolean indicator eventually repeats every P ticks. Every
  sufficiently late window of length kP contains exactly k·‖v‖₁ events,
  including for a nonprimitive P.
* `syndetic_iff`: bounded gaps between events are equivalent to a
  translating tail. `blocks_trigger` is a finite certificate: M>0
  consecutive blocks of length B each containing an event suffice if
  2B < C(BM). `quiet_block` gives an explicit silent block alternative.

A translating tail need not be assumed standard. These statements do
not prove that all finite initial configurations eventually translate.
