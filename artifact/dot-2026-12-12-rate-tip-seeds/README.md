# Global existence of exact odd trains: canonical finite seeds

Run `bash check.sh "$LEAN_PATH"` with Lean 4.36.0. Provide **TipPrimitive**
(the tip observer packet), **CornerBarrier** (the symbolic corner packet),
and their transitive imports. The script rebuilds these seven modules in
a temporary directory and compares the strict axiom reports. It imports
no numerical corner tables and executes no concrete parameter search.

## Exact proposition

Namespace `LangtonsAnt.FinitePassage.Pulse.Corner.Tip`. For m > 0 write
q = 2m + 1. A view v includes an initial board, head, direction and four
bounds enclosing all initial black cells (`v.Legit`). A mark at t means
that the move t → t+1 expands the historical bounding rectangle, starting
with those bounds and the initial head.

`Occurs m` means precisely

    ∃ (v : View) (t : Nat), v.Legit ∧
        ∀ i : Nat, v.front (t+i) ↔ i%q = 0.

There is no constraint on marks before t, the dimensions of the original
box, or the time t. The search is **global for each fixed m**; it does
not decide whether arbitrary finite initial states enter standard highways.

* `verdict_iff`: the terminating Boolean `verdict m` is true iff
  `Occurs m`. `occurs_iff_trail` gives an equivalent finite local
  obstruction: there exists a normalized eastern `Trail` with H+1
  intervals. This is an existential criterion, **not** a claim that the
  former past or a given local trail is itself the returned initial seed.
* `verdict_cycle`: for q < 63 the same test is exact for existence of
  a legitimate view with eventual record period q (not necessarily least).
  This uses the previous one-mark bound; no such generalization is made
  here at q ≥ 63.
* `witness` returns an index and word on success; `synth` turns them into
  an actual `FiniteState` with at most m(m+1)/2 entries in the black list.
  See `witness_sound`, `synth_sound` and `finite_iff`.

## Why the crop is complete

Every sufficiently long train contains an alternating east/south corner
trail after orientation and startup. Take an eastern arrival as the new
time zero. For its leading edges X,Y, translate (X,Y) to (0,0). The head
is at (0,m−2i), facing east, with 0 ≤ i < floor((m+1)/2). The only stored
cells are (−u,v) with u ≥ 1, v ≥ 0, u+v ≤ m. The other cells of the forward
half-plane are white by the two fresh walls. The guard propagates through
all intermediate queries, not just the arrivals (`crop_positions`).

The new view uses the fixed initial rectangle [−m,0] × [0,m]. It need
not reproduce the previous historical opposite walls. Each interval
stays at most m from the current leading corner, so these new opposite
walls cannot register spurious marks. The last move of each interval
keeps its transverse coordinate and expands the correct leading wall.
Thus the new view has **q−1 unmarked departures** 0,…,q−2 and a first
mark at q−1. The silence is proved for the constructed witness and
checked by `trial`; it is **not** a premise about the original past.

For C = floor((m+1)/2) · 2^(m(m+1)/2), the candidate index domain has
C pairs. Each trial checks silence, then H = 2q + 4C + 2 exact gaps
from the first mark, through departure q(H+1)−1 inclusive. The existing
`perpetual` theorem extends those bits to the whole train. These bounds
are sufficient, not meant as efficient search limits. No existence or
exclusion for a specific m is asserted by this symbolic packet.
