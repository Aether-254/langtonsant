# Positive onset cancellation on eight finite initial states

Import `SignTraceKink`, namespace `LangtonsAnt.SignTrace.Kink`.
Use Lean 4.36.0 and run `bash check.sh "$LEAN_PATH"` with absolute compiled
paths for `SignTraceSignature`, `BlankClock` and transitive dependencies.
The script recompiles the seven local modules in a fresh directory and
compares the theorem axiom audit. Verify `sha256sum -c SHA256SUMS.txt`.
The two pre-existing packed checkpoints and blank clock are from the
published `dot-2026-12-12-blank-clock` packet.

## Realization

For r=0,…,7 start the ant from the finite blank trajectory's complete
state after 7377+r moves, **resetting the reference coloring there**.
The reference is the resulting initial board, not the original blank
coloring. Time and all query indices in the returned profile are now
relative to this new start. Theorems `realized`, `result`, `gap` certify:

| Initial blank snapshot j | First translating time u | First affine time a | Contact cutoff L |
| --- | ---: | ---: | ---: |
| 7377 through 7383 | 9977−j | 9976−j | 9977−j |
| 7384 | 2593 | 2589 | 2593 |

Thus **u=L>a** occurs with gaps 1 and 4 (`one`, `four`). In every
case the common primitive period is 104, drift (−2,−2), signed Hamming
step +12. The affine condition is H(i+104)−H(i)=12 for *every* i≥a,
where H is the number of differences from that snapshot's initial board.
Minimality is among all positive lags, not just 104.

Together with the independent `SignTraceDormant` realizations of u=a>L
and a=L>u this witnesses every relative ordering permitted by the
time-zero ant law. Neither this packet nor those examples classify
all attainable numerical triples or all cancellation lengths.

## Proof and finite checks

* `link` checks exactly 2385 moves from the published **complete**
  packed state at 4992 to an explicit packed state at 7377, using
  the existing `reached` predicate and kernel reduction. The positions
  stay in the checked packing domain. The snapshot is not a premise.
* `guard` checks the next 0 through 7 moves. The low 6473 packed bits
  vanish in each resulting state. Hence its board is white on all
  points with x<−14 or with x=−14 and y≤8. The bit at (−14,10) is
  black. The bit at (−14,9) is black exactly for r<7.
* The absolute query 9976 is at (−14,10). `within_check` verifies all
  104 queried sites at absolute indices 9977 through 10080 lie in
  that white lexicographic region. `forever` extends this to every
  future index by the exact physical translation (−2,−2), not by
  testing a fixed number of copies. Thus 9976 really is the last
  contact with the snapshot's initially black set.
* The published physical clock transports exactly to u. For the
  disagreement stream, the raw mismatch at absolute index 9976 is
  canceled by the initial-black query. `rewind_run` justifies deriving
  the four preceding states from the published 9976 state by reversing
  steps; `stage` checks the five local reads against the certified
  later tape. `mismatch` proves the final remaining disagreement mismatch
  at lag 104 is precisely 9975 for r<7 or 9972 for r=7. `start_eq`
  turns that into the global least affine onset via the primitive clock.
* The signed step follows by transferring the proven balance of the
  blank tail after all contacts. No native decision oracle, new
  mathematical axiom, or general highway conjecture is assumed.
