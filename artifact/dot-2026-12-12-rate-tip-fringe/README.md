# The outer-diagonal saving for odd record trains

Run `bash check.sh "$LEAN_PATH"` under Lean 4.36.0 with **TipModel**
(from the canonical tip-seeds packet) and its transitive imports.
This fresh ten-module build checks the strict axiom logs without running
any concrete case or loading numerical corner tables. All results are
additive; the earlier full-triangle test is unchanged.

Namespace `LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe`.
Let m > 0 and

* q = 2m + 1;
* C′ = floor((m+1)/2) · 2^((m−1)m/2), called `slots m`;
* R = 2q + 2C′ + 2, called `reach m`.

For any initial view v whose bounds enclose its ink, take t to be a
marked **departure** (a move enlarging the historical rectangle). A
gap includes both marked endpoints and requires every intervening
departure to be unmarked.

* `physical`: R exact q-gaps starting at t force the exact q-train on
  this same view forever. There exist j,k with 0 < k ≤ C′ and j+2k < R
  and a drift w with |w.x| = |w.y| = k such that
  `HighwayFrom v.s (t+q*j+1) (q*(2*k)) w`. This need not be primitive.
* `finite_iff` and `monitor_iff`: equivalently, test qR+1 bits including
  the last departure at t+qR. No initial width lower bound is required.
* `perpetual_trail`: for the already oriented, alternating east/south
  model, 2C′+1 complete intervals imply **all** lengths at the original
  eastern starting state. `slots_saving` proves C = C′·2^m exactly for
  the old full-triangle alphabet C.

## Why no outer bits are needed

At an eastern arrival let u = X−x, v = y−Y. Any queried cell on u+v=m
is reached at exactly i=2u. For u>0, all horizontal motion through that
arrival is west and all remaining vertical motion is south. The west to
south turn requires black. There was no earlier visit to the cell. The
u=0 launch edge is white. After the first interval the entire old outer
diagonal is excluded by the moving depth guard.

Thus `expand` may paint the whole stored outer diagonal black **in a
comparison image**. This is not an assertion that the actual unqueried
cells are black. `unchanged_queries`, `mirror` and `clasp` compare two
actual intervals with the same reduced key through that image. Only
positions, headings and ink **strictly inside** the old guard are
identified. The half-plane restart in `pump` becomes valid after a whole
first gap, and the already coupled first gap then recovers the physical
translation from the earlier arrival itself.

Finally, `transport` and `keep` regenerate the required outside-white
walls for every repeated copy, using the actual fresh half-planes and
checking all intermediate positions. The signal follows directly by
restoring its historical edges, without needing an extra saturation
period. These horizons are sufficient; no optimality or particular
spacing's existence is claimed.
