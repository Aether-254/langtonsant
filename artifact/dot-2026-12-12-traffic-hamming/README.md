# Edge traffic, Hamming cost and a recurrent ceiling

**Conditional divergence.** If the run eventually stays at or below
row y and a **fixed point** of row y is reached arbitrarily late, then
on each of its two horizontal rays the black support escapes every
fixed finite set pointwise. Precisely, for any chosen ray of that row,
finite excluded list and number k, there is a cutoff after which every
snapshot has k distinct black cells on the ray outside the list.
This is `LangtonsAnt.Returns.ceiling_divergence`. The witnesses may
vary with the time. No finite-support premise is needed. Visiting
the row repeatedly at changing sites is **not** the recurrence
hypothesis, and the result does not establish unconditional divergence.

## Finite windows

Write K for the number of crossings, in either direction, of the edge
(x,y)–(x+1,y) in the specified time interval. D is any list covering
the cells of row y with different colors at the two window endpoints.

* **Exposed row.** For n moves starting at T+1, if head positions from T
  through T+n+2 stay at or below y, then
  `2 K ≤ D.length + 2` (`ceiling_hamming`). On each side K separate
  particle discrepancies are required. The two possible corrections
  are for the initial and final head. They disappear if the two
  endpoint positions agree or are both off the row (`board_cost_exact`).
* **Arbitrary window.** For n moves starting at T let V count visits to
  row y+1 from T through T+n inclusive. Then
  `2 K ≤ D.length + 2 V + 3` (`window_hamming`).
  The local identity subtracts the checker-adjusted board change
  from the signed horizontal port imbalance. Each turn using the
  north port can then contribute a discrepancy of two; other turns
  contribute zero. The initial head costs at most two extra tokens
  and the final one at most one. `leaking_ray` also gives
  `K ≤ D.length + 2 V + 3` using just the corresponding half-row
  and visits above it, even when the other half is unrestricted.
* **Joint bound.** Choose any finite set of horizontal test edges,
  with at most one per row. The sum of their positive excesses
  `max(0, 2 K − 2 V)` is at most the *global* endpoint Hamming
  distance plus three, not plus three per row (`peaks_bound`).
  The zero-based results apply after any time shift by taking the
  state at the start of the window.

## Only one exposed ray

Suppose y is a highest recurrent row: some fixed site on it recurs and
no fixed site above it does. If the next row is eventually avoided over
a ray (including the two endpoints of the test edge), then
`Highest.ray_marks` gives the same pointwise ray conclusion.
For finite initial support, `Highest.shaded_marks` specifies the
checker class of the forced black witnesses: their weight modulo two
differs from the axis parity on the right and equals it on the left.

Conversely, if one ray of row y has cofinally bounded black support,
`Highest.next_row` forces visits to row y+1 arbitrarily late and
arbitrarily far out on that side. This is consistent with no *fixed*
point recurring above y.

Run `bash check.sh` here with Lean 4.36.0. The script replays the
local dependencies with strict warnings and compares all 32 axiom
audits. The two earlier packets used here are the particle traffic
and axial port estimates, together with their prerequisite files.
