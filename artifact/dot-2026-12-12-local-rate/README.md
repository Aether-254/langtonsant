# Finite slab trigger with a width-only threshold

Run `bash check.sh` here with Lean 4.36.0. Namespace:
`LangtonsAnt.FinitePassage`. This packet uses the quantitative rate
and the existing slab definitions. The rate is now *local*.

Suppose the ant starts at or west of A, all cells strictly east of A
are initially white, and by the observation time N the head is at or
east of A+W. Let M count the times t < N with A ≤ x(t) < A+W.

* `slab_rate`: unless there is a translating witness by N,
  **W · Nat.log2 (Nat.log2 W) ≤ 11 M**.
* `slab_rate_trigger`: violation implies positive period P, nonzero
  drift, a translating tail and periodic reads starting at u, with
  u+P ≤ N. No constraints on the west side or on vertical spread.
* `nonperiodic_slab_rate`: on a nonperiodic orbit this lower bound
  holds for every such slab, uniformly in its location.

No waiting time west of A is billed. One may stop at the first hit of
A+W, so no later work is required. This is not a statement that every
individual column has many visits.

## Proof

Fix charge k. A window starting on or beyond A uses the earlier record
as its fresh boundary. Absent a witness by its end, record growth d in
n steps satisfies kd ≤ 2n + slack(k) by the catalogue estimate. Split
at the last visit to a column q in the first half of the slab and recurse
at the earlier record. Each additive error is now paid by a visit to q;
actual elapsed work on the final excursion is charged inside the slab,
stopping at the first hit of A+W. If 2 hits(q) < k, then q is far enough
from A+W that kW ≤ 4M + k slack(k). Otherwise all columns in the first
half already contribute enough, giving kW ≤ 4M.

Take k = floor(Nat.log2 (Nat.log2 W) / 2). The double-exponential estimate
on slack gives k slack(k) ≤ W. The remaining rounding cost is at most W,
and M ≥ W by unit crossings, giving the factor 11. The bound is intended
as an asymptotic obstruction, not a prediction of a practical onset.
