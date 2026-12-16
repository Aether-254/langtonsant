# Deciding a fixed-start odd single-mark clock

Use `bash check.sh "$LEAN_PATH"` with Lean 4.36.0, `TipPerpetual.olean`
and its dependencies. The script performs a fresh strict build and compares
the axiom logs. There is no concrete long-window evaluation.

Namespace `LangtonsAnt.FinitePassage.Pulse.Corner.Tip`. Both Boolean observers
take a function g : Nat → Bool, a starting departure t, and m > 0. They
inspect only record bits, not the position, heading or colors. The physical
theorems require the actual `marks v` of a view with a valid initial ink
enclosure. No negative result about arbitrary later starting times is inferred
from a failed fixed-start check.

For q = 2m+1 and H = `horizon m` of the triangular pumping theorem:

* `anchor g t m` requires a mark at t and scans at most qH+1 bits, quitting
  on the first mismatch. It is true exactly when the train continues from t.
* `findPhase g t m` seeks a mark among the first q ticks and then uses the
  anchored test. Its answer depends only on the q(H+1) bits starting at t,
  and it decides whether the entire suffix has a single marked phase.
  For q < 63, `check_cycle` proves equivalence to **any** q-periodic record
  suffix starting at t, by the independent short-period single-mark theorem.
  For larger q it is not asserted to recognize a schedule with several marks.
* After acceptance, `accepted_periods` identifies all eventual record periods
  (even with a different starting time) as the multiples of q;
  `accepted_drift` gives |x| = |y| and P = 2q |x| for every physical
  translating period P with drift (x,y). These implications have no upper
  bound on q.

The windows are explicit but generally astronomical. Neither practical speed
nor existence of a passing input is asserted.
