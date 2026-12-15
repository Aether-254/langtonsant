# Parallel outward highways: sharp separation and two onset clocks

Work in `LangtonsAnt.Bilateral.Hairpin.Plane`. A bridge of T edges
means that both `reverseC s` and `run s T` are immediately translating
in pose and eventually have the standard read word. Their **outward**
displacements over 104 steps agree; in forward time the incoming and
outgoing velocities are opposite. Write `r = reverseC (run s T)`.

## A common coordinate system

There is a unique quarter-turn q taking (-2,-2) to the common
outward displacement. Apply its inverse to **absolute positions**
and take the second coordinate minus the first (`measure q`). Neither
head is used as a moving origin. The two tails occupy exactly the
eleven levels L..L+10 and R..R+10, visiting each of those levels
arbitrarily late. `Frame.unique`, `Joined` and `join` certify this
description. Write D = |R−L| and h(t) = t + 7 + (t mod 2).

## Exact bound

* `bounds`: on any board D is positive and odd, and D ≤ h(T).
  `peak` realizes equality on a finite board for every T ≥ 3.
* Let A and B be the first positive-period **pose** onset times
  measured from s and r respectively. The minimum is over all
  positive translating periods; this is not the start of a particular
  104-phase label. By `trim` and `clocks` both minima exist. By
  `exact_core`, moving the left endpoint inward by T−B and the
  right endpoint inward by T−A leaves a core of length t=A+B−T≥3.
  Both minima from its own endpoints equal t, and its **same** L,R
  are preserved. Each core endpoint lies between one and nine
  levels above its own lower bound.
* `clock_price` gives D ≤ h(t), and also D ≤ 8 plus the actual
  Manhattan distance between the core endpoints. `prescribed_peak`
  proves that A ≤ T, B ≤ T and T+3 ≤ A+B are the exact feasibility
  conditions for the clock pair. Whenever they hold a single finite
  witness realizes those clocks and D = h(t). In particular this
  upper bound cannot be improved even with both clocks supplied.
* `rigidity`: if D = h(T), the trimmed core is Manhattan-geodesic,
  and the total padding is at most one minus T mod 2. In particular
  for odd T the **original** path is geodesic with both clocks T
  (`odd_equality`). For even T an edge of padding is possible by
  the same clock-pair theorem. We do not require the untrimmed path
  to be geodesic.
* `large_gap`: for D ≥ 11, finite realizability at T, without any
  additional hypotheses on the two clocks, is equivalent to D odd
  and D ≤ h(T). This last statement deliberately excludes D below
  11; the upper bound concerns every separation.

The only finite phase tests in this proof calibrate the strip,
its parity and the explicit staircase endpoints; all lengths,
positions, trimming and padding are proved symbolically. Use
Lean 4.36.0 and `bash check.sh "$LEAN_PATH"` with the compiled
`HairpinScreen` from hairpin-short and all its dependencies.
No global capture assumption or result for arbitrary finite
boards is used or asserted.
