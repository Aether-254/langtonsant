# Earlier detection from untagged enclosure records

Lean 4.36.0, no Mathlib. Compile after `RibbonRobust` and its imports.
Run `./check.sh "$LEAN_PATH"` with an absolute dependency path.
A clean scratch build uses strict warnings and compares every axiom report.

In `LangtonsAnt.FinitePassage.Span.Ribbon`, samples count **departure ticks**.
The historical enclosure is formed from a fixed initial rectangle and every
past head position; the initial rectangle must contain all initial ink for
the dynamic conclusions. No heading, color or axis tags are observed.

* `Shorter` matches 464 bits at relative phases 0, 14, 47 and 57 mod 104.
  `Broad` requires a start t ≥ 4, with both historical spans (maximum minus
  minimum) at least 37. This replaces a 521-tick test at widths 44 / 46.
* `Opening.forward`: inside each intervening 90- or 94-tick gap, a perpendicular
  pair spends only one unit on the old axis, and its four forced RRRL turns
  spend zero net. The long gap travels back at most 39. Starting at width 37,
  the two new columns make the opposite exterior at least 40 away.
* `Shorter.thin` extracts the eight required arcs unconditionally given
  `InkRectangle` and `Broad`. The last right-hand opening needs only the first
  two arrivals, not the next complete record gap. `Paint.Deck.Cleared.advance`
  applies the **unchanged** finite plate check to these weaker arcs.
* `Routes` is the conjunction of the two directed finite route propositions.
  It implies `Eight`, not conversely here. **The following conclusions are
  conditional on Routes. No numerical exhaustion is included in this packet.**
  `Shorter.physical` gives a translating tail from t+417 and a standard tail
  from t+426. `Shorter.forever` extends the exact untagged signal from t itself.
  `shorter_iff` characterizes a standard diagonal tail by one such sample.
* `Warmed` matches 2338 bits starting at standard phase 92, with no initial
  width or time assumption. Two moves establish a width of one on each axis;
  18 further pairs on each axis reach 37. `Warmed.standard` starts the standard
  tail at t+2300, `Warmed.forever` gives exact continuation immediately, and
  `standard23` recovers standardness by 23 blocks after a phase-zero pulse onset.
  No optimality of the bounds is claimed.

The generic lemmas `setback`, `column_matches`, and `aligned_records` work for
any positive translating period P, with no finite support assumption.
A repeated contact at the same phase pins the sign of the drift; an already
wide enough opposite edge cannot contaminate the comparison. The required
span at departure is given by ⌈P/4⌉ ≤ span + 1, separately for each axis.
