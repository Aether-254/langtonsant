# Eleven units per seam on three rails

For any consistent cyclic word of period P with displacement (3,−3)
and span W in the x+y direction,

    11 W + 76 ≤ 2 P.

This strengthens the earlier three-lane slope bound 16 W + 126 ≤ 3 P
before rounding at W > 24. It supplies a necessary condition, not an
existence claim or a classification.

* `LangtonsAnt.OddTransit.Gulf.time_gap` and `score_gap` use the horizontal
  clock modulo four at **every** positive diagonal winding. The
  square-color and double-return tests now extend to two or more
  lanes. The five-white filter splits a finite permutation list at
  every seam position, with each branch verified by kernel reduction.
  With a lower matched token and two upper matched tokens, it
  eliminates a spare white on each side, and also two spares above
  when the lower face is unaligned.
* `LangtonsAnt.RankPorts.Gulf.crowded` is the three-lane pressure
  obstruction. A row with two matched whites facing one direction,
  no further facing white and unaligned transits forces at least
  six crossings into the next odd row. That row cannot have exactly
  eight visits; the lemma alone does **not** exclude seven. The proof
  exhausts the two possible shapes after normalizing the outgoing
  transit to red. Port lengths are counted with synthetic timestamps
  on each rail separately, never used to transport times between
  rows. No period or trimmed-window hypothesis is made.
* `LangtonsAnt.OddTransit.Gulf.revenue` combines those exclusions with
  the current congruence and the previous Ray and Tide seam bounds.
  Every low odd row pays exactly twice its visit count before clipping.
  The upward ticket can be clipped to [2,8]. Telescoping between the
  first nine lower cuts (cost at least 30) and seven upper cuts (at
  least 36) gives the stated estimate.
* `LangtonsAnt.RankPorts.Vault.gulf_width` is the word theorem;
  `gulf_physical` and `gulf_difference` apply to finite-support
  translating tails with both coordinate magnitudes three, using
  the signed transverse coordinate.

Run `LEAN_PATH="$prior_olean_paths" bash check.sh --direct` here
with the compiled prerequisites on the absolute search path. This
verifies hashes and compiles the nineteen modules
strictly in dependency order, and audit the public theorems. The script
lists direct dependencies from previously verified packets, including
Current and Harbor. All finite branch decisions use Lean's kernel.
