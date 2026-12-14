# Uniform occupation of a radius-four Hamming ball

Run `bash check.sh` in this directory with Lean 4.36.0. The ant's
initial board and the fixed comparison board can **both** have
infinite support. A hit means at most k differing cells on the whole
grid, not agreement in a finite inspection window.

* `LangtonsAnt.Hamming.four_bound`: in any length-n prefix at most
  **1,237,248** hits at radius four. The bound is independent of n,
  the initial state and the reference board. Restarting at any state
  gives the same bound in any time interval.
* `four_finite` and `escaping_difference_five`: all sufficiently late
  boards differ from a fixed reference on at least five sites outside
  any prescribed finite set. No bound on the last hit time is asserted.
* `Rails.radius_two` and `Rails.radius_three` also lower the uniform
  counts to 416 and 10,600.

These do not imply pointwise divergence, escape of the head, or a
highway. Taking the reference to be blank is just one special case.

## Proof

1. Count hits at a fixed position **and heading**. At radius one,
   two such hits would give a positive closed-pose segment with at
   most two changed sites, impossible by the earlier ridge theorem.
2. Choose any one hit at this pose. Form coordinate lists from its
   marks and the head. Every discrepancy of another hit on an
   unlisted stripe needs a partner on that stripe. A discrepancy on
   the product grid costs one hit in a smaller ball by toggling its
   reference bit. A clear quadrant costs one hit per orientation.
3. Otherwise one axis has two outside stripes, one on each side of
   the head. They already require four marks. This gives the smaller
   fixed-pose bounds 13 and 212 at radii two and three.
4. At radius four all the marks must be those two pairs; each pair
   straddles the other head coordinate. Per axis reserve four more
   coordinates: the closest realized left and right columns in such
   configurations, and one outward neighbor each. For every remaining
   pair, compare with that closer occurrence. The pair is isolated at
   an extreme of the endpoint differences. The exposed-rim lemma
   forces it to be a domino.
5. For one axis there are four domino labels, each occurring at most
   once. Indeed, between two occurrences of the same label, quadrant
   domination at the head and its vertical neighbor puts both dominoes
   in the same two rows. Then the whole segment stays in these rows.
   Its two right columns must differ by the quadrant-change theorem,
   so a changed column lies strictly between the head and a farther
   visit. This is impossible: in a two-row strip the two bits of each
   such column toggle together, with equal bits reflecting the ant and
   opposite bits passing it through. A return from beyond restores the
   pair. This is proved on actual step sequences in `RailGate`.
6. Thus the per-pose cost at radius four is 9²·212+4+8 = 17,184.
   Hit positions have **pairwise** coordinate separation at most k+1.
   Grouping offsets differing by k+2 identifies at most k+2 coordinate
   classes per axis, with only two possible headings per position.
   Multiplying by 2·6² gives the stated bound. Allowing m fixed ignored
   sites costs at most another factor of 2^m.
