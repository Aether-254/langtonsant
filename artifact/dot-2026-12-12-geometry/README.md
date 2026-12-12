# Exact finite classification at a fixed diagonal width

Parent: `9886321cc8327e46ae3a11eccffcf76178c30c4b`. Run
`bash artifact/dot-2026-12-12-geometry/check.sh` with Lean 4.36.0.

The earlier width bound enumerated a finite over-approximation of consistent
read words, without testing whether they actually fit the proposed strip.
The geometric filter now checks the drift and the transverse range of one
period of the reconstructed path. The heading normalization can exchange
the two diagonal axes, so the filter checks both.

* `eventual_strip_geometric_word`: completeness for captured finite-support
  orbits, with the chosen start at or after the stated capture time.
* `geometric_candidate_realizes`: every retained word has a finite-support
  realization confined at the same width from time zero and producing that
  exact cyclic word.
* `classifyWidth_iff`: the finite boolean is true exactly when **every**
  finite-support orbit captured at that fixed width (either diagonal) is
  eventually standard. The comparison tests cyclic phase; the candidate
  length need not be the least period. A failed instance gives a genuine
  realizable counterexample, not a spurious word from the over-approximation.

The width-ten decision has **not** been evaluated, and its current explicit
bound makes direct exhaustive evaluation impractical. The result does not
prove capture at any width for arbitrary finite configurations.
